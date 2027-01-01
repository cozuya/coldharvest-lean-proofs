module
public import Mathlib
public import LatticePaths.Spectrum
@[expose] public section
noncomputable section

namespace LatticePaths

open Filter MeasureTheory ProbabilityTheory
open scoped Classical CompactlySupported NNReal

namespace Gaps
variable {n : ℕ}

variable {p q : Route n} {w : Vertex n → ℝ}

lemma path_iff : p ∈ paths n ↔
    p 0 = (0, 0) ∧ p (Fin.last (2 * n)) = (Fin.last n, Fin.last n) ∧
      ∀ j : Fin (2 * n), IsStep (p j.castSucc) (p j.succ) := by
  simp [paths]

lemma paths_nonempty (n : ℕ) : (paths n).Nonempty := by
  let r : Route n := fun k => (⟨min k.val n, by omega⟩, ⟨k.val - n, by omega⟩)
  refine ⟨r, path_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · simp [r]
  · apply Prod.ext <;> apply Fin.ext <;> simp [r] <;> omega
  · intro j
    simp only [IsStep, r, Fin.val_succ, Fin.val_castSucc, Fin.mk.injEq]
    omega

def level (v : Vertex n) := v.1.val + v.2.val

lemma path_level (hp : p ∈ paths n) (k : Fin (2*n+1)) : level (p k) = k.val := by
  induction k using Fin.induction with
  | zero => simp [(path_iff.mp hp).1, level]
  | succ j ih =>
    have h := (path_iff.mp hp).2.2 j
    unfold level at *
    rw [Fin.val_castSucc] at ih
    rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [h₁,h₂, Fin.val_succ] <;> linarith

lemma level_eq (hp : p ∈ paths n) (hq : q ∈ paths n)
    {i j : Fin (2*n+1)} (h : p i = q j) : i = j := by
  apply Fin.ext
  rw [← path_level hp, h, path_level hq]

lemma argmax_winner (w : Vertex n → ℝ) :
    (paths n).toList.argmax (score w) = some (winner w) := by
  unfold winner
  cases he : (paths n).toList.argmax (score w) with
  | some _ => rfl
  | none =>
    obtain ⟨p,hp⟩ := paths_nonempty n
    have hm : p ∈ (paths n).toList := Finset.mem_toList.mpr hp
    rw [List.argmax_eq_none.mp he] at hm
    contradiction

lemma winner_mem (w : Vertex n → ℝ) : winner w ∈ paths n :=
  Finset.mem_toList.mp (List.argmax_eq_some_iff.mp (argmax_winner w)).1

def Wins (p : Route n) (w : Vertex n → ℝ) : Prop :=
  p ∈ paths n ∧ ∀ q ∈ paths n, score w q ≤ score w p

lemma winner_wins (w : Vertex n → ℝ) : Wins (winner w) w :=
  ⟨winner_mem w, fun q hq =>
    (List.argmax_eq_some_iff.mp (argmax_winner w)).2.1 q (Finset.mem_toList.mpr hq)⟩

lemma measurable_score (p : Route n) : Measurable fun w => score w p :=
  Finset.measurable_fun_sum _ fun k _ => measurable_pi_apply (p k)

lemma measurable_score_le (p q : Route n) :
    Measurable fun w => score w p ≤ score w q :=
  measurableSet_setOfPred.mp (measurableSet_le (measurable_score p) (measurable_score q))

lemma measurable_wins (p : Route n) : Measurable (Wins p) :=
  measurable_const.and (Measurable.forall fun q =>
    measurable_const.imp (measurable_score_le q p))

lemma measurable_winner_eq (p : Route n) : Measurable fun w => winner w = p := by
  simp_rw [← Option.some.injEq (winner _) p, ← argmax_winner, List.argmax_eq_some_iff]
  exact measurable_const.and ((Measurable.forall fun q =>
    measurable_const.imp (measurable_score_le q p)).and
    (Measurable.forall fun q =>
      measurable_const.imp ((measurable_score_le p q).imp measurable_const)))

def Hit (j : Fin (2*n)) (t : ℝ) (w : Vertex n → ℝ) : Prop :=
  ∃ g, successorGap w j = some g ∧ g ≤ t

lemma hit_iff (j : Fin (2*n)) (t : ℝ) :
    Hit j t w ↔ ∃ q ∈ alternatives (winner w) j, score w (winner w) - score w q ≤ t := by
  unfold Hit successorGap
  dsimp only
  split
  next h =>
    simp only [Option.some.injEq, exists_eq_left']
    obtain ⟨q,hq,eq⟩ := Finset.exists_mem_eq_sup' h (score w)
    exact ⟨fun hx => ⟨q,hq,eq ▸ hx⟩, fun ⟨r,hr,ht⟩ =>
      (sub_le_sub_left (Finset.le_sup' (score w) hr) _).trans ht⟩
  next h =>
    simp [Finset.not_nonempty_iff_eq_empty.mp h]

lemma measurable_hit (j : Fin (2*n)) (t : ℝ) : Measurable (Hit j t) := by
  have he : Hit j t = fun w => ∃ p : Route n, winner w = p ∧
      ∃ q ∈ alternatives p j, score w p - score w q ≤ t := by
    funext w
    simp [hit_iff]
  rw [he]
  exact Measurable.exists fun p => (measurable_winner_eq p).and
    (Measurable.exists fun q => measurable_const.and (measurableSet_setOfPred.mp
      (measurableSet_le ((measurable_score p).sub (measurable_score q)) measurable_const)))

open scoped ENNReal
open Set

lemma expProb : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure zero_lt_one

lemma exp_density_le {s : Set ℝ} {x : ℝ} (hx : x ∈ s)
    (hs : ∀ y ∈ s, ∀ z : ℝ, y ≤ z → z ∈ s) :
    exponentialPDF 1 x ≤ expMeasure 1 s := by
  let := expProb
  by_cases h : 0 ≤ x
  · have sub : Ioi x ⊆ s := fun z hz => hs x hx z (le_of_lt hz)
    apply le_trans _ (measure_mono sub)
    rw [exponentialPDF_of_nonneg h, ← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic,
      ← ofReal_cdf, cdf_expMeasure_eq zero_lt_one, ite_eq_left h, one_mul, one_mul]
    rw [ENNReal.ofReal_sub 1 (Real.exp_pos _).le, ENNReal.ofReal_one,
      ENNReal.sub_sub_cancel ENNReal.one_ne_top]
    exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by linarith))
  · rw [exponentialPDF_of_neg (lt_of_not_ge h)]
    exact bot_le

lemma exp_slice {s r : Set ℝ} (hs : MeasurableSet s) (hsub : s ⊆ r)
    (hr : ∀ y ∈ r, ∀ z : ℝ, y ≤ z → z ∈ r)
    {a t : ℝ} (hi : s ⊆ Icc a (a+t)) :
    expMeasure 1 s ≤ ENNReal.ofReal t * expMeasure 1 r := by
  change volume.withDensity (exponentialPDF 1) s ≤ _
  rw [withDensity_apply _ hs]
  calc
    _ ≤ ∫⁻ _ in s, expMeasure 1 r ∂volume :=
      setLIntegral_mono' hs fun x hx => exp_density_le (hsub hx) hr
    _ = volume s * expMeasure 1 r := by rw [setLIntegral_const, mul_comm]
    _ ≤ _ := by
      apply mul_le_mul_left
      simpa [Real.volume_Icc] using (measure_mono hi : volume s ≤ volume (Icc a (a+t)))

abbrev grid (n : ℕ) := (weightLaw n).toMeasure

lemma grid_slice (i : Vertex n) {s r : Set (Vertex n → ℝ)} {t : ℝ}
    (ht : 0 ≤ t) (hs : MeasurableSet s) (hr : MeasurableSet r) (hsub : s ⊆ r)
    (hup : ∀ w x, Function.update w i x ∈ r → ∀ y, x ≤ y → Function.update w i y ∈ r)
    (hcover : ∀ w, ∃ a : ℝ, ∀ x, Function.update w i x ∈ s → x ∈ Icc a (a+t)) :
    (grid n).real s ≤ t * (grid n).real r := by
  let := expProb
  have hb : grid n s ≤ ENNReal.ofReal t * grid n r := by
    change Measure.pi (fun _ : Vertex n => expMeasure 1) s ≤
      ENNReal.ofReal t * Measure.pi (fun _ : Vertex n => expMeasure 1) r
    rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hr,
      ← lintegral_const_mul _ (measurable_one.indicator hr)]
    apply lintegral_le_of_lmarginal_le {i} (measurable_one.indicator hs)
      (measurable_const.mul (measurable_one.indicator hr))
    rw [lmarginal_singleton, lmarginal_singleton]
    intro w
    obtain ⟨a,ha⟩ := hcover w
    have hsm := (measurable_update w (a := i)) hs
    have hrm := (measurable_update w (a := i)) hr
    simp only [← Set.indicator_comp_right, Pi.one_comp, Pi.mul_apply]
    rw [lintegral_indicator_one hsm, lintegral_const_mul _ (measurable_one.indicator hrm),
      lintegral_indicator_one hrm]
    exact exp_slice hsm (preimage_mono hsub) (hup w) (a := a) (fun x hx => ha x hx)
  simpa [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht] using
    ENNReal.toReal_mono (by finiteness) hb

lemma score_update (hp : p ∈ paths n) (hq : q ∈ paths n) (k : Fin (2*n+1))
    (w : Vertex n → ℝ) (x : ℝ) :
    score (Function.update w (p k) x) q =
      score w q + if q k = p k then x - w (p k) else 0 := by
  have h (i : Fin (2*n+1)) : Function.update w (p k) x (q i) =
      w (q i) + if i = k then (if q k = p k then x - w (p k) else 0) else 0 := by
    by_cases e : i = k
    · subst i
      by_cases he : q k = p k <;> simp [he]
    · have he : q i ≠ p k := fun h => e (level_eq hq hp h)
      simp [e,he]
  simp [score, h, Finset.sum_add_distrib]

lemma wins_up (w : Vertex n → ℝ) (k : Fin (2*n+1)) {x y : ℝ} (hxy : x ≤ y)
    (hw : Wins p (Function.update w (p k) x)) :
    Wins p (Function.update w (p k) y) := by
  refine ⟨hw.1, fun q hq => ?_⟩
  have h := hw.2 q hq
  simp only [score_update hw.1 hq, score_update hw.1 hw.1, ite_true] at h ⊢
  split at h <;> simp_all only [ite_true, ite_false] <;> linarith

/-- A proposed path has a competitor from the given list within the budget. -/
def Cheap (p : Route n) (a : Finset (Route n)) (t : ℝ) (w : Vertex n → ℝ) :=
  ∃ q ∈ a, score w p - score w q ≤ t

lemma measurable_cheap (p : Route n) (a : Finset (Route n)) (t : ℝ) :
    Measurable (Cheap p a t) :=
  Measurable.exists fun q => measurable_const.and (measurableSet_setOfPred.mp
    (measurableSet_le ((measurable_score p).sub (measurable_score q)) measurable_const))

lemma cheap_cover (hp : p ∈ paths n) (k : Fin (2*n+1)) (a : Finset (Route n))
    (ha : ∀ q ∈ a, q ∈ paths n ∧ q k ≠ p k) (t : ℝ) (w : Vertex n → ℝ) :
    ∃ b : ℝ, ∀ x, Wins p (Function.update w (p k) x) →
      Cheap p a t (Function.update w (p k) x) → x ∈ Icc b (b+t) := by
  by_cases h : a.Nonempty
  · obtain ⟨q,hq,he⟩ := Finset.exists_mem_eq_sup' h (score w)
    refine ⟨score w q - score w p + w (p k), fun x hw ⟨r,hr,ht⟩ => ?_⟩
    have hq' := hw.2 q (ha q hq).1
    have hr' : score w r ≤ score w q := he ▸ Finset.le_sup' (score w) hr
    rw [score_update hp (ha q hq).1, score_update hp hp, ite_eq_right (ha q hq).2,
      ite_eq_left rfl] at hq'
    rw [score_update hp (ha r hr).1, score_update hp hp, ite_eq_right (ha r hr).2,
      ite_eq_left rfl] at ht
    constructor <;> linarith
  · exact ⟨0, fun _ _ ⟨q,hq,_⟩ => (h ⟨q,hq⟩).elim⟩

lemma cheap_bound (hp : p ∈ paths n) (k : Fin (2*n+1)) (a : Finset (Route n))
    (ha : ∀ q ∈ a, q ∈ paths n ∧ q k ≠ p k) {t : ℝ} (ht : 0 ≤ t)
    {r : Set (Vertex n → ℝ)} (hr : MeasurableSet r) (hwin : ∀ w ∈ r, Wins p w)
    (hup : ∀ w x, Function.update w (p k) x ∈ r →
      ∀ y, x ≤ y → Function.update w (p k) y ∈ r) :
    (grid n).real {w | w ∈ r ∧ Cheap p a t w} ≤ t * (grid n).real r := by
  apply grid_slice (p k) ht (hr.inter (measurableSet_setOfPred.mpr (measurable_cheap p a t)))
    hr (inter_subset_left) hup
  intro w
  obtain ⟨b,hb⟩ := cheap_cover hp k a ha t w
  exact ⟨b,fun x hx => hb x (hwin _ hx.1) hx.2⟩

lemma wins_cheap_bound (hp : p ∈ paths n) (k : Fin (2*n+1)) (a : Finset (Route n))
    (ha : ∀ q ∈ a, q ∈ paths n ∧ q k ≠ p k) {t : ℝ} (ht : 0 ≤ t) :
    (grid n).real {w | Wins p w ∧ Cheap p a t w} ≤
      t * (grid n).real {w | Wins p w} :=
  cheap_bound hp k a ha ht (measurableSet_setOfPred.mpr (measurable_wins p))
    (fun _ h => h) (fun w _ h _ hxy => wins_up w k hxy h)

lemma ae_unique (n : ℕ) :
    ∀ᵐ w ∂grid n, ∀ p : Route n, Wins p w → winner w = p := by
  have h : ∀ᵐ w ∂grid n, ∀ p q : Route n, Wins p w → Wins q w → q = p := by
    refine ae_all_iff.mpr fun p => ae_all_iff.mpr fun q => ?_
    by_cases hp : p ∈ paths n
    · by_cases hq : q ∈ paths n
      · by_cases he : q = p
        · exact Eventually.of_forall (fun _ _ _ => he)
        obtain ⟨k,hk⟩ := Function.ne_iff.mp he
        have hz := wins_cheap_bound hp k {q} (by simpa using And.intro hq hk) (le_refl 0)
        rw [zero_mul] at hz
        rw [ae_iff]
        apply measure_mono_null _ ((measureReal_eq_zero_iff).mp
          (le_antisymm hz measureReal_nonneg))
        intro w hw
        simp only [mem_ofPred_eq, not_imp] at hw
        exact ⟨hw.1, q, Finset.mem_singleton_self _, sub_nonpos.mpr (hw.2.1.2 p hp)⟩
      · exact Eventually.of_forall (fun _ _ h => (hq h.1).elim)
    · exact Eventually.of_forall (fun _ h => (hp h.1).elim)
  exact h.mono fun w hw p hp => hw p (winner w) hp (winner_wins w)

lemma win_partition (s : Set (Vertex n → ℝ)) (hs : MeasurableSet s) :
    (grid n).real s = ∑ p ∈ paths n, (grid n).real {w | Wins p w ∧ w ∈ s} := by
  let r : Route n → Set (Vertex n → ℝ) := fun p => {w | winner w = p ∧ w ∈ s}
  have h : s = ⋃ p ∈ paths n, r p := by
    ext w
    simp [r, winner_mem]
  have hd : (↑(paths n) : Set (Route n)).PairwiseDisjoint r := by
    intro p _ q _ hpq
    exact disjoint_left.mpr fun _ hp hq => hpq (hp.1.symm.trans hq.1)
  calc
    _ = ∑ p ∈ paths n, (grid n).real (r p) := by
      rw [← measureReal_biUnion_finset hd (fun p _ =>
        (measurableSet_setOfPred.mpr (measurable_winner_eq p)).inter hs), ← h]
    _ = _ := by
      refine Finset.sum_congr rfl fun p _ => measureReal_congr ?_
      filter_upwards [ae_unique n] with w hw
      change (winner w = p ∧ w ∈ s) = (Wins p w ∧ w ∈ s)
      exact propext (and_congr ⟨fun e => e ▸ winner_wins w, hw p⟩ Iff.rfl)

lemma win_mass (n : ℕ) : ∑ p ∈ paths n, (grid n).real {w | Wins p w} = 1 := by
  simpa using (win_partition (n := n) univ MeasurableSet.univ).symm

lemma alt_properties (j : Fin (2*n)) (hq : q ∈ alternatives p j) :
    q ∈ paths n ∧ q j.succ ≠ p j.succ :=
  ⟨(Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2.2⟩

lemma cheap_pair_bound (hp : p ∈ paths n) {i j : Fin (2*n)} (hij : i < j)
    {a b : Finset (Route n)} (ha : a ⊆ alternatives p i) (hb : b ⊆ alternatives p j)
    {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    (grid n).real {w | (Wins p w ∧ Cheap p b u w) ∧ Cheap p a t w} ≤
      t * (u * (grid n).real {w | Wins p w}) := by
  have h₁ : ∀ q ∈ a, q ∈ paths n ∧ q i.succ ≠ p i.succ :=
    fun _ h => alt_properties i (ha h)
  have h₂ : ∀ q ∈ b, q ∈ paths n ∧ q j.succ ≠ p j.succ :=
    fun _ h => alt_properties j (hb h)
  refine le_trans (cheap_bound hp i.succ a h₁ ht
    (measurableSet_setOfPred.mpr ((measurable_wins p).and (measurable_cheap p b u)))
    (fun _ h => h.1) ?_) (mul_le_mul_of_nonneg_left (wins_cheap_bound hp j.succ b h₂ hu) ht)
  rintro w x ⟨hw,q,hq,hc⟩ y hxy
  refine ⟨wins_up w i.succ hxy hw,q,hq,?_⟩
  have he := (Finset.mem_filter.mp (hb hq)).2.1 i.succ (by simpa [Fin.le_def] using hij)
  simp only [score_update hp hp, score_update hp (h₂ q hq).1, he, ite_true] at hc ⊢
  linarith

lemma selected_bound {s : Set (Vertex n → ℝ)} (hs : MeasurableSet s) {c : ℝ}
    (h : ∀ p ∈ paths n, (grid n).real {w | Wins p w ∧ winner w = p ∧ w ∈ s} ≤
      c * (grid n).real {w | Wins p w}) : (grid n).real s ≤ c := by
  rw [win_partition s hs]
  calc
    _ ≤ ∑ p ∈ paths n, c * (grid n).real {w | Wins p w} := by
      refine Finset.sum_le_sum fun p hp => le_trans (le_of_eq (measureReal_congr ?_)) (h p hp)
      filter_upwards [ae_unique n] with w hw
      exact propext ⟨fun h => ⟨h.1, hw p h.1, h.2⟩, fun h => ⟨h.1,h.2.2⟩⟩
    _ = c := by rw [← Finset.mul_sum, win_mass, mul_one]

lemma hit_bound (j : Fin (2*n)) {t : ℝ} (ht : 0 ≤ t) :
    (grid n).real {w | Hit j t w} ≤ t := by
  apply selected_bound (measurableSet_setOfPred.mpr (measurable_hit j t))
  intro p hp
  refine le_trans (measureReal_mono ?_)
    (wins_cheap_bound hp j.succ _ (fun _ h => alt_properties j h) ht)
  rintro w ⟨hw,rfl,hh⟩
  exact ⟨hw,(hit_iff j t).mp hh⟩

lemma hit_pair_bound {i j : Fin (2*n)} (hij : i < j) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    (grid n).real {w | Hit i t w ∧ Hit j u w} ≤ t * u := by
  apply selected_bound (measurableSet_setOfPred.mpr ((measurable_hit i t).and (measurable_hit j u)))
  intro p hp
  rw [mul_assoc]
  refine le_trans (measureReal_mono ?_)
    (cheap_pair_bound hp hij (Finset.Subset.refl _) (Finset.Subset.refl _) ht hu)
  rintro w ⟨hw,rfl,hi,hj⟩
  exact ⟨⟨hw,(hit_iff j u).mp hj⟩,(hit_iff i t).mp hi⟩

def Skip (k : Fin (2*n+1)) (t : ℝ) (w : Vertex n → ℝ) :=
  ∃ q ∈ paths n, q k ≠ winner w k ∧ score w (winner w) - score w q ≤ t

lemma measurable_skip (k : Fin (2*n+1)) (t : ℝ) : Measurable (Skip k t) := by
  have he : Skip k t = fun w => ∃ p : Route n, winner w = p ∧
      Cheap p ((paths n).filter fun q => q k ≠ p k) t w := by
    funext w
    simp [Skip, Cheap, and_assoc]
  rw [he]
  exact Measurable.exists fun p => (measurable_winner_eq p).and (measurable_cheap _ _ _)

lemma skip_bound (k : Fin (2*n+1)) {t : ℝ} (ht : 0 ≤ t) :
    (grid n).real {w | Skip k t w} ≤ t := by
  apply selected_bound (measurableSet_setOfPred.mpr (measurable_skip k t))
  intro p hp
  refine le_trans (measureReal_mono ?_) (wins_cheap_bound hp k
    ((paths n).filter fun q => q k ≠ p k) (fun _ h => Finset.mem_filter.mp h) ht)
  rintro w ⟨hw,rfl,q,hq,hd,ht'⟩
  exact ⟨hw,q,Finset.mem_filter.mpr ⟨hq,hd⟩,ht'⟩
open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical
variable {n : ℕ} {p q : Route n} {w : Vertex n → ℝ}

def splice (p q : Route n) (j : Fin (2*n)) : Route n :=
  fun k => if k ≤ j.castSucc then p k else q k

lemma splice_left (p q : Route n) (j : Fin (2*n)) {k : Fin (2*n+1)}
    (h : k ≤ j.castSucc) : splice p q j k = p k := ite_eq_left h

lemma splice_right (p q : Route n) (j : Fin (2*n)) {k : Fin (2*n+1)}
    (h : j.succ ≤ k) : splice p q j k = q k := by
  simp only [splice, Fin.le_def, Fin.val_castSucc]
  simp only [Fin.le_def, Fin.val_succ] at h
  exact ite_eq_right (by omega)

lemma splice_mem (hp : p ∈ paths n) (hq : q ∈ paths n) (j : Fin (2*n))
    (h : IsStep (p j.castSucc) (q j.succ)) : splice p q j ∈ paths n := by
  refine path_iff.mpr ⟨?_,?_,fun i => ?_⟩
  · rw [splice_left _ _ _ (Fin.zero_le _), (path_iff.mp hp).1]
  · rw [splice_right _ _ _ (Fin.le_last _), (path_iff.mp hq).2.1]
  · rcases lt_trichotomy i j with hlt|rfl|hgt
    · rw [splice_left _ _ _ (Fin.castSucc_le_castSucc_iff.mpr hlt.le),
        splice_left _ _ _ (show i.succ ≤ j.castSucc by simpa [Fin.le_def] using hlt)]
      exact (path_iff.mp hp).2.2 i
    · rw [splice_left _ _ _ le_rfl, splice_right _ _ _ le_rfl]
      exact h
    · rw [splice_right _ _ _ (show j.succ ≤ i.castSucc by simpa [Fin.le_def] using hgt),
        splice_right _ _ _ (Fin.succ_le_succ_iff.mpr hgt.le)]
      exact (path_iff.mp hq).2.2 i

lemma splice_swap (hp : p ∈ paths n) (hq : q ∈ paths n) (hw : Wins p w)
    (j : Fin (2*n)) (h : q j.succ = p j.succ) :
    splice q p j ∈ paths n ∧ score w q ≤ score w (splice q p j) := by
  have hm := splice_mem hp hq j (by rw [h]; exact (path_iff.mp hp).2.2 j)
  have he : score w (splice q p j) + score w (splice p q j) = score w q + score w p := by
    simp only [score, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold splice
    split <;> simp [add_comm]
  exact ⟨splice_mem hq hp j (by rw [← h]; exact (path_iff.mp hq).2.2 j),
    by linarith [hw.2 _ hm]⟩

def sideScore (w : Vertex n → ℝ) (s : Finset (Fin (2*n+1))) (p : Route n) :=
  ∑ k ∈ s, w (p k)

lemma score_splice (w : Vertex n → ℝ) (p q : Route n) (j : Fin (2*n)) :
    score w (splice p q j) = sideScore w (Finset.Iic j.castSucc) p +
      sideScore w (Finset.Ioi j.castSucc) q := by
  have eq : Finset.univ = Finset.Iic j.castSucc ∪ Finset.Ioi j.castSucc := by
    ext k
    simp [le_or_gt]
  unfold score sideScore
  rw [eq, Finset.sum_union (Finset.disjoint_left.mpr (fun _ hl hr =>
    (not_lt_of_ge (Finset.mem_Iic.mp hl)) (Finset.mem_Ioi.mp hr)))]
  congr 1
  · exact Finset.sum_congr rfl fun k hk => by rw [splice_left p q j (Finset.mem_Iic.mp hk)]
  · exact Finset.sum_congr rfl fun k hk => by
      rw [splice, ite_eq_right (not_le.mpr (Finset.mem_Ioi.mp hk))]

lemma score_split (w : Vertex n → ℝ) (p : Route n) (j : Fin (2*n)) :
    score w p = sideScore w (Finset.Iic j.castSucc) p +
      sideScore w (Finset.Ioi j.castSucc) p := by
  have he : splice p p j = p := by funext i; simp [splice]
  simpa only [he] using score_splice w p p j

def through (k : Fin (2*n+1)) (u : Vertex n) := (paths n).filter fun p => p k = u

def profile (s : Finset (Fin (2*n+1))) (k : Fin (2*n+1)) (u : Vertex n)
    (w : Vertex n → ℝ) : ℝ :=
  if h : (through k u).Nonempty then (through k u).sup' h (sideScore w s) else 0

lemma side_le_profile (hp : p ∈ paths n) (s : Finset (Fin (2*n+1))) (k : Fin (2*n+1))
    (w : Vertex n → ℝ) : sideScore w s p ≤ profile s k (p k) w := by
  have hm : p ∈ through k (p k) := Finset.mem_filter.mpr ⟨hp,rfl⟩
  rw [profile, dite_eq_left (show (through k (p k)).Nonempty from ⟨p,hm⟩)]
  exact Finset.le_sup' _ hm

lemma profile_attained (s : Finset (Fin (2*n+1))) (k : Fin (2*n+1))
    {u : Vertex n} (hu : (through k u).Nonempty) (w : Vertex n → ℝ) :
    ∃ p ∈ paths n, p k = u ∧ sideScore w s p = profile s k u w := by
  obtain ⟨p,hp,he⟩ := Finset.exists_mem_eq_sup' hu (sideScore w s)
  exact ⟨p,(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2,by
    rw [profile, dite_eq_left hu, he]⟩

lemma measurable_profile (s : Finset (Fin (2*n+1))) (k : Fin (2*n+1)) (u : Vertex n) :
    Measurable (profile s k u) := by
  unfold profile
  by_cases h : (through k u).Nonempty
  · simp only [dite_eq_left h]
    have hm := Finset.measurable_sup' h (f := fun p w => sideScore w s p) (fun p _ =>
      Finset.measurable_fun_sum _ fun j _ => measurable_pi_apply (p j))
    convert hm using 1
    ext w
    simp
  · simp only [dite_eq_right h]
    exact measurable_const

abbrev Edge (n : ℕ) := Vertex n × Vertex n

def edge (j : Fin (2*n)) (p : Route n) : Edge n := (p j.castSucc,p j.succ)
def edges (j : Fin (2*n)) := (paths n).image (edge j)

def edgeScore (j : Fin (2*n)) (e : Edge n) (w : Vertex n → ℝ) :=
  profile (Finset.Iic j.castSucc) j.castSucc e.1 w +
  profile (Finset.Ioi j.castSucc) j.succ e.2 w

lemma edge_mem (hp : p ∈ paths n) (j : Fin (2*n)) : edge j p ∈ edges j :=
  Finset.mem_image_of_mem (edge j) hp

lemma score_le_edge (hp : p ∈ paths n) (j : Fin (2*n)) (w : Vertex n → ℝ) :
    score w p ≤ edgeScore j (edge j p) w := by
  rw [score_split w p j]
  exact add_le_add (side_le_profile hp _ _ w) (side_le_profile hp _ _ w)

lemma edge_attained (j : Fin (2*n)) {e : Edge n} (he : e ∈ edges j) (w : Vertex n → ℝ) :
    ∃ p ∈ paths n, edge j p = e ∧ score w p = edgeScore j e w := by
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨p,hp,ep,sp⟩ := profile_attained (Finset.Iic j.castSucc) j.castSucc
    (u := r j.castSucc) ⟨r,Finset.mem_filter.mpr ⟨hr,rfl⟩⟩ w
  obtain ⟨q,hq,eq,sq⟩ := profile_attained (Finset.Ioi j.castSucc) j.succ
    (u := r j.succ) ⟨r,Finset.mem_filter.mpr ⟨hr,rfl⟩⟩ w
  refine ⟨splice p q j,splice_mem hp hq j (by rw [ep,eq]; exact (path_iff.mp hr).2.2 j),?_,?_⟩
  · rw [edge,edge,splice_left _ _ _ le_rfl,splice_right _ _ _ le_rfl,ep,eq]
  · rw [score_splice,sp,sq]; rfl

def EdgeWins (j : Fin (2*n)) (e : Edge n) (w : Vertex n → ℝ) :=
  e ∈ edges j ∧ ∀ a ∈ edges j, edgeScore j a w ≤ edgeScore j e w

lemma edge_le_win (hw : Wins p w) (j : Fin (2*n)) {e : Edge n} (he : e ∈ edges j) :
    edgeScore j e w ≤ score w p := by
  obtain ⟨q,hq,_,hs⟩ := edge_attained j he w
  exact hs ▸ hw.2 q hq

lemma win_edge_eq (hw : Wins p w) (j : Fin (2*n)) :
    score w p = edgeScore j (edge j p) w :=
  le_antisymm (score_le_edge hw.1 j w) (edge_le_win hw j (edge_mem hw.1 j))

lemma edge_wins_iff (j : Fin (2*n)) (e : Edge n) :
    EdgeWins j e w ↔ ∃ p, Wins p w ∧ edge j p = e := by
  constructor
  · intro h
    obtain ⟨p,hp,he,hs⟩ := edge_attained j h.1 w
    refine ⟨p,⟨hp,fun q hq => ?_⟩,he⟩
    rw [hs]
    exact (score_le_edge hq j w).trans (h.2 _ (edge_mem hq j))
  · rintro ⟨p,hp,rfl⟩
    exact ⟨edge_mem hp.1 j, fun a ha => (edge_le_win hp j ha).trans (win_edge_eq hp j).le⟩

lemma edge_ae (j : Fin (2*n)) :
    ∀ᵐ w ∂grid n, ∀ e, EdgeWins j e w ↔ edge j (winner w) = e := by
  filter_upwards [ae_unique n] with w hw e
  rw [edge_wins_iff]
  exact ⟨fun ⟨p,hp,he⟩ => by rw [hw p hp,he],fun he => ⟨_,winner_wins w,he⟩⟩

def Rival (j : Fin (2*n)) (e a : Edge n) :=
  a ∈ edges j ∧ a.1 = e.1 ∧ a.2 ≠ e.2

lemma step_unique_other {u v x y : Vertex n} (hv : IsStep u v) (hx : IsStep u x)
    (hy : IsStep u y) (hnx : x ≠ v) (hny : y ≠ v) : x = y := by
  have hh {a b : Vertex n} (h : a.1.val = u.1.val + 1 ∧ a.2 = u.2)
      (h' : b.1.val = u.1.val + 1 ∧ b.2 = u.2) : a = b :=
    Prod.ext (Fin.ext (h.1.trans h'.1.symm)) (h.2.trans h'.2.symm)
  have vv {a b : Vertex n} (h : a.1 = u.1 ∧ a.2.val = u.2.val + 1)
      (h' : b.1 = u.1 ∧ b.2.val = u.2.val + 1) : a = b :=
    Prod.ext (h.1.trans h'.1.symm) (Fin.ext (h.2.trans h'.2.symm))
  rcases hv with hv|hv <;> rcases hx with hx|hx <;> rcases hy with hy|hy <;>
    first | exact hh hx hy | exact vv hx hy | exact (hnx (hh hx hv)).elim |
            exact (hny (hh hy hv)).elim | exact (hnx (vv hx hv)).elim | exact (hny (vv hy hv)).elim

lemma edge_step (j : Fin (2*n)) {e : Edge n} (he : e ∈ edges j) : IsStep e.1 e.2 := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
  exact (path_iff.mp hp).2.2 j

lemma rival_unique {j : Fin (2*n)} {e a b : Edge n} (he : e ∈ edges j)
    (ha : Rival j e a) (hb : Rival j e b) : a = b := by
  have sa := edge_step j ha.1
  have sb := edge_step j hb.1
  rw [ha.2.1] at sa
  rw [hb.2.1] at sb
  exact Prod.ext (ha.2.1.trans hb.2.1.symm)
    (step_unique_other (edge_step j he) sa sb ha.2.2 hb.2.2)

lemma alt_rival {j : Fin (2*n)} (hq : q ∈ alternatives p j) :
    Rival j (edge j p) (edge j q) :=
  ⟨edge_mem (alt_properties j hq).1 j,
    (Finset.mem_filter.mp hq).2.1 j.castSucc le_rfl,(alt_properties j hq).2⟩

lemma rival_attained {j : Fin (2*n)} {a : Edge n} (hw : Wins p w)
    (ha : Rival j (edge j p) a) :
    ∃ r ∈ alternatives p j, score w r = edgeScore j a w := by
  obtain ⟨q,hq,rfl,hs⟩ := edge_attained j ha.1 w
  have he : q j.castSucc = p j.castSucc := ha.2.1
  have h₁ := splice_mem hw.1 hq j (by rw [← he]; exact (path_iff.mp hq).2.2 j)
  have h₂ := splice_mem hq hw.1 j (by rw [he]; exact (path_iff.mp hw.1).2.2 j)
  have hr : splice p q j ∈ alternatives p j :=
    Finset.mem_filter.mpr ⟨h₁,fun _ h => splice_left _ _ _ h,
      by rw [splice_right p q j le_rfl]; exact ha.2.2⟩
  refine ⟨_,hr,le_antisymm ?_ ?_⟩
  · have eq := rival_unique (edge_mem hw.1 j) (alt_rival hr) ha
    rw [← eq]
    exact score_le_edge h₁ j w
  · have h := hw.2 _ h₂
    rw [score_splice,score_split w p j] at h
    rw [← hs,score_split w q j,score_splice]
    linarith

lemma successorGap_edge (j : Fin (2*n)) {a : Edge n}
    (ha : Rival j (edge j (winner w)) a) :
    successorGap w j = some (edgeScore j (edge j (winner w)) w - edgeScore j a w) := by
  obtain ⟨q,hq,hs⟩ := rival_attained (winner_wins w) ha
  have hn : (alternatives (winner w) j).Nonempty := ⟨q,hq⟩
  have he : (alternatives (winner w) j).sup' hn (score w) = edgeScore j a w := by
    refine le_antisymm ((Finset.sup'_le_iff hn _).mpr fun r hr => ?_) ?_
    · rw [← rival_unique (edge_mem (winner_mem w) j) (alt_rival hr) ha]
      exact score_le_edge (alt_properties j hr).1 j w
    · rw [← hs]
      exact Finset.le_sup' _ hq
  simp only [successorGap,dite_eq_left hn,he,win_edge_eq (winner_wins w) j]

lemma successorGap_forced (j : Fin (2*n)) (h : ∀ a, ¬Rival j (edge j (winner w)) a) :
    successorGap w j = none := by
  have hn : ¬(alternatives (winner w) j).Nonempty := fun ⟨_,hr⟩ => h _ (alt_rival hr)
  simp only [successorGap,dite_eq_right hn]

lemma measurable_edgeScore (j : Fin (2*n)) (e : Edge n) : Measurable (edgeScore j e) :=
  (measurable_profile _ _ _).add (measurable_profile _ _ _)

lemma measurable_edgeWins (j : Fin (2*n)) (e : Edge n) : Measurable (EdgeWins j e) :=
  measurable_const.and (Measurable.forall fun a => measurable_const.imp
    (measurableSet_setOfPred.mp (measurableSet_le
      (measurable_edgeScore j a) (measurable_edgeScore j e))))

open scoped ENNReal

lemma edge_integral (j : Fin (2*n)) (f : Edge n → (Vertex n → ℝ) → ℝ≥0∞)
    (hf : ∀ e, Measurable (f e)) :
    (∫⁻ w, f (edge j (winner w)) w ∂grid n) =
      ∑ e ∈ edges j, ∫⁻ w in {w | EdgeWins j e w}, f e w ∂grid n := by
  have hs (e : Edge n) := measurableSet_setOfPred.mpr (measurable_edgeWins j e)
  simp_rw [← lintegral_indicator (hs _)]
  rw [← lintegral_finsetSum _ (fun e _ => (hf e).indicator (hs e))]
  apply lintegral_congr_ae
  filter_upwards [edge_ae j] with w hw
  simp only [indicator,mem_ofPred_eq,hw]
  simp [Finset.sum_ite_eq,edge_mem (winner_mem w) j]
open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical
variable {n : ℕ} {p q : Route n} {w : Vertex n → ℝ}

/-- Competitors agreeing again from level j+m+1 onwards. Near the end of
the path use all remaining levels, so there is no eligibility correction. -/
def localList (p : Route n) (j : Fin (2*n)) (m : ℕ) :=
  (alternatives p j).filter fun q =>
    ∀ k : Fin (2*n+1), j.val + m < k.val → q k = p k

def Short (m : ℕ) (j : Fin (2*n)) (t : ℝ) (w : Vertex n → ℝ) :=
  Cheap (winner w) (localList (winner w) j m) t w

lemma measurable_short (m : ℕ) (j : Fin (2*n)) (t : ℝ) : Measurable (Short m j t) := by
  have he : Short m j t = fun w => ∃ p : Route n, winner w = p ∧
      Cheap p (localList p j m) t w := by
    funext w
    simp [Short]
  rw [he]
  exact Measurable.exists fun p => (measurable_winner_eq p).and (measurable_cheap _ _ _)

lemma short_hit {m : ℕ} {j : Fin (2*n)} {t : ℝ} (h : Short m j t w) : Hit j t w := by
  obtain ⟨q,hq,ht⟩ := h
  exact (hit_iff j t).mpr ⟨q,(Finset.mem_filter.mp hq).1,ht⟩

lemma short_of_return {j : Fin (2*n)} {m : ℕ} {t : ℝ}
    (hq : q ∈ alternatives (winner w) j) (ht : score w (winner w) - score w q ≤ t)
    {k : Fin (2*n)} (hj : j ≤ k) (hk : k.val < j.val + m)
    (he : q k.succ = winner w k.succ) : Short m j t w := by
  obtain ⟨hr,hs⟩ := splice_swap (winner_mem w) (alt_properties j hq).1 (winner_wins w) k he
  refine ⟨splice q (winner w) k,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨hr,?_,?_⟩,?_⟩, (sub_le_sub_left hs _).trans ht⟩
  · intro i hi
    rw [splice_left _ _ _ (hi.trans (Fin.castSucc_le_castSucc_iff.mpr hj))]
    exact (Finset.mem_filter.mp hq).2.1 i hi
  · rcases hj.eq_or_lt with h|h
    · subst k
      exact ((alt_properties j hq).2 he).elim
    · rw [splice_left _ _ _ (show j.succ ≤ k.castSucc by simpa [Fin.le_def] using h)]
      exact (alt_properties j hq).2
  · intro i hi
    apply splice_right
    simp only [Fin.le_def,Fin.val_succ]
    omega

def missed (m : ℕ) (t : ℝ) (j : Fin (2*n)) :=
  {w : Vertex n → ℝ | Hit j t w ∧ ¬Short m j t w}

lemma measurable_missed (m : ℕ) (t : ℝ) (j : Fin (2*n)) :
    MeasurableSet (missed m t j) :=
  measurableSet_setOfPred.mpr ((measurable_hit j t).and (measurable_short m j t).not)

lemma missed_room {j : Fin (2*n)} {m : ℕ} {t : ℝ} (hw : w ∈ missed m t j) :
    j.val + m ≤ 2*n := by
  obtain ⟨q,hq,ht⟩ := (hit_iff j t).mp hw.1
  by_contra! h
  exact hw.2 ⟨q,Finset.mem_filter.mpr ⟨hq,fun i hi => by omega⟩,ht⟩

lemma missed_skip {j k : Fin (2*n)} {m : ℕ} {t : ℝ} (hw : w ∈ missed m t j)
    (hj : j ≤ k) (hk : k.val < j.val + m) : Skip k.succ t w := by
  obtain ⟨q,hq,ht⟩ := (hit_iff j t).mp hw.1
  exact ⟨q,(alt_properties j hq).1,fun he => hw.2 (short_of_return hq ht hj hk he),ht⟩

def prior (m : ℕ) (j : Fin (2*n)) :=
  Finset.Ico (⟨j.val - m, by omega⟩ : Fin (2*n)) j

def isolated (m : ℕ) (t : ℝ) (j : Fin (2*n)) :=
  {w : Vertex n → ℝ | w ∈ missed m t j ∧ ∀ i ∈ prior m j, ¬Hit i t w}

lemma measurable_isolated (m : ℕ) (t : ℝ) (j : Fin (2*n)) :
    MeasurableSet (isolated m t j) := by
  apply measurableSet_setOfPred.mpr
  exact (measurableSet_setOfPred.mp (measurable_missed m t j)).and
    (Measurable.forall fun i => measurable_const.imp (measurable_hit i t).not)

lemma missed_le (j : Fin (2*n)) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (grid n).real (missed m t j) ≤ (grid n).real (isolated m t j) + m * (t*t) := by
  let pair (i : Fin (2*n)) := {w : Vertex n → ℝ | Hit i t w ∧ Hit j t w}
  have sub : missed m t j ⊆ isolated m t j ∪ ⋃ i ∈ prior m j, pair i := by
    intro w hw
    by_cases h : ∀ i ∈ prior m j, ¬Hit i t w
    · exact Or.inl ⟨hw,h⟩
    push Not at h
    obtain ⟨i,hi,hh⟩ := h
    exact Or.inr (mem_iUnion₂.mpr ⟨i,hi,hh,hw.1⟩)
  have hc : (prior m j).card ≤ m := by
    rw [prior,Fin.card_Ico]
    dsimp
    omega
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
    (add_le_add_right ((measureReal_biUnion_finset_le _ _).trans ?_) _))
  calc
    _ ≤ ∑ _i ∈ prior m j, t*t := Finset.sum_le_sum fun i hi =>
      hit_pair_bound (Finset.mem_Ico.mp hi).2 ht ht
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (mul_nonneg ht ht)

lemma isolation_excludes {i j k : Fin (2*n)} {m : ℕ} {t : ℝ}
    (hi : w ∈ isolated m t i) (hj : w ∈ isolated m t j)
    (hij : i < j) (hjk : j ≤ k) (hik : k.val < i.val + m) : False := by
  have h : i ∈ prior m j := Finset.mem_Ico.mpr ⟨by
    simp only [Fin.le_def]; omega, hij⟩
  exact hj.2 i h hi.1.1

lemma isolated_at (k : Fin (2*n)) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∑ j : Fin (2*n), if j ≤ k ∧ k.val < j.val + m then
      (grid n).real (isolated m t j) else 0) ≤ t := by
  let s := Finset.univ.filter fun j : Fin (2*n) => j ≤ k ∧ k.val < j.val + m
  have hd : (↑s : Set (Fin (2*n))).PairwiseDisjoint (isolated m t) := by
    intro i hi j hj hne
    obtain ⟨hi₁,hi₂⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨hj₁,hj₂⟩ := (Finset.mem_filter.mp hj).2
    refine disjoint_left.mpr fun w hw hw' => ?_
    rcases lt_or_gt_of_ne hne with h|h
    · exact isolation_excludes hw hw' h hj₁ hi₂
    · exact isolation_excludes hw' hw h hi₁ hj₂
  rw [← Finset.sum_filter,← measureReal_biUnion_finset hd (fun i _ => measurable_isolated m t i)]
  refine (measureReal_mono ?_).trans (skip_bound k.succ ht)
  intro w hw
  obtain ⟨i,hi,hw⟩ := mem_iUnion₂.mp hw
  exact missed_skip hw.1 (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2

lemma isolated_multiplicity (j : Fin (2*n)) {m : ℕ} (hm : 0 < m) (t : ℝ) :
    (∑ k : Fin (2*n), if j ≤ k ∧ k.val < j.val + m then
      (grid n).real (isolated m t j) else 0) = m * (grid n).real (isolated m t j) := by
  by_cases h : j.val + m ≤ 2*n
  · let b : Fin (2*n) := ⟨j.val + m - 1,by omega⟩
    have he : (Finset.univ.filter fun k : Fin (2*n) =>
        j ≤ k ∧ k.val < j.val + m) = Finset.Icc j b := by
      ext k
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Icc,Fin.le_def,b]
      omega
    have hc : (Finset.Icc j b).card = m := by rw [Fin.card_Icc]; dsimp [b]; omega
    rw [← Finset.sum_filter,he,Finset.sum_const,hc,nsmul_eq_mul]
  · have he : isolated m t j = ∅ :=
      eq_empty_of_forall_notMem fun _ hw => h (missed_room hw.1)
    simp [he]

lemma missed_sum (n : ℕ) {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    (∑ j : Fin (2*n), (grid n).real (missed m t j)) ≤
      2*(n : ℝ)*t / m + 2*(n : ℝ)*(m*(t*t)) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun k (_ : k ∈ (Finset.univ : Finset (Fin (2*n)))) =>
    isolated_at k m ht)
  rw [Finset.sum_comm] at h
  simp only [isolated_multiplicity _ hm, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at h
  have h' := (le_div_iff₀' (show (0:ℝ) < m by exact_mod_cast hm)).mpr h
  refine (Finset.sum_le_sum (fun j _ => missed_le j m ht)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact add_le_add h' le_rfl
open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical
variable {n : ℕ} {w : Vertex n → ℝ}

def frequency (t : ℝ) (A : Fin (2*n) → Set (Vertex n → ℝ)) (w : Vertex n → ℝ) :=
  (∑ j, (A j).indicator (1 : (Vertex n → ℝ) → ℝ) w) / (2 * (n : ℝ) * t)

def localDensity (m : ℕ) (t : ℝ) : (Vertex n → ℝ) → ℝ :=
  frequency t (fun j => {w | Short m j t w})

lemma frequency_integrable (t : ℝ) {A : Fin (2*n) → Set (Vertex n → ℝ)}
    (ha : ∀ j, MeasurableSet (A j)) : Integrable (frequency t A) (grid n) := by
  exact (integrable_finsetSum _ (fun j _ =>
    (integrable_const (1 : ℝ)).indicator (ha j))).div_const _

lemma frequency_expectation (t : ℝ) {A : Fin (2*n) → Set (Vertex n → ℝ)}
    (ha : ∀ j, MeasurableSet (A j)) :
    (∫ w, frequency t A w ∂grid n) = (∑ j, (grid n).real (A j)) / (2 * (n : ℝ) * t) := by
  unfold frequency
  rw [integral_div,integral_finsetSum _ (f := fun j => (A j).indicator (1 : (Vertex n → ℝ) → ℝ)) (fun j _ => (integrable_const (1:ℝ)).indicator (ha j))]
  simp_rw [integral_indicator_one (ha _)]

lemma frequency_bounds {t : ℝ} (ht : 0 < t) (A : Fin (2*n) → Set (Vertex n → ℝ))
    (w : Vertex n → ℝ) : 0 ≤ frequency t A w ∧ frequency t A w ≤ 1/t := by
  simp only [frequency,indicator,Pi.one_apply,Finset.sum_boole]
  refine ⟨by positivity,?_⟩
  by_cases hn : n = 0
  · simp [hn,ht.le]
  have hc := Finset.card_filter_le Finset.univ (fun j => w ∈ A j)
  rw [Finset.card_univ,Fintype.card_fin] at hc
  rw [div_le_div_iff₀ (by positivity) ht,one_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) ht.le

lemma gap_frequency (hn : 0 < n) {t : ℝ} (ht : 0 < t) (w : Vertex n → ℝ) :
    gapDensity w t = frequency t (fun j => {w | Hit j t w}) w := by
  simp only [gapDensity,hn.ne',not_le.mpr ht,or_self,ite_false,frequency,Finset.card_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  next h => rw [indicator_of_mem (show w ∈ {w | Hit j t w} from h),Pi.one_apply]
  next h => rw [indicator_of_notMem (show w ∉ {w | Hit j t w} from h)]

lemma gap_integrable (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    Integrable (fun w => gapDensity w t) (grid n) := by
  simp_rw [gap_frequency hn ht]
  exact frequency_integrable t (fun j => measurableSet_setOfPred.mpr (measurable_hit j t))

lemma local_integrable (n m : ℕ) (t : ℝ) : Integrable (localDensity m t) (grid n) :=
  frequency_integrable t (fun j => measurableSet_setOfPred.mpr (measurable_short m j t))

lemma local_sq_integrable (n m : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun w => localDensity m t w ^ 2) (grid n) := by
  simp_rw [sq]
  have h := local_integrable n m t
  refine h.bdd_mul h.aestronglyMeasurable (c := 1/t) (Eventually.of_forall fun w => ?_)
  have h' := frequency_bounds ht (fun j => {w | Short m j t w}) w
  rw [Real.norm_eq_abs,localDensity,abs_of_nonneg h'.1]
  exact h'.2

lemma gap_expectation_le (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    (∫ w, gapDensity w t ∂grid n) ≤ 1 := by
  simp_rw [gap_frequency hn ht]
  rw [frequency_expectation t (fun j => measurableSet_setOfPred.mpr (measurable_hit j t)),
    div_le_iff₀ (by positivity),one_mul]
  simpa using Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ (Finset.univ : Finset (Fin (2*n)))) =>
    hit_bound j ht.le

lemma gap_sub_local (hn : 0 < n) (m : ℕ) {t : ℝ} (ht : 0 < t) (w : Vertex n → ℝ) :
    gapDensity w t - localDensity m t w = frequency t (missed m t) w := by
  rw [gap_frequency hn ht,localDensity,frequency,frequency,frequency,← sub_div,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : Short m j t w
  · simp [indicator,missed,h,short_hit h]
  · simp [indicator,missed,h]

lemma short_error (hn : 0 < n) {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    (∫ w, gapDensity w t ∂grid n) - (∫ w, localDensity m t w ∂grid n) ≤
      1/(m:ℝ) + m*t := by
  rw [← integral_sub (gap_integrable hn ht) (local_integrable n m t)]
  simp_rw [gap_sub_local hn m ht]
  rw [frequency_expectation t (measurable_missed m t),div_le_iff₀ (by positivity)]
  refine (missed_sum n hm ht.le).trans (le_of_eq ?_)
  field_simp

lemma deviation_bound (hn : 0 < n) (m : ℕ) {t : ℝ} (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) :
    ε * (∫ w, |gapDensity w t - 1/4| ∂grid n) ≤
      ε * ((∫ w, gapDensity w t ∂grid n) - (∫ w, localDensity m t w ∂grid n)) +
      ((∫ w, localDensity m t w ^ 2 ∂grid n) - (∫ w, localDensity m t w ∂grid n) / 2) +
      (1/16 + ε^2/4) := by
  let D := fun w : Vertex n → ℝ => gapDensity w t
  let X : (Vertex n → ℝ) → ℝ := localDensity m t
  have hd : Integrable D (grid n) := gap_integrable hn ht
  have hx : Integrable X (grid n) := local_integrable n m t
  have hx2 : Integrable (fun w => X w ^ 2) (grid n) := local_sq_integrable n m ht
  have hp (w : Vertex n → ℝ) :
      ε * |D w - 1/4| ≤ ε * (D w - X w) + (X w ^ 2 - X w / 2) + (1/16 + ε^2/4) := by
    have he : 0 ≤ D w - X w := by
      rw [show D w - X w = _ from gap_sub_local hn m ht w]
      exact (frequency_bounds ht _ w).1
    have h := abs_sub_le (D w) (X w) (1/4)
    rw [abs_of_nonneg he] at h
    nlinarith [mul_le_mul_of_nonneg_left h hε.le, sq_nonneg (|X w - 1/4| - ε/2),
      sq_abs (X w - 1/4)]
  have hb := integral_mono (((hd.sub (integrable_const (1/4 : ℝ))).abs).const_mul ε)
    ((((hd.sub hx).const_mul ε).add (hx2.sub (hx.div_const 2))).add
    (integrable_const (1/16 + ε^2/4))) hp
  simp only [Pi.add_apply,Pi.sub_apply] at hb
  erw [integral_const_mul,integral_add (((hd.sub hx).const_mul ε).add (hx2.sub (hx.div_const 2)))
      (integrable_const _), integral_add ((hd.sub hx).const_mul ε) (hx2.sub (hx.div_const 2)),
      integral_const_mul,integral_sub hd hx,integral_sub hx2 (hx.div_const 2),
      integral_div (2:ℝ) X,integral_const,probReal_univ,one_smul] at hb
  exact hb

/-- A weak form of the lower cut estimate, with constant multiplier. -/
def MeanLower : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
    1/4 - t - δ ≤ ∫ w, gapDensity w t ∂grid n

/-- Second moment bound for the short-gap density, proved using the upper cut estimate. -/
def LocalMoment : Prop :=
  ∀ m : ℕ, 0 < m → ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
    (∫ w, localDensity m t w ^ 2 ∂grid n) ≤ (∫ w, localDensity m t w ∂grid n) / 4 + δ

lemma law_of_moments (lower : MeanLower) (upper : LocalMoment) : FiniteGridGapLaw := by
  intro ε hε
  let δ := min (ε/8) (ε^2/16)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (1/δ)
  have hm' : 0 < (m : ℝ) := lt_trans (by positivity) hm
  have hm0 : 0 < m := by exact_mod_cast hm'
  have hmδ := (one_div_lt hm' hδ).mpr hm
  obtain ⟨t, ht, ht'⟩ := exists_between
    (show 0 < min (min 1 ε) (δ / (m:ℝ)) by positivity)
  obtain ⟨he,hmt⟩ := lt_min_iff.mp ht'
  have ht1 := (lt_min_iff.mp he).1.le
  have htδ : (m:ℝ)*t < δ := (lt_div_iff₀' hm').mp hmt
  have htδ' : t < δ := lt_of_le_of_lt
    (le_mul_of_one_le_left ht.le (by exact_mod_cast hm0 : 1 ≤ (m:ℝ))) htδ
  refine ⟨t,ht,he,?_⟩
  filter_upwards [eventually_gt_atTop 0,lower t ht ht1 δ hδ,upper m hm0 t ht ht1 δ hδ]
    with n hn hl hu
  have herr := short_error hn hm0 ht
  have herr' : (∫ w, gapDensity w t ∂grid n) - (∫ w, localDensity m t w ∂grid n) ≤ ε/4 := by
    linarith [show δ ≤ ε/8 from min_le_left _ _]
  apply lt_of_mul_lt_mul_left _ hε.le
  refine lt_of_le_of_lt (deviation_bound hn m ht hε) ?_
  linarith [show δ ≤ ε^2/16 from min_le_right _ _, mul_le_mul_of_nonneg_left herr' hε.le,
    sq_pos_of_pos hε]
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

abbrev Cell := (ℝ × ℝ) × ℝ

def cellFlip (z : Cell) : Cell :=
  ((z.2 + max (z.1.1 - z.1.2) 0, z.2 + max (z.1.2 - z.1.1) 0),min z.1.1 z.1.2)

lemma shear_volume (f : ℝ → ℝ) (hf : Measurable f) :
    MeasurePreserving (fun z : ℝ × ℝ => (z.1, f z.1 + z.2)) volume volume :=
  (MeasurePreserving.id volume).skew_product (g := fun x y => f x + y)
    ((hf.comp measurable_fst).add measurable_snd)
    (Filter.Eventually.of_forall fun x => (measurePreserving_add_left volume (f x)).map_eq)

lemma cell_swap_volume : MeasurePreserving
    (fun z : Cell => ((z.1.1,z.2),z.1.2)) volume volume := by
  have ha : MeasurePreserving (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ))
      volume volume := ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
  have hs : MeasurePreserving (@Prod.swap ℝ ℝ) volume volume :=
    ⟨measurable_swap, Measure.prod_swap⟩
  exact (ha.symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id (volume : Measure ℝ)).prod hs).comp ha)

lemma cell_volume : MeasurePreserving cellFlip volume volume := by
  have hs : MeasurePreserving (@Prod.swap ℝ ℝ) volume volume :=
    ⟨measurable_swap, Measure.prod_swap⟩
  have hf := (shear_volume (fun d => min d 0) (measurable_id.min measurable_const)).comp
    (hs.comp (shear_volume (fun x => -x) measurable_id.neg))
  have hg := (shear_volume id measurable_id).comp
    (hs.comp (shear_volume (fun d => -min d 0) (measurable_id.min measurable_const).neg))
  have hi := MeasurePreserving.id (volume : Measure ℝ)
  convert (hg.prod hi).comp (cell_swap_volume.comp (hf.prod hi)) using 1
  funext ⟨⟨x,y⟩,z⟩
  simp only [cellFlip,Function.comp_apply,Prod.map,Prod.swap,id_eq]
  rcases le_total x y with h|h
  · rw [min_eq_left h, min_eq_right (show 0 ≤ -x+y by linarith),
      max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    congr 2 <;> ring
  · rw [min_eq_right h, min_eq_left (show -x+y ≤ 0 by linarith),
      max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
    congr 2 <;> ring

lemma cell_involutive : Function.Involutive cellFlip := by
  rintro ⟨⟨x,y⟩,z⟩
  simp only [cellFlip,Prod.mk.injEq]
  rcases le_total x y with h|h
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h),
      min_eq_left (by linarith),max_eq_right (by linarith),max_eq_left (by linarith)]
    exact ⟨⟨by linarith,by linarith⟩,by linarith⟩
  · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),
      min_eq_right (by linarith),max_eq_left (by linarith),max_eq_right (by linarith)]
    exact ⟨⟨by linarith,by linarith⟩,by linarith⟩

def cellNonneg (z : Cell) := 0 ≤ z.1.1 ∧ 0 ≤ z.1.2 ∧ 0 ≤ z.2

lemma cell_nonneg {z : Cell} (h : cellNonneg z) : cellNonneg (cellFlip z) :=
  ⟨add_nonneg h.2.2 (le_max_right _ _), add_nonneg h.2.2 (le_max_right _ _),
    le_min h.1 h.2.1⟩

def energy (a : ℝ) (z : Cell) := a*z.1.1 + (1-a)*z.1.2 + z.2

lemma cell_energy (a : ℝ) (z : Cell) : energy a (cellFlip z) = energy a z := by
  unfold energy
  simp only [cellFlip]
  rcases le_total z.1.1 z.1.2 with h|h
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
    ring

def cellDensity (a : ℝ) (z : Cell) :=
  exponentialPDF a z.1.1 * exponentialPDF (1-a) z.1.2 * exponentialPDF 1 z.2

lemma cellDensity_eq (a : ℝ) (z : Cell) :
    cellDensity a z = if cellNonneg z then
      ENNReal.ofReal a * ENNReal.ofReal (1-a) * ENNReal.ofReal (Real.exp (-energy a z))
    else 0 := by
  unfold cellDensity
  split
  next h =>
    rw [exponentialPDF_of_nonneg h.1,exponentialPDF_of_nonneg h.2.1,
      exponentialPDF_of_nonneg h.2.2,one_mul,one_mul,ENNReal.ofReal_mul' (Real.exp_pos _).le,
      ENNReal.ofReal_mul' (Real.exp_pos _).le]
    simp only [energy,neg_add,Real.exp_add]
    rw [ENNReal.ofReal_mul (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
    ring
  next h =>
    unfold cellNonneg at h
    push Not at h
    rcases lt_or_ge z.1.1 0 with hx|hx
    · simp [exponentialPDF_of_neg hx]
    rcases lt_or_ge z.1.2 0 with hy|hy
    · simp [exponentialPDF_of_neg hy]
    simp [exponentialPDF_of_neg (h hx hy)]

lemma cell_density_flip (a : ℝ) (z : Cell) : cellDensity a (cellFlip z) = cellDensity a z := by
  have hn : cellNonneg (cellFlip z) ↔ cellNonneg z :=
    ⟨fun h => cell_involutive z ▸ cell_nonneg h, cell_nonneg⟩
  rw [cellDensity_eq,cellDensity_eq,cell_energy]
  simp [hn]

lemma preserve_density {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → α}
    (hf : MeasurePreserving f μ μ) {d : α → ℝ≥0∞} (hd : Measurable d)
    (he : ∀ x, d (f x) = d x) :
    MeasurePreserving f (μ.withDensity d) (μ.withDensity d) := by
  refine ⟨hf.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply hf.measurable hs,withDensity_apply _ (hf.measurable hs),
    withDensity_apply _ hs,← lintegral_indicator (hf.measurable hs),← lintegral_indicator hs,
    ← hf.lintegral_comp (hd.indicator hs)]
  simp only [indicator,mem_preimage,he]

def cellLaw (a : ℝ) :=
  ((expMeasure a).prod (expMeasure (1-a))).prod (expMeasure 1)

lemma cell_stationary (a : ℝ) : MeasurePreserving cellFlip (cellLaw a) (cellLaw a) := by
  have hm (r : ℝ) : Measurable (exponentialPDF r) := (measurable_exponentialPDFReal _).ennreal_ofReal
  have hp : Measurable (fun z : ℝ × ℝ => exponentialPDF a z.1 * exponentialPDF (1-a) z.2) := ((hm a).comp (measurable_fst (β := ℝ))).mul ((hm (1-a)).comp measurable_snd)
  have he : cellLaw a = volume.withDensity (cellDensity a) := by
    change (((volume.withDensity (exponentialPDF a)).prod
      (volume.withDensity (exponentialPDF (1-a)))).prod (volume.withDensity (exponentialPDF 1))) = _
    rw [prod_withDensity (hm a) (hm (1-a)),prod_withDensity hp (hm 1)]
    rfl
  rw [he]
  exact preserve_density cell_volume ((hp.comp measurable_fst).mul ((hm 1).comp measurable_snd))
    (cell_density_flip a)
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

section
variable {ι : Type} [DecidableEq ι] (i j k : ι)

def putCell (w : ι → ℝ) (x : Cell) :=
  Function.update (Function.update (Function.update w i x.1.1) j x.1.2) k x.2

def getCell (w : ι → ℝ) : Cell := ((w i,w j),w k)

def applyCell (w : ι → ℝ) := putCell i j k w (cellFlip (getCell i j k w))

lemma get_put (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (w : ι → ℝ) (x : Cell) :
    getCell i j k (putCell i j k w x) = x := by
  simp [getCell,putCell,hij,hik,hjk]

lemma put_put (w : ι → ℝ) (x y : Cell) :
    putCell i j k (putCell i j k w x) y = putCell i j k w y := by
  ext a
  by_cases h : a = k
  · simp [putCell,h]
  by_cases h' : a = j
  · subst a; simp [putCell,h]
  by_cases h'' : a = i
  · subst a; simp [putCell,h,h']
  · simp [putCell,h,h',h'']

lemma measurable_put : Measurable (Function.uncurry (putCell i j k)) := by
  unfold Function.uncurry putCell
  fun_prop

lemma measurable_applyCell : Measurable (applyCell i j k) :=
  (measurable_put i j k).comp (measurable_id.prodMk
    (cell_volume.measurable.comp (((measurable_pi_apply i).prodMk
      (measurable_pi_apply j)).prodMk (measurable_pi_apply k))))

variable (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)]

lemma cell_marginal (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {f : (ι → ℝ) → ℝ≥0∞} (hf : Measurable f) (w : ι → ℝ) :
    lmarginal μ {i,j,k} f w =
      ∫⁻ z, f (putCell i j k w z) ∂((μ i).prod (μ j)).prod (μ k) := by
  have he : Measurable (fun z : Cell => f (putCell i j k w z)) :=
    hf.comp ((measurable_put i j k).comp (measurable_const.prodMk measurable_id))
  rw [lmarginal_insert f hf (by simp [hij,hik]),lintegral_prod _ he.aemeasurable,
    lintegral_prod _ he.lintegral_prod_right.aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [lmarginal_insert f hf (by simp [hjk]), lmarginal_singleton]
  rfl

lemma array_stationary [Fintype ι] (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a : ℝ) (hi : μ i = expMeasure a) (hj : μ j = expMeasure (1-a))
    (hk : μ k = expMeasure 1) :
    MeasurePreserving (applyCell i j k) (Measure.pi μ) (Measure.pi μ) := by
  have hp := measurable_applyCell i j k
  refine ⟨hp,?_⟩
  ext s hs
  rw [Measure.map_apply hp hs,← lintegral_indicator_one (hp hs),← lintegral_indicator_one hs]
  apply lintegral_eq_of_lmarginal_eq {i,j,k} (measurable_one.indicator (hp hs))
    (measurable_one.indicator hs)
  funext w
  rw [cell_marginal i j k μ hij hik hjk (measurable_one.indicator (hp hs)),
    cell_marginal i j k μ hij hik hjk (measurable_one.indicator hs),hi,hj,hk]
  have hf : Measurable (fun z : Cell => s.indicator (1 : (ι → ℝ) → ℝ≥0∞) (putCell i j k w z)) :=
    (measurable_one.indicator hs).comp
      ((measurable_put i j k).comp (measurable_const.prodMk measurable_id))
  erw [← (cell_stationary a).lintegral_comp hf]
  simp only [indicator,mem_preimage,applyCell,get_put i j k hij hik hjk,put_put,Pi.one_apply]
  rfl
end
open MeasureTheory ProbabilityTheory Set
open scoped Classical

variable {n : ℕ}

def rate (a : ℝ) (v : Vertex n) : ℝ :=
  if v.1 = 0 then (if v.2 = 0 then 1 else 1-a) else if v.2 = 0 then a else 1

def tilted (n : ℕ) (a : ℝ) :=
  Measure.pi fun v : Vertex n => expMeasure (rate a v)

def horizontal (G : Vertex n → ℝ) (i : Fin n) (y : Fin (n+1)) :=
  G (i.succ,y) - G (i.castSucc,y)

def vertical (G : Vertex n → ℝ) (x : Fin (n+1)) (j : Fin n) :=
  G (x,j.succ) - G (x,j.castSucc)

/-- Passage values for an array with the axis scaling already performed. -/
structure Recursion (w G : Vertex n → ℝ) : Prop where
  base : G (0,0) = w (0,0)
  bottom : ∀ i, horizontal G i 0 = w (i.succ,0)
  left : ∀ j, vertical G 0 j = w (0,j.succ)
  step : ∀ i j : Fin n, G (i.succ,j.succ) =
    w (i.succ,j.succ) + max (G (i.succ,j.castSucc)) (G (i.castSucc,j.succ))

lemma flip_out {w G : Vertex n → ℝ} (hg : Recursion w G) (i j : Fin n) :
    (cellFlip ((horizontal G i j.castSucc,vertical G i.castSucc j),w (i.succ,j.succ))).1 =
    (horizontal G i j.succ,vertical G i.succ j) := by
  simp only [cellFlip,horizontal,vertical,hg.step,sub_sub_sub_cancel_right]
  rcases le_total (G (i.succ,j.castSucc)) (G (i.castSucc,j.succ)) with h|h
  · rw [max_eq_right h,max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    exact Prod.ext (by dsimp; ring) (by dsimp; ring)
  · rw [max_eq_left h,max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
    exact Prod.ext (by dsimp; ring) (by dsimp; ring)

def flipAt (i j : Fin n) : (Vertex n → ℝ) → (Vertex n → ℝ) :=
  applyCell (i.succ,0) (0,j.succ) (i.succ,j.succ)

lemma flipAt_preserves {a : ℝ} (ha : 0 < a) (ha' : a < 1) (i j : Fin n) :
    MeasurePreserving (flipAt i j) (tilted n a) (tilted n a) := by
  let μ := fun v : Vertex n => expMeasure (rate a v)
  have hprob (v : Vertex n) : IsProbabilityMeasure (μ v) := by
    apply isProbabilityMeasure_expMeasure
    unfold rate
    split_ifs <;> linarith
  apply array_stationary (μ := μ) (a := a) <;> simp [μ,rate,Ne.symm (Fin.succ_ne_zero i),Ne.symm (Fin.succ_ne_zero j)]

def Down (s : Finset (Fin n × Fin n)) : Prop :=
  ∀ i j : Fin n, (i,j) ∈ s → ∀ r t : Fin n, r ≤ i → t ≤ j → (r,t) ∈ s

structure Frontier (s : Finset (Fin n × Fin n)) (w G v : Vertex n → ℝ) : Prop where
  fresh : ∀ i j : Fin n, (i,j) ∉ s → v (i.succ,j.succ) = w (i.succ,j.succ)
  top : ∀ (i : Fin n) (y : Fin (n+1)), (∀ j, (i,j) ∈ s ↔ j.val < y.val) →
    v (i.succ,0) = horizontal G i y
  right : ∀ (x : Fin (n+1)) (j : Fin n), (∀ i, (i,j) ∈ s ↔ i.val < x.val) →
    v (0,j.succ) = vertical G x j

lemma frontier_empty {w G : Vertex n → ℝ} (hg : Recursion w G) :
    Frontier ∅ w G w := by
  refine ⟨fun _ _ _ => rfl,fun i y h => ?_,fun x j h => ?_⟩
  · have he : y = 0 := by
      by_contra hy
      exact Finset.notMem_empty _ ((h ⟨0,i.pos⟩).mpr (Fin.pos_of_ne_zero hy))
    rw [he,hg.bottom]
  · have he : x = 0 := by
      by_contra hx
      exact Finset.notMem_empty _ ((h ⟨0,j.pos⟩).mpr (Fin.pos_of_ne_zero hx))
    rw [he,hg.left]

lemma height_after {x : Fin (n+1)} {i : Fin n}
    (h : ∀ r : Fin n, (r = i ∨ r < i) ↔ r.val < x.val) : x = i.succ := by
  have hi := (h i).mp (Or.inl rfl)
  apply Fin.ext
  rw [Fin.val_succ]
  by_contra! hne
  let r : Fin n := ⟨i.val+1,by omega⟩
  have hr := (h r).mpr (by dsimp [r]; omega)
  simp only [Fin.ext_iff,Fin.lt_def,r] at hr
  omega

lemma frontier_insert {s : Finset (Fin n × Fin n)} {i j : Fin n}
    (hc : ∀ t, (i,t) ∈ s ↔ t < j) (hr : ∀ r, (r,j) ∈ s ↔ r < i)
    {w G v : Vertex n → ℝ} (hg : Recursion w G) (hv : Frontier s w G v) :
    Frontier (insert (i,j) s) w G (flipAt i j v) := by
  have h₁ := hv.top i j.castSucc (fun t => hc t)
  have h₂ := hv.right i.castSucc j (fun r => hr r)
  have h₃ := hv.fresh i j (by simp [hc])
  have h := flip_out hg i j
  rw [← h₁,← h₂,← h₃] at h
  have hi := (Fin.succ_ne_zero i).symm
  have hj := (Fin.succ_ne_zero j).symm
  constructor
  · intro r t ht
    simp only [Finset.mem_insert,Prod.mk.injEq,not_or] at ht
    have hne : (r.succ,t.succ) ≠ (i.succ,j.succ) := by simpa using ht.1
    simp [flipAt,applyCell,putCell,hne,hv.fresh r t ht.2]
  · intro r y hy
    by_cases he : r = i
    · subst r
      have hye : y = j.succ := height_after (fun t => by simpa [hc] using hy t)
      rw [hye]
      simpa [flipAt,applyCell,putCell,getCell,hj] using congrArg Prod.fst h
    · have htop := hv.top r y (fun t => by simpa [he] using hy t)
      simp [flipAt,applyCell,putCell,hj,he,htop]
  · intro x t hx
    by_cases he : t = j
    · subst t
      have hxe : x = i.succ := height_after (fun r => by simpa [hr] using hx r)
      rw [hxe]
      simpa [flipAt,applyCell,putCell,getCell,hi] using congrArg Prod.snd h
    · have hright := hv.right x t (fun r => by simpa [he] using hx r)
      simp [flipAt,applyCell,putCell,hi,he,hright]

lemma stationary_frontier {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (s : Finset (Fin n × Fin n)) (hd : Down s) :
    ∃ F : (Vertex n → ℝ) → (Vertex n → ℝ), MeasurePreserving F (tilted n a) (tilted n a) ∧
      ∀ w G, Recursion w G → Frontier s w G (F w) := by
  induction s using Finset.induction_on_max_value (fun z : Fin n × Fin n => z.1.val + z.2.val) with
  | empty => exact ⟨id,MeasurePreserving.id _,fun _ _ h => frontier_empty h⟩
  | insert z s hz hmax ih =>
    obtain ⟨i,j⟩ := z
    have lower (r t : Fin n) (hr : r ≤ i) (ht : t ≤ j) (hne : (r,t) ≠ (i,j)) :
        (r,t) ∈ s := by
      exact (Finset.mem_insert.mp (hd i j (Finset.mem_insert_self _ _) r t hr ht)).resolve_left hne
    have hd' : Down s := by
      intro r t hrt x y hx hy
      have h := hmax (r,t) hrt
      dsimp at h
      apply (Finset.mem_insert.mp (hd r t (Finset.mem_insert_of_mem hrt) x y hx hy)).resolve_left
      rintro he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      have heq : (r,t) = (x,y) := Prod.ext (by dsimp; omega) (by dsimp; omega)
      exact hz (heq ▸ hrt)
    have hc (t : Fin n) : (i,t) ∈ s ↔ t < j := by
      constructor
      · intro ht
        have h := hmax (i,t) ht
        dsimp at h
        have hne : t ≠ j := fun he => hz (he ▸ ht)
        omega
      · intro h
        exact lower _ _ le_rfl h.le (by simp [h.ne])
    have hr (r : Fin n) : (r,j) ∈ s ↔ r < i := by
      constructor
      · intro hr
        have h := hmax (r,j) hr
        dsimp at h
        have hne : r ≠ i := fun he => hz (he ▸ hr)
        omega
      · intro h
        exact lower _ _ h.le le_rfl (by simp [h.ne])
    obtain ⟨F,hF,hv⟩ := ih hd'
    exact ⟨flipAt i j ∘ F,(flipAt_preserves ha ha' i j).comp hF,
      fun w G hg => frontier_insert hc hr hg (hv w G hg)⟩

lemma stationary_triangle {a : ℝ} (ha : 0 < a) (ha' : a < 1) (n : ℕ) :
    ∃ F : (Vertex n → ℝ) → (Vertex n → ℝ), MeasurePreserving F (tilted n a) (tilted n a) ∧
      ∀ w G, Recursion w G → ∀ i : Fin n,
        F w (i.succ,0) = horizontal G i i.rev.castSucc ∧
        F w (0,i.succ) = vertical G i.rev.castSucc i := by
  let s := Finset.univ.filter (fun z : Fin n × Fin n => z.1.val + z.2.val + 2 ≤ n)
  have hd : Down s := by
    intro i j h r t hr ht
    simp [s] at h ⊢
    omega
  obtain ⟨F,hF,h⟩ := stationary_frontier ha ha' s hd
  refine ⟨F,hF,fun w G hg i => ⟨(h w G hg).top _ _ ?_, (h w G hg).right _ _ ?_⟩⟩ <;>
    intro j <;> simp [s,Fin.val_rev] <;> omega

lemma stationary_rectangle {a : ℝ} (ha : 0 < a) (ha' : a < 1) (x y : Fin (n+1)) :
    ∃ F : (Vertex n → ℝ) → (Vertex n → ℝ), MeasurePreserving F (tilted n a) (tilted n a) ∧
      ∀ w G, Recursion w G →
        (∀ i : Fin n, i.val < x.val → F w (i.succ,0) = horizontal G i y) ∧
        (∀ j : Fin n, j.val < y.val → F w (0,j.succ) = vertical G x j) := by
  let s := Finset.univ.filter (fun z : Fin n × Fin n => z.1.val < x.val ∧ z.2.val < y.val)
  have hd : Down s := by
    intro i j h r t hr ht
    simp [s] at h ⊢
    omega
  obtain ⟨F,hF,h⟩ := stationary_frontier ha ha' s hd
  exact ⟨F,hF,fun w G hg =>
    ⟨fun i hi => (h w G hg).top i y (fun j => by simp [s,hi]),
     fun j hj => (h w G hg).right x j (fun i => by simp [s,hj])⟩⟩

def columns (w : Vertex n → ℝ) : Fin (n+1) → Fin (n+1) → ℝ :=
  Fin.induction (motive := fun _ => Fin (n+1) → ℝ)
    (Fin.induction (motive := fun _ => ℝ) (w (0,0)) (fun j prev => w (0,j.succ) + prev))
    (fun i prev => Fin.induction (motive := fun _ => ℝ) (w (i.succ,0) + prev 0)
      (fun j below => w (i.succ,j.succ) + max below (prev j.succ)))

def passage (w : Vertex n → ℝ) (v : Vertex n) := columns w v.1 v.2

lemma passage_recursion (w : Vertex n → ℝ) : Recursion w (passage w) := by
  constructor
  · rfl
  · intro i
    simp [horizontal,passage,columns,Fin.induction_succ]
  · intro j
    simp [vertical,passage,columns,Fin.induction_succ]
  · intro i j
    simp [passage,columns,Fin.induction_succ]

lemma recursion_unique {w G : Vertex n → ℝ} (h : Recursion w G) : G = passage w := by
  have g := passage_recursion w
  funext ⟨i,j⟩
  induction i using Fin.induction generalizing j with
  | zero =>
    induction j using Fin.induction with
    | zero => rw [h.base,g.base]
    | succ j ih =>
      have ha := h.left j
      have hb := g.left j
      unfold vertical at ha hb
      linarith
  | succ i hi =>
    induction j using Fin.induction with
    | zero =>
      have ha := h.bottom i
      have hb := g.bottom i
      unfold horizontal at ha hb
      linarith [hi 0]
    | succ j hj => rw [h.step,g.step,hj,hi]
open MeasureTheory ProbabilityTheory Set
open scoped Classical
variable {n : ℕ} {w G : Vertex n → ℝ}

lemma step_level {a b : Vertex n} (h : IsStep a b) : level b = level a + 1 := by
  unfold level
  rcases h with ⟨h,h'⟩|⟨h,h'⟩ <;> rw [h,h'] <;> omega

lemma horizontal_le (h : Recursion w G) (i : Fin n) (y : Fin (n+1)) :
    G (i.castSucc,y) + w (i.succ,y) ≤ G (i.succ,y) := by
  cases y using Fin.cases with
  | zero =>
    have he := h.bottom i
    unfold horizontal at he
    linarith
  | succ j =>
    rw [h.step,add_comm]
    exact add_le_add_right (le_max_right _ _) _

lemma vertical_le (h : Recursion w G) (x : Fin (n+1)) (j : Fin n) :
    G (x,j.castSucc) + w (x,j.succ) ≤ G (x,j.succ) := by
  cases x using Fin.cases with
  | zero =>
    have he := h.left j
    unfold vertical at he
    linarith
  | succ i =>
    rw [h.step,add_comm]
    exact add_le_add_right (le_max_left _ _) _

lemma recursion_step_le (h : Recursion w G) {a b : Vertex n} (hs : IsStep a b) :
    G a + w b ≤ G b := by
  obtain ⟨x,y⟩ := a
  obtain ⟨x',y'⟩ := b
  rcases hs with ⟨he,he'⟩|⟨he,he'⟩ <;> dsimp at he he'
  · subst y'
    let i : Fin n := ⟨x.val,by omega⟩
    have e : x' = i.succ := Fin.ext he
    rw [e]
    exact horizontal_le h i y
  · subst x'
    let j : Fin n := ⟨y.val,by omega⟩
    have e : y' = j.succ := Fin.ext he'
    rw [e]
    exact vertical_le h x j

lemma recursion_pred (h : Recursion w G) (v : Vertex n) (hv : 0 < level v) :
    ∃ u, IsStep u v ∧ G u + w v = G v := by
  obtain ⟨x,y⟩ := v
  cases x using Fin.cases with
  | zero =>
    cases y using Fin.cases with
    | zero => simp [level] at hv
    | succ j =>
      have he := h.left j
      unfold vertical at he
      exact ⟨(0,j.castSucc),Or.inr ⟨rfl,rfl⟩,by linarith⟩
  | succ i =>
    cases y using Fin.cases with
    | zero =>
      have he := h.bottom i
      unfold horizontal at he
      exact ⟨(i.castSucc,0),Or.inl ⟨rfl,rfl⟩,by linarith⟩
    | succ j =>
      rcases le_total (G (i.succ,j.castSucc)) (G (i.castSucc,j.succ)) with he|he
      · exact ⟨(i.castSucc,j.succ),Or.inl ⟨rfl,rfl⟩,by rw [h.step,max_eq_right he,add_comm]⟩
      · exact ⟨(i.succ,j.castSucc),Or.inr ⟨rfl,rfl⟩,by rw [h.step,max_eq_left he,add_comm]⟩

lemma side_succ (w : Vertex n → ℝ) (p : Route n) (j : Fin (2*n)) :
    sideScore w (Finset.Iic j.succ) p =
      sideScore w (Finset.Iic j.castSucc) p + w (p j.succ) := by
  have he : Finset.Iic j.succ = insert j.succ (Finset.Iic j.castSucc) := by
    ext k
    simp only [Finset.mem_Iic,Finset.mem_insert,Fin.le_def,Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]
    omega
  rw [sideScore,he,Finset.sum_insert (by simp [Fin.le_def]),add_comm]
  rfl

lemma side_zero (w : Vertex n → ℝ) (p : Route n) :
    sideScore w (Finset.Iic 0) p = w (p 0) := by
  have h : Finset.Iic (0 : Fin (2*n+1)) = {0} := by
    ext i
    simp only [Finset.mem_Iic,Finset.mem_singleton,Fin.le_def,Fin.ext_iff,Fin.val_zero,Nat.le_zero]
  simp [sideScore,h]

lemma side_le_recursion (h : Recursion w G) {p : Route n} (hp : p ∈ paths n)
    (k : Fin (2*n+1)) : sideScore w (Finset.Iic k) p ≤ G (p k) := by
  induction k using Fin.induction with
  | zero => rw [side_zero,(path_iff.mp hp).1,h.base]
  | succ j ih =>
    rw [side_succ]
    exact (add_le_add_left ih _).trans (recursion_step_le h ((path_iff.mp hp).2.2 j))

lemma maximizing_prefix (h : Recursion w G) (k : Fin (2*n+1)) (q : Route n)
    (hl : level (q k) = k.val) (he : q (Fin.last (2*n)) = (Fin.last n,Fin.last n))
    (hs : ∀ j : Fin (2*n), k ≤ j.castSucc → IsStep (q j.castSucc) (q j.succ)) :
    ∃ p ∈ paths n, (∀ r, k ≤ r → p r = q r) ∧ sideScore w (Finset.Iic k) p = G (p k) := by
  induction k using Fin.induction generalizing q with
  | zero =>
    have hz : q 0 = (0,0) := by
      simp only [level,Fin.val_zero] at hl
      apply Prod.ext <;> apply Fin.ext <;> simp only [Fin.val_zero] <;> omega
    exact ⟨q,path_iff.mpr ⟨hz,he,fun j => hs j (Fin.zero_le _)⟩,fun _ _ => rfl,
      by rw [side_zero,hz,h.base]⟩
  | succ j ih =>
    obtain ⟨u,hu,hg⟩ := recursion_pred h (q j.succ) (by rw [hl,Fin.val_succ]; omega)
    let r := Function.update q j.castSucc u
    have hr : r j.castSucc = u := Function.update_self _ _ _
    have hr' (i) (hi : j.succ ≤ i) : r i = q i := by
      have hne : i ≠ j.castSucc := by
        simp only [Fin.le_def,Fin.val_succ] at hi
        simp only [ne_eq,Fin.ext_iff,Fin.val_castSucc]
        omega
      simp [r,hne]
    have hl' : level (r j.castSucc) = j.castSucc.val := by
      have he' := step_level hu
      rw [hl,Fin.val_succ] at he'
      rw [hr,Fin.val_castSucc]
      omega
    have hs' (i : Fin (2*n)) (hi : j.castSucc ≤ i.castSucc) :
        IsStep (r i.castSucc) (r i.succ) := by
      rcases (Fin.castSucc_le_castSucc_iff.mp hi).eq_or_lt with heq|hlt
      · subst i
        rw [hr,hr' _ le_rfl]
        exact hu
      · have hi' : j.succ ≤ i.castSucc := by simpa [Fin.le_def] using hlt
        rw [hr' _ hi',hr' _ (Fin.succ_le_succ_iff.mpr hlt.le)]
        exact hs i hi'
    obtain ⟨p,hp,hpr,sp⟩ := ih r hl' ((hr' _ (Fin.le_last _)).trans he) hs'
    have hpq (i) (hi : j.succ ≤ i) : p i = q i :=
      (hpr _ ((show j.castSucc < j.succ from Fin.castSucc_lt_succ).le.trans hi)).trans (hr' _ hi)
    exact ⟨p,hp,hpq,by rw [side_succ,sp,hpr _ le_rfl,hr,hpq _ le_rfl,hg]⟩

lemma profile_eq_passage {p : Route n} (hp : p ∈ paths n) (k : Fin (2*n+1)) (w : Vertex n → ℝ) :
    profile (Finset.Iic k) k (p k) w = passage w (p k) := by
  have h := passage_recursion w
  obtain ⟨q,hq,he,hs⟩ := profile_attained (Finset.Iic k) k
    (u := p k) ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩ w
  obtain ⟨r,hr,hrp,hsr⟩ := maximizing_prefix h k p (path_level hp k)
    (path_iff.mp hp).2.1 (fun j _ => (path_iff.mp hp).2.2 j)
  apply le_antisymm
  · have hu := side_le_recursion h hq k
    rwa [he,hs] at hu
  · have hl := side_le_profile hr (Finset.Iic k) k w
    rwa [hsr,hrp k le_rfl] at hl

lemma passage_last (w : Vertex n → ℝ) :
    passage w (Fin.last n,Fin.last n) = score w (winner w) := by
  let k := Fin.last (2*n)
  have h (p : Route n) : sideScore w (Finset.Iic k) p = score w p := by
    have e : Finset.Iic k = Finset.univ := by ext i; simp [k,Fin.le_last]
    rw [e]; rfl
  have hp := winner_mem w
  have he := profile_eq_passage hp k w
  obtain ⟨q,hq,_,hs⟩ := profile_attained (Finset.Iic k) k
    (u := winner w k) ⟨_,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩ w
  have hu := (winner_wins w).2 _ hq
  have hl := side_le_profile hp (Finset.Iic k) k w
  rw [← h q,hs,he,show winner w k = _ from (path_iff.mp hp).2.1] at hu
  rw [h,he,show winner w k = _ from (path_iff.mp hp).2.1] at hl
  exact le_antisymm hu hl

def mirror (v : Vertex n) : Vertex n := (v.1.rev,v.2.rev)

def backwards (p : Route n) : Route n := fun k => mirror (p k.rev)

lemma mirror_involutive (v : Vertex n) : mirror (mirror v) = v := by simp [mirror]
lemma backwards_involutive (p : Route n) : backwards (backwards p) = p := by
  funext k
  simp [backwards,mirror_involutive]

lemma mirror_step {u v : Vertex n} (h : IsStep u v) :
    IsStep (mirror v) (mirror u) := by
  simp only [IsStep,mirror,Fin.val_rev]
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact Or.inl ⟨by omega,congrArg Fin.rev h₂.symm⟩
  · exact Or.inr ⟨congrArg Fin.rev h₁.symm,by omega⟩

lemma backwards_mem {p : Route n} (hp : p ∈ paths n) : backwards p ∈ paths n := by
  obtain ⟨h₀,h₁,h⟩ := path_iff.mp hp
  apply path_iff.mpr
  constructor
  · simp [backwards,mirror,h₁]
  constructor
  · simp [backwards,mirror,h₀]
  intro j
  simpa [backwards,Fin.rev_castSucc,Fin.rev_succ] using mirror_step (h j.rev)


lemma suffix_score (w : Vertex n → ℝ) (j : Fin (2*n)) (p : Route n) :
    sideScore w (Finset.Ioi j.castSucc) p =
      sideScore (w ∘ mirror) (Finset.Iic j.succ.rev) (backwards p) := by
  refine Finset.sum_bij' (fun i _ => i.rev) (fun i _ => i.rev) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have h := Finset.mem_Ioi.mp hi
    exact Finset.mem_Iic.mpr (Fin.rev_le_rev.mpr (show j.succ ≤ i from h))
  · intro i hi
    have h := Fin.rev_le_rev.mpr (Finset.mem_Iic.mp hi)
    rw [Fin.rev_rev] at h
    apply Finset.mem_Ioi.mpr
    exact lt_of_lt_of_le Fin.castSucc_lt_succ h
  · intros; exact Fin.rev_rev _
  · intros; exact Fin.rev_rev _
  · intro i _
    simp [backwards,mirror_involutive]

lemma suffix_profile {p : Route n} (hp : p ∈ paths n) (j : Fin (2*n)) (w : Vertex n → ℝ) :
    profile (Finset.Ioi j.castSucc) j.succ (p j.succ) w =
      passage (w ∘ mirror) (mirror (p j.succ)) := by
  have h := passage_recursion (w ∘ mirror)
  obtain ⟨q,hq,he,hs⟩ := profile_attained (Finset.Ioi j.castSucc) j.succ
    (u := p j.succ) ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩ w
  apply le_antisymm
  · rw [← hs,suffix_score,← he]
    have hu := side_le_recursion h (backwards_mem hq) j.succ.rev
    simpa only [backwards,Fin.rev_rev] using hu
  · have hb := backwards_mem hp
    obtain ⟨r,hr,her,hsr⟩ := maximizing_prefix h j.succ.rev (backwards p) (path_level hb _)
      (path_iff.mp hb).2.1 (fun i _ => (path_iff.mp hb).2.2 i)
    have hev : r j.succ.rev = mirror (p j.succ) := by
      simpa only [backwards,Fin.rev_rev] using her j.succ.rev le_rfl
    have hv : backwards r j.succ = p j.succ := by rw [backwards,hev,mirror_involutive]
    have hl := side_le_profile (backwards_mem hr) (Finset.Ioi j.castSucc) j.succ w
    rwa [suffix_score,backwards_involutive,hsr,hev,hv] at hl

lemma edge_passage (j : Fin (2*n)) {e : Edge n} (he : e ∈ edges j) (w : Vertex n → ℝ) :
    edgeScore j e w = passage w e.1 + passage (w ∘ mirror) (mirror e.2) := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
  exact congrArg₂ (· + ·) (profile_eq_passage hp j.castSucc w) (suffix_profile hp j w)
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
variable {n : ℕ}

lemma scale_exp {r : ℝ} (hr : 0 < r) :
    MeasurePreserving (fun x : ℝ => x/r) (expMeasure 1) (expMeasure r) := by
  have h₁ := isProbabilityMeasure_expMeasure (show (0 : ℝ) < 1 by norm_num)
  have hr' := isProbabilityMeasure_expMeasure hr
  have hf : Measurable (fun x : ℝ => x/r) := measurable_id.div_const _
  refine ⟨hf,Measure.ext_of_Iic _ _ fun x => ?_⟩
  have he : (fun y : ℝ => y/r) ⁻¹' Iic x = Iic (x*r) := by
    ext y
    exact div_le_iff₀ hr
  rw [Measure.map_apply hf measurableSet_Iic,he,← ofReal_cdf,← ofReal_cdf,
    cdf_expMeasure_eq zero_lt_one,cdf_expMeasure_eq hr,one_mul,mul_comm x r]
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx,ite_eq_left (mul_nonneg hr.le hx)]
  · rw [ite_eq_right hx,ite_eq_right (not_le.mpr (mul_neg_of_pos_of_neg hr (not_le.mp hx)))]

def rescale (a : ℝ) (w : Vertex n → ℝ) (v : Vertex n) := w v / rate a v

lemma rescale_preserves (n : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    MeasurePreserving (rescale a) (grid n) (tilted n a) := by
  have hr (v : Vertex n) : 0 < rate a v := by unfold rate; split_ifs <;> linarith
  have h₁ := isProbabilityMeasure_expMeasure (show (0 : ℝ) < 1 by norm_num)
  have hf (v : Vertex n) := scale_exp (hr v)
  refine ⟨Measurable.of_eval fun v => (hf v).measurable.comp (measurable_pi_apply v),?_⟩
  change (Measure.pi (fun _ : Vertex n => expMeasure 1)).map
    (fun w v => w v / rate a v) = _
  rw [Measure.pi_map_pi (μ := fun _ => expMeasure 1)
    (f := fun v x => x / rate a v) (fun v => (hf v).measurable.aemeasurable)]
  exact congrArg Measure.pi (funext fun v => (hf v).map_eq)

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

lemma exp_moment_scalar {r s : ℝ} (hr : 0 < r) (hs : |s| ≤ r/2) :
    r/(r-s) * Real.exp (-s/r) ≤ Real.exp (2 * (s/r)^2) := by
  have h : 0 < r - s := by linarith [(abs_le.mp hs).2]
  calc
    _ ≤ Real.exp (r/(r-s) - 1) * Real.exp (-s/r) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (r/(r-s)-1)]) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_add,Real.exp_le_exp]
      have hh := mul_nonneg (sq_nonneg s) (show 0 ≤ r-2*s by linarith [(abs_le.mp hs).2])
      field_simp
      nlinarith

lemma exp_moment_density {r s : ℝ} (hr : 0 < r) (hs : s < r) (x : ℝ) :
    exponentialPDF r x * ENNReal.ofReal (Real.exp (s * (x - 1/r))) =
      ENNReal.ofReal (r/(r-s) * Real.exp (-s/r)) * exponentialPDF (r-s) x := by
  rcases lt_or_ge x 0 with hx|hx
  · simp [exponentialPDF_of_neg hx]
  have h := sub_pos.mpr hs
  rw [exponentialPDF_of_nonneg hx,exponentialPDF_of_nonneg hx,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_assoc,← Real.exp_add,
    mul_mul_mul_comm (r/(r-s)) _ (r-s),div_mul_cancel₀ _ h.ne',← Real.exp_add]
  congr 2
  ring

lemma exp_moment {r s : ℝ} (hr : 0 < r) (hs : |s| ≤ r/2) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (s * (x - 1/r))) ∂expMeasure r) ≤
      ENNReal.ofReal (Real.exp (2 * (s/r)^2)) := by
  have h : s < r := by linarith [(abs_le.mp hs).2]
  have hm (a : ℝ) : Measurable (exponentialPDF a) := (measurable_exponentialPDFReal _).ennreal_ofReal
  have he : expMeasure r = volume.withDensity (exponentialPDF r) := rfl
  rw [he,lintegral_withDensity_eq_lintegral_mul _ (hm r) (by fun_prop)]
  simp only [Pi.mul_apply,exp_moment_density hr h]
  rw [lintegral_const_mul _ (hm _),lintegral_exponentialPDF_eq_one (sub_pos.mpr h),mul_one]
  exact ENNReal.ofReal_le_ofReal (exp_moment_scalar hr hs)


section
variable {ι : Type} [Fintype ι]

lemma product_moment (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ι → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) (A : Finset ι) :
    (∫⁻ w, ∏ i ∈ A, f i (w i) ∂Measure.pi μ) = ∏ i ∈ A, ∫⁻ x, f i x ∂μ i := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    let g : (ι → ℝ) → ℝ≥0∞ := fun w => ∏ j ∈ A, f j (w j)
    have hg : Measurable g :=
      Finset.measurable_fun_prod _ fun j _ => (hf j).comp (measurable_pi_apply j)
    have hfix (w : ι → ℝ) (x : ℝ) : g (Function.update w i x) = g w := by
      exact Finset.prod_congr rfl fun j hj => by
        have hne : j ≠ i := fun he => hi (he ▸ hj)
        simp [hne]
    simp_rw [Finset.prod_insert hi]
    rw [← ih,← lintegral_const_mul _ hg]
    apply lintegral_eq_of_lmarginal_eq {i} (((hf i).comp (measurable_pi_apply i)).mul hg)
      (measurable_const.mul hg)
    rw [lmarginal_singleton,lmarginal_singleton]
    funext w
    simp only [Pi.mul_apply,Function.comp_apply,Function.update_self,hfix,lintegral_const,
      measure_univ,mul_one,lintegral_mul_const _ (hf i)]

def centered (r : ι → ℝ) (A : Finset ι) (w : ι → ℝ) := ∑ i ∈ A, (w i - 1/r i)

lemma sum_moment {r : ι → ℝ} (hr : ∀ i, 0 < r i) (A : Finset ι) {s : ℝ}
    (hs : ∀ i ∈ A, |s| ≤ r i/2) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (s * centered r A w))
      ∂Measure.pi (fun i => expMeasure (r i))) ≤
      ENNReal.ofReal (Real.exp (∑ i ∈ A, 2 * (s/r i)^2)) := by
  have hm (i : ι) : IsProbabilityMeasure (expMeasure (r i)) := isProbabilityMeasure_expMeasure (hr i)
  let f := fun i (x : ℝ) => ENNReal.ofReal (Real.exp (s*(x-1/r i)))
  have hf (i : ι) : Measurable (f i) := by unfold f; fun_prop
  simp only [centered,Finset.mul_sum,Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  rw [product_moment (fun i => expMeasure (r i)) f hf A]
  exact Finset.prod_le_prod (fun i hi => exp_moment (hr i) (hs i hi))

lemma signed_tail {r : ι → ℝ} (hr : ∀ i, 0 < r i) (A : Finset ι) {s : ℝ}
    (hs : ∀ i ∈ A, |s| ≤ r i/2) (b : ℝ) :
    (Measure.pi (fun i => expMeasure (r i))).real {w | b ≤ s * centered r A w} ≤
      Real.exp ((∑ i ∈ A, 2 * (s/r i)^2) - b) := by
  let μ := Measure.pi (fun i => expMeasure (r i))
  have hm (i : ι) : IsProbabilityMeasure (expMeasure (r i)) := isProbabilityMeasure_expMeasure (hr i)
  let S := {w | b ≤ s * centered r A w}
  have hS : MeasurableSet S := by
    apply measurableSet_le measurable_const
    unfold centered
    fun_prop
  have hb : (∫⁻ w, S.indicator (fun _ => ENNReal.ofReal (Real.exp b)) w ∂μ) ≤
      ENNReal.ofReal (Real.exp (∑ i ∈ A, 2 * (s/r i)^2)) := by
    refine (lintegral_mono ?_).trans (sum_moment hr A hs)
    intro w
    by_cases hw : w ∈ S
    · rw [Set.indicator_of_mem hw]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hw)
    · rw [Set.indicator_of_notMem hw]; exact bot_le
  rw [lintegral_indicator hS,setLIntegral_const] at hb
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] at h
  rw [Real.exp_sub,le_div_iff₀' (Real.exp_pos _)]
  exact h
end

section
variable {ι : Type} [Fintype ι]

lemma two_tail {r : ι → ℝ} (hr : ∀ i, 0 < r i) (A : Finset ι) {s : ℝ}
    (hs : 0 ≤ s) (hb : ∀ i ∈ A, s ≤ r i/2) (b : ℝ) :
    (Measure.pi (fun i => expMeasure (r i))).real {w | b ≤ |centered r A w|} ≤
      2 * Real.exp ((∑ i ∈ A, 2 * (s/r i)^2) - s*b) := by
  have hm (i : ι) : IsProbabilityMeasure (expMeasure (r i)) := isProbabilityMeasure_expMeasure (hr i)
  have h₁ := signed_tail hr A (s := s) (by simpa [abs_of_nonneg hs]) (s*b)
  have h₂ := signed_tail hr A (s := -s) (by simpa [abs_of_nonneg hs]) (s*b)
  simp only [neg_div,neg_sq] at h₂
  rw [two_mul]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add h₁ h₂))
  intro w hw
  rcases le_abs.mp (show b ≤ |centered r A w| from hw) with hp|hn
  · exact Or.inl (mul_le_mul_of_nonneg_left hp hs)
  · exact Or.inr (by rw [Set.mem_ofPred_eq,neg_mul,← mul_neg]; exact mul_le_mul_of_nonneg_left hn hs)

lemma relative_tail {r : ι → ℝ} (hr : ∀ i, 0 < r i) (A : Finset ι) {c : ℝ}
    (hc : 0 < c) (he : ∀ i ∈ A, r i = c) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (Measure.pi (fun i => expMeasure (r i))).real
      {w | A.card*u/c ≤ |centered r A w|} ≤
        2 * Real.exp (-(A.card:ℝ) * u^2 / 8) := by
  have hb (i) (hi : i ∈ A) : c*u/4 ≤ r i/2 := by rw [he i hi]; nlinarith
  refine (two_tail hr A (by positivity) hb _).trans (le_of_eq ?_)
  have he' : (∑ i ∈ A, 2 * (c*u/4/r i)^2) = ∑ _i ∈ A, 2 * (c*u/4/c)^2 :=
    Finset.sum_congr rfl fun i hi => by rw [he i hi]
  rw [he',Finset.sum_const,nsmul_eq_mul]
  congr 2
  field_simp
  ring

lemma absolute_tail {r : ι → ℝ} (hr : ∀ i, 0 < r i) (A : Finset ι)
    (hmin : ∀ i ∈ A, 1/4 ≤ r i) {R b : ℝ} (hR : 0 < R) (hc : A.card ≤ 2*R)
    (hb : 0 ≤ b) (hb' : b ≤ R) :
    (Measure.pi (fun i => expMeasure (r i))).real {w | b ≤ |centered r A w|} ≤
      2 * Real.exp (-(b^2/R) / 256) := by
  let s := b/(128*R)
  have hs : 0 ≤ s := by unfold s; positivity
  have hs' : s ≤ 1/128 := by
    rw [show s = b/(128*R) from rfl,div_le_iff₀ (by positivity)]; linarith
  have h (i) (hi : i ∈ A) : s ≤ r i/2 := by linarith [hmin i hi]
  refine (two_tail hr A hs h b).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ?_) (by norm_num))
  have hsum : (∑ i ∈ A, 2 * (s/r i)^2) ≤ 2*R * (32*s^2) := by
    calc
      _ ≤ ∑ _i ∈ A, 32*s^2 := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hu : s/r i ≤ 4*s := by
          rw [div_le_iff₀ (hr i)]
          nlinarith [hmin i hi]
        nlinarith [div_nonneg hs (hr i).le]
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hc (by positivity)
  refine (sub_le_sub hsum (le_refl (s*b))).trans (le_of_eq ?_)
  unfold s
  field_simp
  ring

end
open MeasureTheory ProbabilityTheory Set
open scoped Classical
variable {n : ℕ}

def initial (x : Fin (n+1)) := Finset.univ.filter fun i : Fin n => i.val < x.val

lemma initial_succ (i : Fin n) : initial i.succ = insert i (initial i.castSucc) := by
  ext j
  simp only [initial,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
    Fin.val_castSucc,Fin.val_succ,Fin.ext_iff]
  omega

lemma initial_card (x : Fin (n+1)) : (initial x).card = x.val := by
  induction x using Fin.induction with
  | zero => simp [initial]
  | succ i ih =>
    rw [initial_succ,Finset.card_insert_of_notMem (by simp [initial]),ih]
    rfl

lemma horizontal_sum (G : Vertex n → ℝ) (x y : Fin (n+1)) :
    ∑ i ∈ initial x, horizontal G i y = G (x,y) - G (0,y) := by
  induction x using Fin.induction with
  | zero => simp [initial]
  | succ i ih =>
    rw [initial_succ,Finset.sum_insert (by simp [initial]),ih,horizontal]
    ring

lemma vertical_sum (G : Vertex n → ℝ) (x y : Fin (n+1)) :
    ∑ j ∈ initial y, vertical G x j = G (x,y) - G (x,0) := by
  induction y using Fin.induction with
  | zero => simp [initial]
  | succ j ih =>
    rw [initial_succ,Finset.sum_insert (by simp [initial]),ih,vertical]
    ring

lemma tilted_tail {a R b : ℝ} (ha : 1/4 ≤ a) (ha' : a ≤ 3/4)
    (hR : 0 < R) (hb : 0 ≤ b) (hb' : b ≤ R)
    {F : (Vertex n → ℝ) → (Vertex n → ℝ)} (hF : MeasurePreserving F (grid n) (tilted n a))
    (A : Finset (Fin n)) (hc : (A.card : ℝ) ≤ 2*R) (f : Fin n → Vertex n)
    (hi : Function.Injective f) (c : ℝ) (hf : ∀ i, rate a (f i) = c) :
    (grid n).real {w | b ≤ |(∑ i ∈ A, F w (f i)) - A.card/c|} ≤
      2 * Real.exp (-(b^2/R) / 256) := by
  have hmin (v : Vertex n) : 1/4 ≤ rate a v := by unfold rate; split_ifs <;> linarith
  have hr (v : Vertex n) : 0 < rate a v := by linarith [hmin v]
  let S := {v | b ≤ |centered (rate a) (A.image f) v|}
  have hm : MeasurableSet S := by
    apply measurableSet_le measurable_const
    unfold centered
    fun_prop
  have he : {w | b ≤ |(∑ i ∈ A, F w (f i)) - A.card/c|} = F ⁻¹' S := by
    ext w
    simp only [S,mem_preimage,mem_ofPred_eq,centered,Finset.sum_image hi.injOn,
      Finset.sum_sub_distrib,hf,Finset.sum_const,nsmul_eq_mul,mul_one_div]
  rw [he,Measure.real,← Measure.map_apply hF.measurable hm,hF.map_eq]
  exact absolute_tail hr (A.image f) (fun v _ => hmin v) hR
    (by rwa [Finset.card_image_of_injective _ hi]) hb hb'

def tiltedPassage (a : ℝ) (w : Vertex n → ℝ) := passage (rescale a w)

def shape (a : ℝ) (v : Vertex n) := (v.1.val : ℝ)/a + (v.2.val : ℝ)/(1-a)

lemma passage_tail {a R b : ℝ} (ha : 1/4 ≤ a) (ha' : a ≤ 3/4)
    (hR : 0 < R) (hb : 0 ≤ b) (hb' : b ≤ R) (hc : (n : ℝ) ≤ 2*R) (v : Vertex n) :
    (grid n).real {w | 2*b ≤ |tiltedPassage a w v - w (0,0) - shape a v|} ≤
      4 * Real.exp (-(b^2/R) / 256) := by
  obtain ⟨x,y⟩ := v
  have hx : ((initial x).card : ℝ) ≤ 2*R := by
    rw [initial_card]
    exact le_trans (by exact_mod_cast (show x.val ≤ n by omega)) hc
  have hy : ((initial y).card : ℝ) ≤ 2*R := by
    rw [initial_card]
    exact le_trans (by exact_mod_cast (show y.val ≤ n by omega)) hc
  have ha₀ : 0 < a := by linarith
  have ha₁ : a < 1 := by linarith
  have hp := rescale_preserves n ha₀ ha₁
  obtain ⟨F,hF,h⟩ := stationary_rectangle ha₀ ha₁ x y
  have h₁ := tilted_tail ha ha' hR hb hb' hp (initial x) hx (fun i => (i.succ,0))
    (by intro i j h; simpa using h) a (by intro i; simp [rate])
  have h₂ := tilted_tail ha ha' hR hb hb' (hF.comp hp) (initial y) hy (fun j => (0,j.succ))
    (by intro i j h; simpa using h) (1-a) (by intro j; simp [rate])
  rw [initial_card] at h₁ h₂
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add h₁ h₂).trans (by linarith)))
  intro w hw
  have hg : Recursion (rescale a w) (tiltedPassage a w) := passage_recursion _
  have hor : (∑ i ∈ initial x, rescale a w (i.succ,0)) =
      tiltedPassage a w (x,0) - w (0,0) := by
    have hbase : tiltedPassage a w (0,0) = w (0,0) := by rw [hg.base]; simp [rescale,rate]
    rw [← hbase,← horizontal_sum]
    exact Finset.sum_congr rfl fun i _ => (hg.bottom i).symm
  have ver : (∑ j ∈ initial y, (F ∘ rescale a) w (0,j.succ)) =
      tiltedPassage a w (x,y) - tiltedPassage a w (x,0) := by
    rw [← vertical_sum]
    exact Finset.sum_congr rfl fun j hj => (h _ _ hg).2 j (Finset.mem_filter.mp hj).2
  simp only [mem_union,mem_ofPred_eq,hor,ver,shape] at hw ⊢
  by_contra! hn
  rcases le_abs.mp hw with hpos|hneg <;>
    linarith [(abs_lt.mp hn.1).1,(abs_lt.mp hn.1).2,(abs_lt.mp hn.2).1,(abs_lt.mp hn.2).2]

lemma passage_uniform {a R b : ℝ} (ha : 1/4 ≤ a) (ha' : a ≤ 3/4)
    (hR : 0 < R) (hb : 0 ≤ b) (hb' : b ≤ R) (hc : (n : ℝ) ≤ 2*R) :
    (grid n).real {w | ∃ v, 2*b ≤ |tiltedPassage a w v - w (0,0) - shape a v|} ≤
      ((n : ℝ)+1)^2 * (4 * Real.exp (-(b^2/R) / 256)) := by
  let s (v : Vertex n) := {w | 2*b ≤ |tiltedPassage a w v - w (0,0) - shape a v|}
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le Finset.univ s).trans
    ((Finset.sum_le_sum fun v _ => passage_tail ha ha' hR hb hb' hc v).trans ?_))
  · rintro w ⟨v,hv⟩
    exact mem_iUnion₂.mpr ⟨v,Finset.mem_univ _,hv⟩
  · simp [Vertex,sq]

lemma staircase_tails {a R b : ℝ} (ha : 1/4 ≤ a) (ha' : a ≤ 3/4)
    (hR : 0 < R) (hb : 0 ≤ b) (hb' : b ≤ R)
    (A : Finset (Fin n)) (hc : (A.card : ℝ) ≤ 2*R) :
    (grid n).real {w |
      b ≤ |(∑ i ∈ A, horizontal (tiltedPassage a w) i i.rev.castSucc) - A.card/a| ∨
      b ≤ |(∑ i ∈ A, vertical (tiltedPassage a w) i.rev.castSucc i) - A.card/(1-a)|} ≤
      4 * Real.exp (-(b^2/R) / 256) := by
  have ha₀ : 0 < a := by linarith
  have ha₁ : a < 1 := by linarith
  obtain ⟨F,hF,h⟩ := stationary_triangle ha₀ ha₁ n
  have hp := hF.comp (rescale_preserves n ha₀ ha₁)
  have h₁ := tilted_tail ha ha' hR hb hb' hp A hc (fun i => (i.succ,0))
    (by intro i j h; simpa using h) a (by intro i; simp [rate])
  have h₂ := tilted_tail ha ha' hR hb hb' hp A hc (fun i => (0,i.succ))
    (by intro i j h; simpa using h) (1-a) (by intro i; simp [rate])
  have hh (w : Vertex n → ℝ) (i : Fin n) := (h _ _ (passage_recursion (rescale a w)) i).1
  have hv (w : Vertex n → ℝ) (i : Fin n) := (h _ _ (passage_recursion (rescale a w)) i).2
  simp only [Function.comp_apply,hh,hv] at h₁ h₂
  exact (measureReal_union_le _ _).trans ((add_le_add h₁ h₂).trans (by linarith))
open MeasureTheory ProbabilityTheory Set
open scoped Classical
variable {n : ℕ} {w : Vertex n → ℝ} {p : Route n}

lemma path_mono (hp : p ∈ paths n) : Monotone p := by
  apply Fin.monotone_iff_le_succ.mpr
  intro j
  rcases (path_iff.mp hp).2.2 j with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact ⟨by rw [Fin.le_def,h₁]; omega,h₂.ge⟩
  · exact ⟨h₁.ge,by rw [Fin.le_def,h₂]; omega⟩

lemma path_axis (hp : p ∈ paths n) :
    (∀ k, (p k).1 = 0 → (p k).2 = 0) ∨ (∀ k, (p k).2 = 0 → (p k).1 = 0) := by
  by_contra! h
  obtain ⟨⟨i,hi,hi'⟩,j,hj,hj'⟩ := h
  rcases le_total i j with hij|hji
  · exact hi' (le_antisymm ((path_mono hp hij).2.trans hj.le) (Fin.zero_le _))
  · exact hj' (le_antisymm ((path_mono hp hji).1.trans hi.le) (Fin.zero_le _))

lemma path_tilt_choice (hp : p ∈ paths n) (d : ℝ) :
    ∃ a : ℝ, (a = 1/2-d ∨ a = 1/2+d) ∧ ∀ k,
      (rate (1/2) (p k) = 1 ∧ rate a (p k) = 1) ∨
      (rate (1/2) (p k) = 1/2 ∧ rate a (p k) = 1/2-d) := by
  rcases path_axis hp with h|h
  · refine ⟨1/2-d,Or.inl rfl,fun k => ?_⟩
    by_cases hk : (p k).1 = 0
    · exact Or.inl (by simp [rate,hk,h k hk])
    by_cases h' : (p k).2 = 0
    · exact Or.inr (by simp [rate,hk,h'])
    · exact Or.inl (by simp [rate,hk,h'])
  · refine ⟨1/2+d,Or.inr rfl,fun k => ?_⟩
    by_cases hk : (p k).2 = 0
    · exact Or.inl (by simp [rate,hk,h k hk])
    by_cases h' : (p k).1 = 0
    · right; simp only [rate,h',ite_true,ite_eq_right hk]; constructor <;> ring
    · exact Or.inl (by simp [rate,hk,h'])

lemma tilt_gain (hp : p ∈ paths n) (hw : ∀ v, 0 ≤ w v) {d : ℝ} (hd : d < 1/2) :
    ∃ a : ℝ, (a = 1/2-d ∨ a = 1/2+d) ∧
      4*d*(score (rescale (1/2) w) p - score w p) ≤
        score (rescale a w) p - score (rescale (1/2) w) p := by
  obtain ⟨a,ha,hr⟩ := path_tilt_choice hp d
  refine ⟨a,ha,?_⟩
  simp only [score,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  unfold rescale
  rcases hr k with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [h₁,h₂];simp
  rw [h₁,h₂,le_sub_iff_add_le,le_div_iff₀ (by linarith : 0 < 1/2-d)]
  nlinarith [mul_nonneg (sq_nonneg d) (hw (p k))]

lemma shape_shift (v : Vertex n) {s : ℝ} (hs : |s| < 1/2) :
    shape (1/2+s) v - 2 * (level v : ℝ) =
      (8 * (level v : ℝ) * s^2 - 4*((v.1.val : ℝ)-v.2.val)*s)/(1-4*s^2) := by
  have h₁ : 0 < 1/2 + s := by linarith [(abs_lt.mp hs).1]
  have h₂ : 0 < 1-(1/2+s) := by linarith [(abs_lt.mp hs).2]
  have h₃ : 0 < 1-4*s^2 := by nlinarith [mul_pos h₁ h₂]
  unfold shape level
  push_cast
  rw [eq_div_iff h₃.ne',show 1-4*s^2 = 4*(1/2+s)*(1-(1/2+s)) by ring]
  generalize hx : 1/2+s = x
  rw [hx] at h₁ h₂
  field_simp
  rw [← hx]
  ring

def GoodTilt (a b : ℝ) (w : Vertex n → ℝ) :=
  ∀ v, |tiltedPassage a w v - w (0,0) - shape a v| ≤ b

lemma shape_corner {s : ℝ} (hs : |s| < 1/2) (n : ℕ) :
    shape (1/2+s) (Fin.last n,Fin.last n) =
      4*n + 16*n*s^2/(1-4*s^2) := by
  have he := shape_shift (Fin.last n,Fin.last n) hs
  simp only [level,Fin.val_last,Nat.cast_add] at he
  rw [sub_eq_iff_eq_add.mp he]
  ring

lemma shape_half (v : Vertex n) : shape (1/2) v = 2*(level v : ℝ) := by
  unfold shape level
  push_cast
  ring

lemma score_le_tilted (hp : p ∈ paths n) (a : ℝ) (w : Vertex n → ℝ) :
    score (rescale a w) p ≤ tiltedPassage a w (Fin.last n,Fin.last n) := by
  rw [tiltedPassage,passage_last]
  exact (winner_wins _).2 p hp

lemma winning_lower (hw : ∀ v, 0 ≤ w v) {d b : ℝ} (hd : 0 < d) (hd' : d < 1/2)
    (hg : GoodTilt (1/2) b w) (hm : GoodTilt (1/2-d) b w) (hp : GoodTilt (1/2+d) b w) :
    4*(n:ℝ) - b - (16*n*d^2/(1-4*d^2) + 2*b)/(4*d) ≤ score w (winner w) := by
  let c := (Fin.last n, Fin.last n)
  let q := winner (rescale (1/2) w)
  have hq := winner_mem (rescale (1/2) w)
  have he : tiltedPassage (1/2) w c = score (rescale (1/2) w) q := passage_last _
  have hl := (abs_le.mp (hg c)).1
  rw [he,shape_half] at hl
  simp only [c,level,Fin.val_last,Nat.cast_add] at hl
  obtain ⟨a,ha,hs⟩ := tilt_gain hq hw hd'
  have hu : tiltedPassage a w c - w (0,0) -
      (4*n + 16*n*d^2/(1-4*d^2)) ≤ b := by
    rcases ha with rfl|rfl
    · have h := (abs_le.mp (hm c)).2
      rw [sub_eq_add_neg (1/2:ℝ) d,shape_corner (by rwa [abs_neg,abs_of_pos hd]),neg_sq] at h
      exact h
    · have h := (abs_le.mp (hp c)).2
      rw [shape_corner (by rwa [abs_of_pos hd])] at h
      exact h
  have hlim : score (rescale (1/2) w) q - score w q ≤
      (16*n*d^2/(1-4*d^2) + 2*b)/(4*d) := by
    rw [le_div_iff₀' (by positivity)]
    exact hs.trans (by linarith [score_le_tilted hq a w])
  apply le_trans _ ((winner_wins w).2 q hq)
  linarith [hw (0,0)]

lemma rescale_dominate (hw : ∀ v, 0 ≤ w v) {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (v : Vertex n) : w v ≤ rescale a w v := by
  have hr : 0 < rate a v ∧ rate a v ≤ 1 := by unfold rate; split_ifs <;> constructor <;> linarith
  rw [rescale,le_div_iff₀ hr.1]
  exact mul_le_of_le_one_right (hw v) hr.2

lemma prefix_passage_upper (hp : p ∈ paths n) (k : Fin (2*n+1))
    (hw : ∀ v, 0 ≤ w v) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    sideScore w (Finset.Iic k) p ≤ tiltedPassage a w (p k) := by
  exact (Finset.sum_le_sum (fun i _ => rescale_dominate hw ha ha' (p i))).trans
    (side_le_recursion (passage_recursion _) hp k)

lemma score_through_le (hp : p ∈ paths n) (k : Fin (2*n+1))
    (hw : ∀ v, 0 ≤ w v) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    score w p ≤ tiltedPassage a w (p k) +
      tiltedPassage (1/2) (w ∘ mirror) (mirror (p k)) := by
  have h : score w p = sideScore w (Finset.Iic k) p + sideScore w (Finset.Ioi k) p := by
    have he : Finset.univ = Finset.Iic k ∪ Finset.Ioi k := by ext r; simp [le_or_gt]
    unfold sideScore score
    rw [he,Finset.sum_union (Finset.disjoint_left.mpr fun _ hl hr =>
      (not_lt_of_ge (Finset.mem_Iic.mp hl)) (Finset.mem_Ioi.mp hr))]
  rw [h]
  apply add_le_add (prefix_passage_upper hp k hw ha ha')
  have hs : sideScore w (Finset.Ioi k) p =
      sideScore (w ∘ mirror) (Finset.Iio k.rev) (backwards p) := by
    refine Finset.sum_bij' (fun i _ => i.rev) (fun i _ => i.rev) ?_ ?_ ?_ ?_ ?_
    · simp [Fin.rev_lt_rev]
    · intro i hi
      have ht := Fin.rev_lt_rev.mpr (Finset.mem_Iio.mp hi)
      rw [Fin.rev_rev] at ht
      exact Finset.mem_Ioi.mpr ht
    · intros; exact Fin.rev_rev _
    · intros; exact Fin.rev_rev _
    · intro i _
      simp [backwards,mirror_involutive]
  have hr := prefix_passage_upper (backwards_mem hp) k.rev
    (w := w ∘ mirror) (fun v => hw (mirror v)) (a := 1/2) (by norm_num) (by norm_num)
  simp only [backwards,Fin.rev_rev] at hr
  rw [hs]
  exact (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Iio_subset_Iic_self) (fun i _ _ => hw _)).trans hr

lemma level_mirror (v : Vertex n) : level v + level (mirror v) = 2*n := by
  simp only [level,mirror,Fin.val_rev]
  omega

lemma strip_bound (hw : ∀ v, 0 ≤ w v) {b e s : ℝ} (hs : 0 < s) (hs' : s < 1/2)
    (hg : GoodTilt (1/2) b (w ∘ mirror)) (hm : GoodTilt (1/2-s) b w)
    (hp : GoodTilt (1/2+s) b w) (hl : 4*n-e ≤ score w (winner w))
    (he : 0 ≤ e) (k : Fin (2*n+1)) :
    let v := winner w k
    4 * |(v.1.val : ℝ) - v.2.val| * s ≤
      16*n*s^2 + e + 2*b + w (0,0) + w (Fin.last n,Fin.last n) := by
  let v := winner w k
  let d := (v.1.val : ℝ) - v.2.val
  have hb : 0 ≤ b := le_trans (abs_nonneg _) (hp v)
  have hr := (abs_le.mp (hg (mirror v))).2
  have h0 : mirror (0,0) = ((Fin.last n,Fin.last n) : Vertex n) := by simp [mirror]
  rw [Function.comp_apply,h0,shape_half] at hr
  have hn : (level v : ℝ) + level (mirror v) = 2*n := by exact_mod_cast level_mirror v
  have hle : (level v : ℝ) ≤ 2*n := by linarith [Nat.cast_nonneg (α := ℝ) (level (mirror v))]
  obtain ⟨z,hz,hz',hz'',hzG⟩ : ∃ z : ℝ, |z| < 1/2 ∧ d*z = |d| * s ∧ z^2 = s^2 ∧
      GoodTilt (1/2+z) b w := by
    rcases le_total 0 d with h|h
    · exact ⟨s,by rwa [abs_of_pos hs],by rw [abs_of_nonneg h],rfl,hp⟩
    · exact ⟨-s,by rwa [abs_neg,abs_of_pos hs],by rw [abs_of_nonpos h];ring,neg_sq _,
        by rwa [← sub_eq_add_neg]⟩
  have ht := score_through_le (winner_mem w) k hw (a := 1/2+z)
    (by linarith [(abs_lt.mp hz).1]) (by linarith [(abs_lt.mp hz).2])
  have hden : 0 < 1-4*s^2 := by nlinarith
  have hshift : (8 * (level v : ℝ) * s^2 - 4*d*z)/(1-4*s^2) ≥
      -(e + 2*b + w (0,0) + w (Fin.last n,Fin.last n)) := by
    have hsh := shape_shift v hz
    rw [hz''] at hsh
    change score w (winner w) ≤ tiltedPassage _ w v + tiltedPassage _ _ (mirror v) at ht
    unfold d
    linarith [(abs_le.mp (hzG v)).2]
  have hu := (le_div_iff₀ hden).mp hshift
  have hnneg : 0 ≤ e + 2*b + w (0,0) + w (Fin.last n,Fin.last n) :=
    by linarith [hw (0,0),hw (Fin.last n,Fin.last n)]
  change 4 * |d| * s ≤ _
  linarith [mul_le_mul_of_nonneg_right hle (sq_nonneg s),mul_nonneg hnneg (sq_nonneg s),hz']
open MeasureTheory ProbabilityTheory Set
open scoped Classical
variable {n : ℕ} {w u v : Vertex n → ℝ}

lemma passage_mono (h : u ≤ v) : passage u ≤ passage v := by
  have hu := passage_recursion u
  have hv := passage_recursion v
  rintro ⟨x,y⟩
  induction x using Fin.induction generalizing y with
  | zero =>
    induction y using Fin.induction with
    | zero => rw [hu.base,hv.base]; exact h _
    | succ j ih =>
      have h₁ := hu.left j
      have h₂ := hv.left j
      unfold vertical at h₁ h₂
      linarith [h (0,j.succ)]
  | succ i hi =>
    induction y using Fin.induction with
    | zero =>
      have h₁ := hu.bottom i
      have h₂ := hv.bottom i
      unfold horizontal at h₁ h₂
      linarith [h (i.succ,0),hi 0]
    | succ j hj =>
      rw [hu.step,hv.step]
      exact add_le_add (h _) (max_le_max hj (hi j.succ))

lemma passage_dominates (h₀ : w (0,0) ≤ u (0,0)) (h₀' : w (0,0) ≤ v (0,0))
    (h₁ : (∀ i : Fin n, w (i.succ,0) ≤ u (i.succ,0)) ∨
      (∀ i : Fin n, w (i.succ,0) ≤ v (i.succ,0)))
    (h₂ : (∀ j : Fin n, w (0,j.succ) ≤ u (0,j.succ)) ∨
      (∀ j : Fin n, w (0,j.succ) ≤ v (0,j.succ)))
    (h₃ : ∀ i j : Fin n, w (i.succ,j.succ) ≤ u (i.succ,j.succ) ∧
      w (i.succ,j.succ) ≤ v (i.succ,j.succ)) (z : Vertex n) :
    passage w z ≤ max (passage u z) (passage v z) := by
  have hw := passage_recursion w
  have hu := passage_recursion u
  have hv := passage_recursion v
  have bottom (f : Vertex n → ℝ) (h : w (0,0) ≤ f (0,0))
      (hb : ∀ i : Fin n, w (i.succ,0) ≤ f (i.succ,0)) (x : Fin (n+1)) :
      passage w (x,0) ≤ passage f (x,0) := by
    induction x using Fin.induction with
    | zero => rwa [hw.base,(passage_recursion f).base]
    | succ i ih =>
      have ha := hw.bottom i
      have hc := (passage_recursion f).bottom i
      unfold horizontal at ha hc
      linarith [hb i]
  have left (f : Vertex n → ℝ) (h : w (0,0) ≤ f (0,0))
      (hl : ∀ j : Fin n, w (0,j.succ) ≤ f (0,j.succ)) (y : Fin (n+1)) :
      passage w (0,y) ≤ passage f (0,y) := by
    induction y using Fin.induction with
    | zero => rwa [hw.base,(passage_recursion f).base]
    | succ j ih =>
      have ha := hw.left j
      have hc := (passage_recursion f).left j
      unfold vertical at ha hc
      linarith [hl j]
  obtain ⟨x,y⟩ := z
  induction x using Fin.induction generalizing y with
  | zero =>
    rcases h₂ with h|h
    · exact le_max_of_le_left (left u h₀ h y)
    · exact le_max_of_le_right (left v h₀' h y)
  | succ i hi =>
    induction y using Fin.induction with
    | zero =>
      rcases h₁ with h|h
      · exact le_max_of_le_left (bottom u h₀ h i.succ)
      · exact le_max_of_le_right (bottom v h₀' h i.succ)
    | succ j hj =>
      rw [hw.step,hu.step,hv.step,add_max]
      apply max_le
      · rcases le_max_iff.mp hj with h|h
        · exact le_max_of_le_left (add_le_add (h₃ i j).1 (le_max_of_le_left h))
        · exact le_max_of_le_right (add_le_add (h₃ i j).2 (le_max_of_le_left h))
      · rcases le_max_iff.mp (hi j.succ) with h|h
        · exact le_max_of_le_left (add_le_add (h₃ i j).1 (le_max_of_le_right h))
        · exact le_max_of_le_right (add_le_add (h₃ i j).2 (le_max_of_le_right h))

lemma gradient_order (h₁ : ∀ i : Fin n, u (i.succ,0) ≤ v (i.succ,0))
    (h₂ : ∀ j : Fin n, v (0,j.succ) ≤ u (0,j.succ))
    (h₃ : ∀ i j : Fin n, u (i.succ,j.succ) = v (i.succ,j.succ))
    (x y : Fin (n+1)) :
    (∀ i : Fin n, i.succ = x → horizontal (passage u) i y ≤ horizontal (passage v) i y) ∧
    (∀ j : Fin n, j.succ = y → vertical (passage v) x j ≤ vertical (passage u) x j) := by
  have hu := passage_recursion u
  have hv := passage_recursion v
  induction x using Fin.induction generalizing y with
  | zero =>
    constructor
    · simp
    · rintro j rfl; rw [hu.left,hv.left]; exact h₂ j
  | succ i hi =>
    induction y using Fin.induction with
    | zero =>
      constructor
      · intro r _
        rw [hu.bottom,hv.bottom]
        exact h₁ r
      · simp
    | succ j hj =>
      have ha := hj.1 i rfl
      have hb := (hi j.succ).2 j rfl
      have he := flip_out hu i j
      have he' := flip_out hv i j
      simp only [cellFlip,Prod.mk.injEq] at he he'
      constructor
      · intro r hr
        obtain rfl := Fin.succ_injective _ hr
        rw [← he.1,← he'.1,h₃]
        exact add_le_add_right (max_le_max (sub_le_sub ha hb) le_rfl) _
      · intro r hr
        obtain rfl := Fin.succ_injective _ hr
        rw [← he.2,← he'.2,h₃]
        exact add_le_add_right (max_le_max (sub_le_sub hb ha) le_rfl) _

def horizontalTilt (a : ℝ) (w : Vertex n → ℝ) (z : Vertex n) :=
  if z.1 = 0 then w z else rescale a w z

def verticalTilt (a : ℝ) (w : Vertex n → ℝ) (z : Vertex n) :=
  if z.2 = 0 then w z else rescale a w z

lemma horizontal_eq {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2) (hw : ∀ z, 0 ≤ w z)
    {z : Vertex n} (h : tiltedPassage (1/2) w z < tiltedPassage a w z) :
    tiltedPassage a w z = passage (horizontalTilt a w) z := by
  have hdom : passage (rescale a w) z ≤
      max (passage (horizontalTilt a w) z) (passage (rescale (1/2) w) z) := by
    apply passage_dominates
    · simp [rescale,rate,horizontalTilt]
    · simp [rescale,rate]
    · exact Or.inl (by intro i; simp [horizontalTilt])
    · right
      intro j
      simp only [rescale,rate,Fin.succ_ne_zero,ite_true,ite_false]
      exact div_le_div_of_nonneg_left (hw _) (by norm_num) (by linarith)
    · intro i j
      simp [rescale,rate,horizontalTilt]
  refine le_antisymm ((le_max_iff.mp hdom).resolve_right (not_le.mpr h)) (passage_mono ?_ z)
  intro v
  unfold horizontalTilt
  split
  · exact rescale_dominate hw ha (by linarith) v
  · exact le_rfl

lemma vertical_eq {a : ℝ} (ha : 1/2 ≤ a) (ha' : a < 1) (hw : ∀ z, 0 ≤ w z)
    {z : Vertex n} (h : tiltedPassage (1/2) w z < tiltedPassage a w z) :
    tiltedPassage a w z = passage (verticalTilt a w) z := by
  have hdom : passage (rescale a w) z ≤
      max (passage (verticalTilt a w) z) (passage (rescale (1/2) w) z) := by
    apply passage_dominates
    · simp [rescale,rate,verticalTilt]
    · simp [rescale,rate]
    · right
      intro i
      simp only [rescale,rate,Fin.succ_ne_zero,ite_true,ite_false]
      exact div_le_div_of_nonneg_left (hw _) (by norm_num) ha
    · exact Or.inl (by intro j; simp [verticalTilt])
    · intro i j
      simp [rescale,rate,verticalTilt]
  refine le_antisymm ((le_max_iff.mp hdom).resolve_right (not_le.mpr h)) (passage_mono ?_ z)
  intro v
  unfold verticalTilt
  split
  · exact rescale_dominate hw (by linarith) ha' v
  · exact le_rfl

lemma tilted_wins {s b : ℝ} (hs : |s| < 1/2) (hg : GoodTilt (1/2+s) b w)
    (hg' : GoodTilt (1/2) b w) (z : Vertex n)
    (h : 2*b < 8*(level z : ℝ)*s^2 - 4*|(z.1.val : ℝ)-z.2.val| * |s|) :
    tiltedPassage (1/2) w z < tiltedPassage (1/2+s) w z := by
  have hb := (abs_nonneg _).trans (hg z)
  have hd : 0 < 1-4*s^2 := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hs
    nlinarith
  have hv : 2*b < shape (1/2+s) z - shape (1/2) z := by
    rw [shape_half,shape_shift _ hs,lt_div_iff₀ hd]
    have hu := le_abs_self (((z.1.val : ℝ)-z.2.val)*s)
    rw [abs_mul] at hu
    linarith [mul_nonneg hb (sq_nonneg s)]
  linarith [(abs_le.mp (hg z)).1,(abs_le.mp (hg' z)).2]

def Beats (a c : ℝ) (w : Vertex n → ℝ) (z : Vertex n) :=
  tiltedPassage (1/2) w z < tiltedPassage a w z ∧
  tiltedPassage (1/2) w z < tiltedPassage c w z

lemma gradient_bounds {a c : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2) (hc : 1/2 ≤ c) (hc' : c < 1)
    (hw : ∀ z, 0 ≤ w z) (x y : Fin (n+1)) (h : Beats a c w (x,y)) :
    (∀ i : Fin n, i.succ = x → Beats a c w (i.castSucc,y) →
      horizontal (tiltedPassage c w) i y ≤ horizontal (passage w) i y ∧
      horizontal (passage w) i y ≤ horizontal (tiltedPassage a w) i y) ∧
    (∀ j : Fin n, j.succ = y → Beats a c w (x,j.castSucc) →
      vertical (tiltedPassage a w) x j ≤ vertical (passage w) x j ∧
      vertical (passage w) x j ≤ vertical (tiltedPassage c w) x j) := by
  have hh := gradient_order (u := w) (v := horizontalTilt a w)
    (fun i => by simpa only [horizontalTilt,ite_eq_right (Fin.succ_ne_zero i)] using
      rescale_dominate hw ha (by linarith) (i.succ,0))
    (fun j => by simp [horizontalTilt])
    (fun i j => by simp [horizontalTilt,rescale,rate]) x y
  have hv := gradient_order (u := verticalTilt c w) (v := w)
    (fun i => by simp [verticalTilt])
    (fun j => by simpa only [verticalTilt,ite_eq_right (Fin.succ_ne_zero j)] using
      rescale_dominate hw (by linarith) hc' (0,j.succ))
    (fun i j => by simp [verticalTilt,rescale,rate]) x y
  constructor
  · rintro i rfl hi
    unfold horizontal
    rw [horizontal_eq ha ha' hw h.1,horizontal_eq ha ha' hw hi.1,
      vertical_eq hc hc' hw h.2,vertical_eq hc hc' hw hi.2]
    exact ⟨hv.1 i rfl,hh.1 i rfl⟩
  · rintro j rfl hj
    unfold vertical
    rw [horizontal_eq ha ha' hw h.1,horizontal_eq ha ha' hw hj.1,
      vertical_eq hc hc' hw h.2,vertical_eq hc hc' hw hj.2]
    exact ⟨hh.2 j rfl,hv.2 j rfl⟩

lemma slope_comparison {s b : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/4)
    (A : Finset (Fin n)) (f g h : Fin n → ℝ) (hfg : ∀ i ∈ A, f i ≤ g i)
    (hgh : ∀ i ∈ A, g i ≤ h i)
    (hf : |(∑ i ∈ A, f i) - A.card/(1/2+s)| ≤ b)
    (hh : |(∑ i ∈ A, h i) - A.card/(1/2-s)| ≤ b) :
    |(∑ i ∈ A, g i) - 2*A.card| ≤ 8*A.card*s + b := by
  have hp : 0 < 1/2 + s := by linarith
  have hm : 0 < 1/2 - s := by linarith
  have hc := Nat.cast_nonneg (α := ℝ) A.card
  have h₁ : 2*(A.card:ℝ) - 8*A.card*s ≤ A.card/(1/2+s) := by
    rw [le_div_iff₀ hp]
    linarith [mul_nonneg hc (sq_nonneg s),mul_nonneg hc hs]
  have h₂ : A.card/(1/2-s) ≤ 2*(A.card:ℝ) + 8*A.card*s := by
    rw [div_le_iff₀ hm]
    linarith [mul_nonneg (mul_nonneg hc hs) (sub_nonneg.mpr hs')]
  apply abs_le.mpr
  constructor
  · linarith [(abs_le.mp hf).1,Finset.sum_le_sum hfg]
  · linarith [(abs_le.mp hh).2,Finset.sum_le_sum hgh]

def StairGood (a b : ℝ) (A : Finset (Fin n)) (w : Vertex n → ℝ) :=
  |(∑ i ∈ A, horizontal (tiltedPassage a w) i i.rev.castSucc) - A.card/a| ≤ b ∧
  |(∑ i ∈ A, vertical (tiltedPassage a w) i.rev.castSucc i) - A.card/(1-a)| ≤ b

lemma staircase_slopes {s b : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/4) (hw : ∀ z, 0 ≤ w z)
    (A : Finset (Fin n)) (hm : StairGood (1/2-s) b A w) (hp : StairGood (1/2+s) b A w)
    (h : ∀ i ∈ A, Beats (1/2-s) (1/2+s) w (i.succ,i.rev.castSucc) ∧
      Beats (1/2-s) (1/2+s) w (i.castSucc,i.rev.castSucc) ∧
      Beats (1/2-s) (1/2+s) w (i.rev.castSucc,i.succ) ∧
      Beats (1/2-s) (1/2+s) w (i.rev.castSucc,i.castSucc)) :
    |(∑ i ∈ A, horizontal (passage w) i i.rev.castSucc) - 2*A.card| ≤ 8*A.card*s + b ∧
    |(∑ i ∈ A, vertical (passage w) i.rev.castSucc i) - 2*A.card| ≤ 8*A.card*s + b := by
  have bounds := gradient_bounds (a := 1/2-s) (c := 1/2+s) (by linarith) (by linarith)
    (by linarith) (by linarith) hw
  have hh (i) (hi : i ∈ A) := (bounds _ _ (h i hi).1).1 i rfl (h i hi).2.1
  have hv (i) (hi : i ∈ A) := (bounds _ _ (h i hi).2.2.1).2 i rfl (h i hi).2.2.2
  have hm' := hm.2
  have hp' := hp.2
  rw [show 1-(1/2-s) = 1/2+s by ring] at hm'
  rw [show 1-(1/2+s) = 1/2-s by ring] at hp'
  exact ⟨slope_comparison hs hs' A _ _ _ (fun i hi => (hh i hi).1)
    (fun i hi => (hh i hi).2) hp.1 hm.1,
    slope_comparison hs hs' A _ _ _ (fun i hi => (hv i hi).1)
      (fun i hi => (hv i hi).2) hm' hp'⟩
open MeasureTheory
open scoped Classical ENNReal

section
variable {ι : Type} [Fintype ι]

/-- Change one coordinate, with the other coordinates treated as parameters. -/
lemma fiber_volume (i : ι) (g : (ι → ℝ) → ℝ → ℝ)
    (hm : Measurable fun w => g w (w i))
    (hp : ∀ w, MeasurePreserving (g w) volume volume)
    (he : ∀ w x, g (Function.update w i x) = g w) :
    MeasurePreserving (fun w => Function.update w i (g w (w i))) volume volume := by
  let T := fun w => Function.update w i (g w (w i))
  have hT : Measurable T := by
    apply Measurable.of_eval
    intro j
    by_cases h : j = i
    · subst j; simpa only [T,Function.update_self] using hm
    · simpa only [T,Function.update_of_ne h] using (measurable_pi_apply (X := fun _ : ι => ℝ) j)
  refine ⟨hT,?_⟩
  ext s hs
  rw [Measure.map_apply hT hs,← lintegral_indicator_one (hT hs),← lintegral_indicator_one hs]
  rw [volume_pi]
  apply lintegral_eq_of_lmarginal_eq {i} (measurable_one.indicator (hT hs))
    (measurable_one.indicator hs)
  rw [lmarginal_singleton,lmarginal_singleton]
  funext w
  have hf : Measurable (fun x => s.indicator (1 : (ι → ℝ) → ℝ≥0∞) (Function.update w i x)) :=
    (measurable_one.indicator hs).comp (measurable_update w)
  erw [← (hp w).lintegral_comp hf]
  simp only [Set.indicator,Set.mem_preimage,T,he,Function.update_self,Function.update_idem,
    Pi.one_apply]

omit [Fintype ι] in
lemma fiber_bijective (i : ι) (g : (ι → ℝ) → ℝ → ℝ)
    (hb : ∀ w, Function.Bijective (g w))
    (he : ∀ w x, g (Function.update w i x) = g w) :
    Function.Bijective (fun w => Function.update w i (g w (w i))) := by
  constructor
  · intro x y h
    dsimp only at h
    have hg : g x = g y := by
      rw [← he x (g x (x i)),h,he]
    funext j
    have hj := congrFun h j
    by_cases e : j = i
    · subst j
      simp only [Function.update_self,hg] at hj
      exact (hb _).1 hj
    · simpa only [Function.update_of_ne e] using hj
  · intro w
    obtain ⟨x,hx⟩ := (hb w).2 (w i)
    exact ⟨Function.update w i x,by simp only [he,Function.update_self,hx,Function.update_idem,
      Function.update_eq_self]⟩

/-- Apply a triangular array of fiber substitutions on any finite index type.
Ties in the rank function are allowed. -/
lemma triangular_volume (rank : ι → ℕ) (g : ι → (ι → ℝ) → ℝ → ℝ)
    (hm : ∀ i, Measurable fun w => g i w (w i))
    (hp : ∀ i w, MeasurePreserving (g i w) volume volume)
    (hb : ∀ i w, Function.Bijective (g i w))
    (he : ∀ i w v, (∀ j, rank j < rank i → w j = v j) → g i w = g i v) :
    MeasurePreserving (fun w i => g i w (w i)) volume volume ∧
      Function.Bijective (fun w i => g i w (w i)) := by
  let T := fun (s : Finset ι) (w : ι → ℝ) (i : ι) => if i ∈ s then g i w (w i) else w i
  have h (s : Finset ι) : MeasurePreserving (T s) volume volume ∧ Function.Bijective (T s) := by
    induction s using Finset.induction_on_min_value rank with
    | empty =>
      have hT : T ∅ = id := by funext w j; simp [T]
      rw [hT]
      exact ⟨MeasurePreserving.id _,Function.bijective_id⟩
    | insert i s hi hmin ih =>
      have hfix : ∀ w x, g i (Function.update w i x) = g i w := by
        intro w x
        apply he
        intro j hj
        exact Function.update_of_ne (fun e => by subst j; exact lt_irrefl _ hj) _ _
      have hT : T (insert i s) = (fun w => Function.update w i (g i w (w i))) ∘ T s := by
        funext w j
        by_cases hj : j = i
        · subst j
          have hfix : g i (T s w) = g i w := by
            apply he
            intro k hk
            exact ite_eq_right fun h => not_lt_of_ge (hmin _ h) hk
          simp only [Function.comp_apply,Function.update_self,hfix]
          simp [T,hi]
        · simp [T,hj]
      rw [hT]
      exact ⟨(fiber_volume i (g i) (hm i) (hp i) hfix).comp ih.1,
        (fiber_bijective i (g i) (hb i) hfix).comp ih.2⟩
  simpa only [T,Finset.mem_univ,ite_true] using h Finset.univ
end

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

section
variable {ι : Type}

lemma marginal_prod (f : ι → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    (A : Finset ι) (c : ℝ≥0∞) (w : ι → ℝ) :
    lmarginal (fun _ => volume) A (fun v => c * ∏ i ∈ A, f i (v i)) w =
      c * ∏ i ∈ A, ∫⁻ x, f i x ∂volume := by
  induction A using Finset.induction_on generalizing c with
  | empty => simp
  | @insert i A hi ih =>
    have hm : Measurable fun v : ι → ℝ => c * ∏ j ∈ insert i A, f j (v j) :=
      measurable_const.mul (Finset.measurable_fun_prod _ fun j _ =>
        (hf j).comp (measurable_pi_apply j))
    rw [lmarginal_insert' _ hm hi]
    have he (v : ι → ℝ) :
        (∫⁻ x, c * ∏ j ∈ insert i A, f j (Function.update v i x j) ∂volume) =
          (c * ∫⁻ x, f i x ∂volume) * ∏ j ∈ A, f j (v j) := by
      have hfix (x : ℝ) : (∏ j ∈ A, f j (Function.update v i x j)) = ∏ j ∈ A, f j (v j) := by
        exact Finset.prod_congr rfl fun j hj => by
          rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
      simp only [Finset.prod_insert hi,Function.update_self,hfix,mul_assoc]
      rw [lintegral_const_mul c (f := fun x => f i x * ∏ j ∈ A, f j (v j))
        ((hf i).mul measurable_const),lintegral_mul_const _ (hf i)]
    simp_rw [he]
    rw [ih,Finset.prod_insert hi,mul_assoc]

lemma volume_prod_integral [Fintype ι] (f : ι → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ v : ι → ℝ, ∏ i, f i (v i) ∂volume) = ∏ i, ∫⁻ x, f i x ∂volume := by
  simpa [lmarginal_univ,volume_pi] using marginal_prod f hf Finset.univ 1 (fun _ => 0)

def productDensity [Fintype ι] (w : ι → ℝ) := ∏ i, exponentialPDF 1 (w i)

lemma measurable_productDensity [Fintype ι] : Measurable (productDensity (ι := ι)) :=
  Finset.measurable_fun_prod _ fun i _ =>
    ((measurable_exponentialPDFReal _).ennreal_ofReal.comp (measurable_pi_apply i))

lemma exponential_product [Fintype ι] :
    Measure.pi (fun _ : ι => expMeasure 1) =
      volume.withDensity (productDensity (ι := ι)) := by
  have h₁ := isProbabilityMeasure_expMeasure (show (0:ℝ) < 1 by norm_num)
  apply Measure.pi_eq
  intro s hs
  have hm : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal _).ennreal_ofReal
  have he : (univ.pi s).indicator productDensity =
      fun w : ι → ℝ => ∏ i, (s i).indicator (exponentialPDF 1) (w i) := by
    funext w
    by_cases h : w ∈ univ.pi s
    · rw [indicator_of_mem h]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (h i (mem_univ i)) _).symm
    · rw [indicator_of_notMem h]
      simp only [Set.mem_pi,mem_univ,forall_true_left,not_forall] at h
      obtain ⟨i,hi⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),← lintegral_indicator (MeasurableSet.univ_pi hs),
    he,volume_prod_integral _ (fun i => hm.indicator (hs i))]
  exact Finset.prod_congr rfl fun i _ => by
    change _ = volume.withDensity (exponentialPDF 1) (s i)
    rw [lintegral_indicator (hs i),withDensity_apply _ (hs i)]

lemma productDensity_eq [Fintype ι] (w : ι → ℝ) :
    productDensity w =
      if ∀ i, 0 ≤ w i then ENNReal.ofReal (Real.exp (-(∑ i, w i))) else 0 := by
  split
  next h =>
    simp only [productDensity,exponentialPDF_of_nonneg (h _),one_mul,
      ← Finset.sum_neg_distrib,Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  next h =>
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (exponentialPDF_of_neg hi)
end
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
variable {n : ℕ}

/-- Input from predecessor sites, with zero at the origin. -/
def incoming (G : Vertex n → ℝ) (z : Vertex n) : ℝ :=
  Fin.cases (motive := fun _ => ℝ)
    (Fin.cases 0 (fun j => G (0,j.castSucc)) z.2)
    (fun i => Fin.cases (G (i.castSucc,0))
      (fun j => max (G (i.succ,j.castSucc)) (G (i.castSucc,j.succ))) z.2) z.1

lemma incoming_measurable (z : Vertex n) : Measurable fun G => incoming G z := by
  obtain ⟨x,y⟩ := z
  cases x using Fin.cases <;> cases y using Fin.cases <;>
    simp [incoming] <;> fun_prop

lemma incoming_local (z : Vertex n) (G H : Vertex n → ℝ)
    (h : ∀ u, level u < level z → G u = H u) : incoming G z = incoming H z := by
  obtain ⟨x,y⟩ := z
  cases x using Fin.cases <;> cases y using Fin.cases <;>
    simp [incoming] <;> first
      | apply h; simp [level]
      | congr 1 <;> apply h <;> simp [level]

def recover (G : Vertex n → ℝ) (z : Vertex n) :=
  (if level z ≤ n then -incoming G z else 0) + G z

lemma recover_volume (n : ℕ) :
    MeasurePreserving (recover (n := n)) volume volume ∧ Function.Bijective (recover (n := n)) := by
  apply triangular_volume level
    (fun (z : Vertex n) G x => (if level z ≤ n then -incoming G z else 0) + x)
  · intro i
    by_cases h : level i ≤ n
    · simp only [ite_eq_left h]
      exact (incoming_measurable i).neg.add (measurable_pi_apply i)
    · simp only [ite_eq_right h,zero_add]
      exact measurable_pi_apply i
  · exact fun _ _ => measurePreserving_add_left _ _
  · exact fun _ _ => (Equiv.addLeft _).bijective
  · intro i w v h; rw [incoming_local i w v h]

def nextX (z : Vertex n) (h : level z + 2 ≤ n) : Vertex n :=
  (⟨z.1.val+1,by unfold level at h; omega⟩,z.2)

def nextY (z : Vertex n) (h : level z + 2 ≤ n) : Vertex n :=
  (z.1,⟨z.2.val+1,by unfold level at h; omega⟩)

def dualFiber (z : Vertex n) (G : Vertex n → ℝ) (x : ℝ) :=
  if h : level z + 2 ≤ n then min (G (nextX z h)) (G (nextY z h)) - x else x

def dual (G : Vertex n → ℝ) (z : Vertex n) := dualFiber z G (G z)

lemma dual_volume (n : ℕ) :
    MeasurePreserving (dual (n := n)) volume volume ∧ Function.Bijective (dual (n := n)) := by
  apply triangular_volume (fun z : Vertex n => 2*n-level z) dualFiber
  · intro z
    unfold dualFiber
    by_cases h : level z + 2 ≤ n <;> simp [h] <;> fun_prop
  · intro z G
    unfold dualFiber
    by_cases h : level z + 2 ≤ n
    · simp only [dite_eq_left h]
      exact Measure.measurePreserving_sub_left volume _
    · simp only [dite_eq_right h]
      exact MeasurePreserving.id _
  · intro z G
    have hi : Function.Involutive (dualFiber z G) := by
      intro x
      unfold dualFiber
      split <;> simp
    exact hi.bijective
  · intro z G H he
    funext x
    unfold dualFiber
    split
    next h =>
      rw [he (nextX z h) (by unfold level at *; simp only [nextX]; omega),
        he (nextY z h) (by unfold level at *; simp only [nextY]; omega)]
    · rfl

def coordinateEquiv {ι : Type} [Fintype ι] (f : (ι → ℝ) → (ι → ℝ))
    (h : MeasurePreserving f volume volume ∧ Function.Bijective f) :
    (ι → ℝ) ≃ᵐ (ι → ℝ) := by
  let e := Equiv.ofBijective f h.2
  refine ⟨e,h.1.measurable,?_⟩
  apply (h.1.measurable.measurableEmbedding h.2.1).measurable_comp_iff.mp
  have he : f ∘ e.symm = id := funext (fun x => e.apply_symm_apply x)
  rw [he]
  exact measurable_id

def dualEquiv (n : ℕ) := coordinateEquiv dual (dual_volume n)
def inputEquiv (n : ℕ) := coordinateEquiv recover (recover_volume n)

lemma undual_dual (G : Vertex n → ℝ) : (dualEquiv n).symm (dual G) = G :=
  (dualEquiv n).symm_apply_apply _

lemma dual_undual (d : Vertex n → ℝ) : dual ((dualEquiv n).symm d) = d :=
  (dualEquiv n).apply_symm_apply _

def truncated (w : Vertex n → ℝ) (z : Vertex n) :=
  if level z ≤ n then passage w z else w z

lemma recover_truncated (w : Vertex n → ℝ) : recover (truncated w) = w := by
  have hg := passage_recursion w
  funext z
  unfold recover
  by_cases h : level z ≤ n
  · have he : incoming (truncated w) z = incoming (passage w) z :=
      incoming_local _ _ _ fun x hx => ite_eq_left (hx.le.trans h)
    rw [ite_eq_left h,he,truncated,ite_eq_left h]
    obtain ⟨x,y⟩ := z
    cases x using Fin.cases with
    | zero =>
      cases y using Fin.cases with
      | zero => simp [incoming,hg.base]
      | succ j =>
        have hv := hg.left j
        unfold vertical at hv
        simp only [incoming,Fin.cases_zero,Fin.cases_succ]
        linarith
    | succ i =>
      cases y using Fin.cases with
      | zero =>
        have hh := hg.bottom i
        unfold horizontal at hh
        simp only [incoming,Fin.cases_zero,Fin.cases_succ]
        linarith
      | succ j => simp [incoming,hg.step]
  · simp [h,truncated]

lemma truncated_recover (G : Vertex n → ℝ) : truncated (recover G) = G :=
  (recover_volume n).2.1 (recover_truncated _)

lemma truncated_volume (n : ℕ) : MeasurePreserving (truncated (n := n)) volume volume := by
  have he : truncated = (inputEquiv n).symm := by
    funext w
    apply (inputEquiv n).injective
    rw [MeasurableEquiv.apply_symm_apply]
    exact recover_truncated _
  rw [he]
  exact (recover_volume n).1.symm (inputEquiv n)

def dualWeights (d : Vertex n → ℝ) := recover ((dualEquiv n).symm d)

lemma dualWeights_volume (n : ℕ) : MeasurePreserving (dualWeights (n := n)) volume volume :=
  (recover_volume n).1.comp ((dual_volume n).1.symm (dualEquiv n))

lemma dual_integral (f : (Vertex n → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ w, f w ∂grid n) = ∫⁻ d, productDensity (dualWeights d) * f (dualWeights d) ∂volume := by
  have he : grid n = volume.withDensity productDensity := exponential_product
  rw [he,lintegral_withDensity_eq_lintegral_mul _ measurable_productDensity hf]
  exact ((dualWeights_volume n).lintegral_comp (measurable_productDensity.mul hf)).symm

lemma dual_pushforward (f : (Vertex n → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ w, f (dual (truncated w)) ∂grid n) =
      ∫⁻ d, productDensity (dualWeights d) * f d ∂volume := by
  rw [dual_integral (fun w => f (dual (truncated w))) (hf.comp ((dual_volume n).1.measurable.comp (truncated_volume n).measurable))]
  simp only [dualWeights,truncated_recover,dual_undual]
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
variable {n : ℕ}

/-- Sum up to a fixed depth below the outermost level. -/
def inside (b : ℕ) (G : Vertex n → ℝ) :=
  ∑ z, if level z + b ≤ n then G z else 0

def prevX (G : Vertex n → ℝ) (z : Vertex n) :=
  Fin.cases (motive := fun _ => ℝ) 0 (fun i => G (i.castSucc,z.2)) z.1

def prevY (G : Vertex n → ℝ) (z : Vertex n) :=
  Fin.cases (motive := fun _ => ℝ) 0 (fun j => G (z.1,j.castSucc)) z.2

lemma inside_x (b : ℕ) (G : Vertex n → ℝ) :
    inside b (prevX G) = inside (b+1) G := by
  unfold inside
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fin.sum_univ_succ,
    Fin.sum_univ_castSucc (fun i => ∑ j : Fin (n+1),
      if level (i,j) + (b+1) ≤ n then G (i,j) else 0)]
  simp only [prevX,Fin.cases_zero,Fin.cases_succ,ite_self,Finset.sum_const_zero,zero_add]
  have he : (∑ j : Fin (n+1), if level (Fin.last n,j) + (b+1) ≤ n then
      G (Fin.last n,j) else 0) = 0 := by
    exact Finset.sum_eq_zero fun j _ => ite_eq_right (by simp only [level,Fin.val_last]; omega)
  rw [he,add_zero]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [level,Fin.val_castSucc,Fin.val_succ]
  simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

lemma inside_y (b : ℕ) (G : Vertex n → ℝ) :
    inside b (prevY G) = inside (b+1) G := by
  unfold inside
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc (fun j =>
    if level (i,j) + (b+1) ≤ n then G (i,j) else 0)]
  simp only [prevY,Fin.cases_zero,Fin.cases_succ,ite_self,zero_add]
  rw [ite_eq_right (show ¬level (i,Fin.last n) + (b+1) ≤ n by simp only [level,Fin.val_last]; omega),
    add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [level,Fin.val_castSucc,Fin.val_succ]
  simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

lemma incoming_identity (G : Vertex n → ℝ) (z : Vertex n) (hz : level z ≤ n) :
    incoming G z = prevX G z + prevY G z - prevX (prevY (fun v => dual G v + G v)) z := by
  obtain ⟨x,y⟩ := z
  cases x using Fin.cases with
  | zero =>
    cases y using Fin.cases <;> simp [incoming,prevX,prevY]
  | succ i =>
    cases y using Fin.cases with
    | zero => simp [incoming,prevX,prevY]
    | succ j =>
      have h : level (i.castSucc,j.castSucc) + 2 ≤ n := by
        simp only [level,Fin.val_castSucc,Fin.val_succ] at hz ⊢
        omega
      simp only [incoming,prevX,prevY,Fin.cases_succ,dual,dualFiber,dite_eq_left h,
        sub_add_cancel]
      change max (G (i.succ,j.castSucc)) (G (i.castSucc,j.succ)) =
        G (i.castSucc,j.succ) + G (i.succ,j.castSucc) -
          min (G (i.succ,j.castSucc)) (G (i.castSucc,j.succ))
      linarith [max_add_min (G (i.succ,j.castSucc)) (G (i.castSucc,j.succ))]

lemma total_recover (G : Vertex n → ℝ) :
    ∑ z, recover G z = (∑ z, G z) -
      (inside 1 G + inside 1 G - (inside 2 (dual G) + inside 2 G)) := by
  have h : (∑ z, recover G z) = (∑ z, G z) -
      (inside 0 (prevX G) + inside 0 (prevY G) -
        inside 0 (prevX (prevY (fun v => dual G v + G v)))) := by
    unfold inside
    rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [recover,Nat.add_zero]
    split
    next h => rw [incoming_identity _ _ h]; ring
    · ring
  rw [h,inside_x,inside_y,inside_x,inside_y]
  have he : inside (0+1+1) (fun v => dual G v + G v) = inside 2 (dual G) + inside 2 G := by
    unfold inside
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    norm_num
    split <;> simp
  rw [he]

def valleySum (d : Vertex n → ℝ) :=
  ∑ z, if level z + 1 = n then d z else 0

lemma total_dual (G : Vertex n → ℝ) :
    (∑ z, recover G z) = (∑ z, dual G z) - 2 * valleySum (dual G) := by
  rw [total_recover]
  unfold inside valleySum
  simp only [← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : level z + 2 ≤ n
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left (show level z + 1 ≤ n by omega),
      ite_eq_right (show level z + 1 ≠ n by omega)]
    ring
  have he : dual G z = G z := dite_eq_right h
  rw [he,ite_eq_right h]
  split_ifs <;> first | ring1 | omega

def dualEnergy (d : Vertex n → ℝ) := (∑ z, d z) - 2 * valleySum d

lemma dual_energy (d : Vertex n → ℝ) : (∑ z, dualWeights d z) = dualEnergy d := by
  unfold dualWeights dualEnergy
  rw [total_dual,dual_undual]
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
variable {n : ℕ} {G d : Vertex n → ℝ} {u v : Vertex n}

lemma incoming_eq (w : Vertex n → ℝ) (v : Vertex n) :
    passage w v = w v + incoming (passage w) v := by
  have hg := passage_recursion w
  obtain ⟨x,y⟩ := v
  cases x using Fin.cases with
  | zero =>
    cases y using Fin.cases with
    | zero => simp [incoming,hg.base]
    | succ j =>
      have h := hg.left j
      unfold vertical at h
      simp only [incoming,Fin.cases_zero,Fin.cases_succ]
      linarith
  | succ i =>
    cases y using Fin.cases with
    | zero =>
      have h := hg.bottom i
      unfold horizontal at h
      simp only [incoming,Fin.cases_zero,Fin.cases_succ]
      linarith
    | succ j => simp [incoming,hg.step]

lemma le_incoming (h : IsStep u v) : G u ≤ incoming G v := by
  have ht : level v ≤ 2*n := by unfold level; omega
  obtain ⟨x,y⟩ := u
  obtain ⟨x',y'⟩ := v
  rcases h with ⟨hx,hy⟩|⟨hx,hy⟩ <;> dsimp at hx hy
  · subst y'
    let i : Fin n := ⟨x.val,by omega⟩
    have he : x' = i.succ := Fin.ext hx
    rw [he]
    change G (i.castSucc,y) ≤ _
    cases y using Fin.cases <;> simp [incoming]
  · subst x'
    let j : Fin n := ⟨y.val,by omega⟩
    have he : y' = j.succ := Fin.ext hy
    rw [he]
    change G (x,j.castSucc) ≤ _
    cases x using Fin.cases <;> simp [incoming]

lemma incoming_le {b : ℝ} (hv : 0 < level v) (h : ∀ u, IsStep u v → G u ≤ b) :
    incoming G v ≤ b := by
  obtain ⟨x,y⟩ := v
  cases x using Fin.cases with
  | zero =>
    cases y using Fin.cases with
    | zero => simp [level] at hv
    | succ j =>
      simpa [incoming] using h (0,j.castSucc) (Or.inr ⟨rfl,rfl⟩)
  | succ i =>
    cases y using Fin.cases with
    | zero => simpa [incoming] using h (i.castSucc,0) (Or.inl ⟨rfl,rfl⟩)
    | succ j =>
      simp only [incoming,Fin.cases_succ]
      exact max_le (h (i.succ,j.castSucc) (Or.inr ⟨rfl,rfl⟩))
        (h (i.castSucc,j.succ) (Or.inl ⟨rfl,rfl⟩))

lemma at_origin (hu : level u = 0) : u = (0,0) := by
  unfold level at hu
  apply Prod.ext <;> apply Fin.ext <;> simp only [Fin.val_zero] <;> omega

lemma recover_nonneg_iff (G : Vertex n → ℝ) :
    (∀ v, 0 ≤ recover G v) ↔
      (∀ v, n < level v → 0 ≤ G v) ∧ 0 ≤ G (0,0) ∧
      ∀ u v, IsStep u v → level v ≤ n → G u ≤ G v := by
  constructor
  · intro h
    refine ⟨fun v hv => ?_,?_,fun u v hs hv => ?_⟩
    · simpa [recover,not_le.mpr hv] using h v
    · simpa [recover,level,incoming] using h (0,0)
    · have he := h v
      rw [recover,ite_eq_left hv] at he
      exact (le_incoming hs).trans (by linarith)
  · rintro ⟨he,ho,hs⟩ v
    rw [recover]
    split
    next hv =>
      rcases Nat.eq_zero_or_pos (level v) with hz|hz
      · rw [at_origin hz]; simpa [incoming] using ho
      · have hi := incoming_le hz (fun u h => hs u v h hv)
        linarith
    next hv => simpa using he v (not_le.mp hv)

lemma step_options (hs : IsStep u v) (hu : level u + 2 ≤ n) :
    v = nextX u hu ∨ v = nextY u hu := by
  rcases hs with ⟨hx,hy⟩|⟨hx,hy⟩
  · exact Or.inl (Prod.ext (Fin.ext hx) hy)
  · exact Or.inr (Prod.ext hx (Fin.ext hy))

lemma dual_deep (G : Vertex n → ℝ) (u : Vertex n) (hu : level u + 2 ≤ n) :
    dual G u + G u = min (G (nextX u hu)) (G (nextY u hu)) := by
  rw [dual,dualFiber,dite_eq_left hu,sub_add_cancel]

lemma dual_step (G : Vertex n → ℝ) (hs : IsStep u v) (hu : level u + 2 ≤ n) :
    dual G u + G u ≤ G v := by
  rw [dual_deep _ u hu]
  rcases step_options hs hu with rfl|rfl
  · exact min_le_left _ _
  · exact min_le_right _ _

lemma dual_outer (G : Vertex n → ℝ) (u : Vertex n) (hu : n < level u + 2) :
    dual G u = G u := dite_eq_right (not_le.mpr hu)

def floorValue (d : Vertex n → ℝ) (v : Vertex n) := incoming (passage d) v

lemma floor_from_origin (ho : 0 ≤ G (0,0)) (v : Vertex n) (hv : level v + 1 ≤ n) :
    floorValue (dual G) v ≤ G v := by
  suffices ∀ k : ℕ, ∀ z : Vertex n, level z = k → k+1 ≤ n → floorValue (dual G) z ≤ G z from
    this _ v rfl hv
  intro k
  induction k with
  | zero =>
    intro z hz _
    rw [at_origin hz]
    simpa [floorValue,incoming] using ho
  | succ k ih =>
    intro z hz hk
    refine incoming_le (by omega : 0 < level z) ?_
    intro u hu
    have hl : level u = k := by have := step_level hu; omega
    have he := ih u hl (by omega)
    rw [incoming_eq]
    exact (add_le_add_right he _).trans (dual_step G hu (by omega))

lemma origin_from_floor (hn : 0 < n)
    (h : ∀ v, level v + 1 = n → floorValue (dual G) v ≤ G v) : 0 ≤ G (0,0) := by
  have aux (k : ℕ) : ∀ v, level v + 1 + k = n → floorValue (dual G) v ≤ G v := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      intro v hv
      have hl : level v + 2 ≤ n := by omega
      have hnext (z : Vertex n) (hs : IsStep v z) : passage (dual G) v ≤ G z :=
        (le_incoming hs).trans (ih z (by rw [step_level hs]; omega))
      have hmin := le_min (hnext (nextX v hl) (Or.inl ⟨rfl,rfl⟩))
        (hnext (nextY v hl) (Or.inr ⟨rfl,rfl⟩))
      rw [← dual_deep G v hl,incoming_eq] at hmin
      exact le_of_add_le_add_left hmin
  simpa [floorValue,incoming] using aux (n-1) (0,0) (by simp [level]; omega)

/-- The coordinates on the last two levels are unchanged. Coordinates
beyond the triangle still carry their original weights. -/
def ValidDual (d : Vertex n → ℝ) :=
  (∀ v, n < level v → 0 ≤ d v) ∧
  (∀ u, level u + 2 ≤ n → 0 ≤ d u) ∧
  (∀ u, level u + 1 = n → floorValue d u ≤ d u) ∧
  ∀ u v, level u + 1 = n → IsStep u v → d u ≤ d v

lemma valid_iff (hn : 0 < n) (G : Vertex n → ℝ) :
    (∀ v, 0 ≤ recover G v) ↔ ValidDual (dual G) := by
  rw [recover_nonneg_iff]
  constructor
  · rintro ⟨he,ho,hs⟩
    refine ⟨fun v hv => ?_,fun u hu => ?_,fun u hu => ?_,fun u v hu h => ?_⟩
    · rw [dual_outer _ _ (by omega)]
      exact he v hv
    · have hl (v : Vertex n) (h : IsStep u v) := hs u v h (by rw [step_level h]; omega)
      have h := le_min (hl (nextX u hu) (Or.inl ⟨rfl,rfl⟩))
        (hl (nextY u hu) (Or.inr ⟨rfl,rfl⟩))
      rw [← dual_deep G u hu] at h
      linarith
    · rw [dual_outer _ u (by omega)]
      exact floor_from_origin ho _ hu.le
    · have hv := step_level h
      rw [dual_outer _ u (by omega),dual_outer _ v (by omega)]
      exact hs u v h (by omega)
  · rintro ⟨he,hr,hf,hs⟩
    refine ⟨fun v hv => ?_,origin_from_floor hn ?_,fun u v h hv => ?_⟩
    · rw [← dual_outer G v (by omega)]
      exact he _ hv
    · intro u hu
      have hl := hf u hu
      rwa [dual_outer _ u (by omega)] at hl
    · have hl := step_level h
      by_cases hu : level u + 2 ≤ n
      · linarith [dual_step G h hu,hr _ hu]
      · have h' := hs u v (by omega) h
        rwa [dual_outer _ u (by omega),dual_outer _ v (by omega)] at h'

lemma dualWeights_nonneg (hn : 0 < n) (d : Vertex n → ℝ) :
    (∀ v, 0 ≤ dualWeights d v) ↔ ValidDual d := by
  unfold dualWeights
  rw [valid_iff hn,dual_undual]

lemma dualTriangle (hn : 0 < n) (f : (Vertex n → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ w, f (dual (truncated w)) ∂grid n) =
      ∫⁻ d, (if ValidDual d then ENNReal.ofReal (Real.exp (-dualEnergy d)) else 0) * f d ∂volume := by
  rw [dual_pushforward f hf]
  simp only [productDensity_eq,dualWeights_nonneg hn,dual_energy]
open MeasureTheory Set
open scoped ENNReal Classical

variable {q : ℕ}

def insertTotal (i : Fin (q+1)) (t : ℝ) (y : Fin q → ℝ) : Fin (q+1) → ℝ :=
  i.insertNth (α := fun _ => ℝ) (t - ∑ j, y j) y

lemma insert_sum (i : Fin (q+1)) (t : ℝ) (y : Fin q → ℝ) : ∑ j, insertTotal i t y j = t := by
  rw [Fin.sum_univ_succAbove _ i]
  simp [insertTotal]

lemma insert_smul (i : Fin (q+1)) (t : ℝ) (y : Fin q → ℝ) :
    insertTotal i t (t • y) = t • insertTotal i 1 y := by
  apply funext
  rw [Fin.forall_iff_succAbove i]
  simp [insertTotal,← Finset.mul_sum,mul_sub]

lemma insert_volume (i : Fin (q+1)) :
    MeasurePreserving (Function.uncurry (insertTotal i)) volume volume := by
  have hm : Measurable (fun z : (Fin q → ℝ) × ℝ => z.2 - ∑ j, z.1 j) := by fun_prop
  have hs := (MeasurePreserving.id (volume : Measure (Fin q → ℝ))).skew_product
    (g := fun y (t : ℝ) => t - ∑ j, y j) hm
    (μc := volume) (μd := volume) (Filter.Eventually.of_forall fun y =>
      (measurePreserving_add_right volume (-(∑ j, y j))).map_eq)
  have hp : MeasurePreserving (@Prod.swap ℝ (Fin q → ℝ)) volume volume :=
    ⟨measurable_swap,Measure.prod_swap⟩
  have hp' : MeasurePreserving (@Prod.swap (Fin q → ℝ) ℝ) volume volume :=
    ⟨measurable_swap,Measure.prod_swap⟩
  have hi := (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i)
  exact hi.comp (hp'.comp (hs.comp hp))

lemma insert_integral (i : Fin (q+1)) (f : (Fin (q+1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂volume) = ∫⁻ t, ∫⁻ y, f (insertTotal i t y) ∂volume ∂volume := by
  have h := insert_volume i
  rw [← h.lintegral_comp hf,Measure.volume_eq_prod]
  exact lintegral_prod _ (hf.comp h.measurable).aemeasurable

lemma scaling_integral {ι : Type} [Fintype ι] {t : ℝ} (ht : 0 < t)
    (f : (ι → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂volume) =
      ENNReal.ofReal (t ^ Fintype.card ι) * ∫⁻ y, f (t • y) ∂volume := by
  have h := Measure.map_addHaar_smul (volume : Measure (ι → ℝ)) (inv_ne_zero ht.ne')
  have he : Measurable (fun y => f (t • y)) := by fun_prop
  have h' := lintegral_map (μ := (volume : Measure (ι → ℝ))) he
    (show Measurable fun x : ι → ℝ => t⁻¹ • x by fun_prop)
  rw [h,lintegral_smul_measure,smul_eq_mul,Module.finrank_pi,inv_pow,inv_inv,
    abs_of_pos (pow_pos ht _)] at h'
  simpa only [smul_inv_smul₀ ht.ne'] using h'.symm

def proportions (q : ℕ) := {y : Fin q → ℝ | (∀ j, 0 ≤ y j) ∧ ∑ j, y j ≤ 1}

lemma insert_nonneg_iff (i : Fin (q+1)) (t : ℝ) (y : Fin q → ℝ) :
    0 ≤ insertTotal i t y ↔ (∀ j, 0 ≤ y j) ∧ ∑ j, y j ≤ t := by
  change (∀ j, 0 ≤ insertTotal i t y j) ↔ _
  rw [Fin.forall_iff_succAbove i]
  simp [insertTotal,sub_nonneg,and_comm]

lemma proportions_measurable (q : ℕ) : MeasurableSet (proportions q) := by
  refine MeasurableSet.inter (measurableSet_setOfPred.mpr (Measurable.forall fun j =>
    measurableSet_setOfPred.mp (measurableSet_le measurable_const (measurable_pi_apply j)))) ?_
  exact measurableSet_le (Finset.measurable_fun_sum _ fun j _ => measurable_pi_apply j)
    measurable_const

lemma orthant_measurable (q : ℕ) : MeasurableSet (Ici (0 : Fin q → ℝ)) := by
  change MeasurableSet {y : Fin q → ℝ | ∀ j, 0 ≤ y j}
  exact measurableSet_setOfPred.mpr (Measurable.forall fun j =>
    measurableSet_setOfPred.mp (measurableSet_le measurable_const (measurable_pi_apply j)))

lemma simplex_slice (i : Fin (q+1)) {t : ℝ} (ht : 0 < t)
    (f : (Fin (q+1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, (Ici (0 : Fin (q+1) → ℝ)).indicator f (insertTotal i t y) ∂volume) =
      ENNReal.ofReal (t^q) * ∫⁻ u in proportions q, f (t • insertTotal i 1 u) ∂volume := by
  have hm : Measurable (insertTotal i t) :=
    (insert_volume i).measurable.comp measurable_prodMk_left
  rw [scaling_integral ht (fun y => (Ici (0 : Fin (q+1) → ℝ)).indicator f (insertTotal i t y))
    ((hf.indicator (orthant_measurable _)).comp hm),Fintype.card_fin,
    ← lintegral_indicator (proportions_measurable q)]
  congr 1
  apply lintegral_congr
  intro y
  have he : t • insertTotal i 1 y ∈ Ici (0 : Fin (q+1) → ℝ) ↔ y ∈ proportions q := by
    rw [mem_Ici,← show 0 ≤ insertTotal i 1 y ↔ y ∈ proportions q from insert_nonneg_iff i 1 y]
    change (∀ j, 0 ≤ t * insertTotal i 1 y j) ↔ (∀ j, 0 ≤ insertTotal i 1 y j)
    simp only [mul_nonneg_iff_of_pos_left ht]
  simp only [insert_smul,indicator,he]

lemma totalCoords (i : Fin (q+1)) (f : (Fin (q+1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in Ici (0 : Fin (q+1) → ℝ), f x ∂volume) =
      ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t^q) *
        (∫⁻ u in proportions q, f (t • insertTotal i 1 u) ∂volume) ∂volume := by
  rw [← lintegral_indicator (orthant_measurable _),
    insert_integral i _ (hf.indicator (orthant_measurable _)),← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr_ae
  have hn : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hn] with t ht
  rcases lt_or_gt_of_ne ht with h|h
  · rw [indicator_of_notMem (show t ∉ Ioi (0:ℝ) from not_lt.mpr h.le)]
    have hz (y : Fin q → ℝ) : insertTotal i t y ∉ Ici (0 : Fin (q+1) → ℝ) := by
      intro hy
      exact h.not_ge ((insert_sum i t y) ▸ Finset.sum_nonneg (fun j _ => hy j))
    simp only [indicator_of_notMem (hz _),lintegral_zero]
  · rw [indicator_of_mem (show t ∈ Ioi (0:ℝ) from h)]
    exact simplex_slice i h f hf
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
variable {q : ℕ}

def unitVector (x : Fin q → ℝ) := (∑ j, x j)⁻¹ • x

lemma unitVector_measurable (q : ℕ) : Measurable (unitVector (q := q)) := by
  unfold unitVector
  fun_prop

lemma unitVector_insert (i : Fin (q+1)) {t : ℝ} (ht : 0 < t) (y : Fin q → ℝ) :
    unitVector (t • insertTotal i 1 y) = insertTotal i 1 y := by
  rw [unitVector,← insert_smul,insert_sum,insert_smul,inv_smul_smul₀ ht.ne']

def radialMass (q : ℕ) :=
  ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t^q) * ENNReal.ofReal (Real.exp (-t)) ∂volume

lemma exponential_simplex (i : Fin (q+1)) (f : (Fin (q+1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (unitVector x) ∂Measure.pi (fun _ => expMeasure 1)) =
      radialMass q * ∫⁻ u in proportions q, f (insertTotal i 1 u) ∂volume := by
  let g := fun x : Fin (q+1) → ℝ =>
    ENNReal.ofReal (Real.exp (-(∑ j, x j))) * f (unitVector x)
  have hg : Measurable g := by
    unfold g
    have := unitVector_measurable (q+1)
    fun_prop
  have he : productDensity * (fun x => f (unitVector x)) = (Ici 0).indicator g := by
    funext x
    rw [Pi.mul_apply,productDensity_eq]
    by_cases h : ∀ j, 0 ≤ x j
    · rw [ite_eq_left h,indicator_of_mem (show x ∈ Ici 0 from h)]
    · rw [ite_eq_right h,zero_mul,indicator_of_notMem (show x ∉ Ici 0 from h)]
  have hm : Measurable fun t : ℝ => ENNReal.ofReal (t^q) * ENNReal.ofReal (Real.exp (-t)) :=
    by fun_prop
  rw [exponential_product,lintegral_withDensity_eq_lintegral_mul _ measurable_productDensity
    (g := fun x => f (unitVector x)) (hf.comp (unitVector_measurable _)),he,
    lintegral_indicator (orthant_measurable _),totalCoords i _ hg,radialMass,
    ← lintegral_mul_const _ hm]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have h : 0 < t := ht
  have ha (u : Fin q → ℝ) : g (t • insertTotal i 1 u) =
      ENNReal.ofReal (Real.exp (-t)) * f (insertTotal i 1 u) := by
    unfold g
    rw [unitVector_insert i h,← insert_smul,insert_sum]
  simp_rw [ha]
  rw [lintegral_const_mul _ (f := fun u => f (insertTotal i 1 u))
    (hf.comp ((insert_volume i).measurable.comp measurable_prodMk_left)),mul_assoc]

lemma simplex_mass (q : ℕ) : radialMass q * volume (proportions q) = 1 := by
  have hp := isProbabilityMeasure_expMeasure (show (0:ℝ) < 1 by norm_num)
  simpa using (exponential_simplex (Fin.last q) (fun _ => 1) measurable_const).symm

lemma simplex_volume_bounds (q : ℕ) :
    volume (proportions q) ≠ 0 ∧ volume (proportions q) ≠ ⊤ := by
  have h := simplex_mass q
  have h' : radialMass q ≠ 0 := fun he => by simp [he] at h
  constructor
  · intro he
    simp [he] at h
  · intro he
    simp [he,ENNReal.mul_top h'] at h

lemma simplex_average (i : Fin (q+1)) (t : ℝ)
    (f : (Fin (q+1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (t • unitVector x) ∂Measure.pi (fun _ => expMeasure 1)) =
      (volume (proportions q))⁻¹ * ∫⁻ u in proportions q, f (t • insertTotal i 1 u) ∂volume := by
  rw [exponential_simplex i (fun x => f (t • x)) (by fun_prop),
    ENNReal.eq_inv_of_mul_eq_one_left (simplex_mass q)]

lemma simplex_independent_index (i j : Fin (q+1)) (t : ℝ)
    (f : (Fin (q+1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ u in proportions q, f (t • insertTotal i 1 u) ∂volume) =
      ∫⁻ u in proportions q, f (t • insertTotal j 1 u) ∂volume := by
  have h := congrArg (fun z => volume (proportions q) * z)
    ((simplex_average i t f hf).symm.trans (simplex_average j t f hf))
  obtain ⟨hz,ht⟩ := simplex_volume_bounds q
  simpa only [← mul_assoc,ENNReal.mul_inv_cancel hz ht,one_mul] using h
open MeasureTheory
open scoped ENNReal Classical

variable {q : ℕ}

/-- A segment with q+1 valleys and q interior peaks. -/
abbrev Slots (q : ℕ) := Fin (q+1) ⊕ Fin q

def beforePeak (a : ℝ) (z : Slots q → ℝ) (i : Fin (q+1)) :=
  Fin.cases (motive := fun _ => ℝ) a (fun j => z (.inr j)) i

def downSteps (a : ℝ) (z : Slots q → ℝ) (i : Fin (q+1)) :=
  beforePeak a z i - z (.inl i)

def upFree (z : Slots q → ℝ) (i : Fin q) :=
  z (.inr i) - z (.inl i.castSucc)

def upSteps (b : ℝ) (z : Slots q → ℝ) (i : Fin (q+1)) :=
  Fin.lastCases (motive := fun _ => ℝ) b (fun j => z (.inr j)) i - z (.inl i)

def zigzagRank : Slots q → ℕ
  | .inl i => 2*i.val
  | .inr j => 2*j.val+1

def zigzagFiber (a : ℝ) : Slots q → (Slots q → ℝ) → ℝ → ℝ
  | .inl i, z, x => beforePeak a z i - x
  | .inr j, z, x => x - z (.inl j.castSucc)

lemma zigzag_volume (q : ℕ) (a : ℝ) :
    MeasurePreserving (fun z : Slots q → ℝ => (downSteps a z,upFree z)) volume volume := by
  have h : MeasurePreserving (fun (z : Slots q → ℝ) i => zigzagFiber a i z (z i))
      volume volume := by
    refine (triangular_volume zigzagRank (zigzagFiber a) ?_ ?_ ?_ ?_).1
    · rintro (i|j)
      · cases i using Fin.cases <;> simp [zigzagFiber,beforePeak] <;> fun_prop
      · simp only [zigzagFiber]; fun_prop
    · rintro (i|j) z
      · exact Measure.measurePreserving_sub_left (volume : Measure ℝ) (beforePeak a z i)
      · exact measurePreserving_add_right volume (-z (.inl j.castSucc))
    · rintro (i|j) z
      · exact (show Function.Involutive (zigzagFiber a (.inl i) z) from
          fun x => sub_sub_cancel _ _).bijective
      · exact (Equiv.addRight (-z (.inl j.castSucc))).bijective
    · rintro (i|j) w v h <;> funext x
      · cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          simp only [zigzagFiber,beforePeak,Fin.cases_succ]
          rw [h (.inr i) (by simp only [zigzagRank,Fin.val_succ]; omega)]
      · simp only [zigzagFiber]
        rw [h (.inl j.castSucc) (by simp [zigzagRank])]
  exact (volume_measurePreserving_sumPiEquivProdPi (fun _ : Slots q => ℝ)).comp h

lemma down_sum (a : ℝ) (z : Slots q → ℝ) :
    ∑ i, downSteps a z i = a + (∑ i, z (.inr i)) - ∑ i, z (.inl i) := by
  unfold downSteps
  rw [Finset.sum_sub_distrib,Fin.sum_univ_succ (beforePeak a z)]
  simp [beforePeak]

lemma up_sum (b : ℝ) (z : Slots q → ℝ) :
    ∑ i, upSteps b z i = b + (∑ i, z (.inr i)) - ∑ i, z (.inl i) := by
  unfold upSteps
  rw [Finset.sum_sub_distrib,Fin.sum_univ_castSucc (fun i => Fin.lastCases (motive := fun _ => ℝ) b (fun j => z (.inr j)) i)]
  simp [add_comm]

lemma segment_energy (a b : ℝ) (z : Slots q → ℝ) :
    (∑ i, z (.inl i)) - (∑ i, z (.inr i)) =
      a - (a-b)/2 - ((∑ i, downSteps a z i) + ∑ i, upSteps b z i)/2 := by
  rw [down_sum,up_sum]
  ring

lemma upSteps_eq (a b : ℝ) (z : Slots q → ℝ) :
    upSteps b z = insertTotal (Fin.last q) ((∑ i, downSteps a z i) - (a-b)) (upFree z) := by
  have he : (∑ i, upSteps b z i) = (∑ i, downSteps a z i) - (a-b) := by
    rw [up_sum,down_sum]; ring
  have hh (i : Fin q) : upSteps b z i.castSucc = upFree z i := by simp [upSteps,upFree]
  rw [Fin.sum_univ_castSucc] at he
  simp_rw [hh] at he
  funext i
  cases i using Fin.lastCases with
  | last =>
    rw [insertTotal,Fin.insertNth_apply_same]
    linarith
  | cast i =>
    rw [hh,insertTotal,← Fin.succAbove_last_apply i,Fin.insertNth_apply_succAbove]

lemma segment_free (a b : ℝ)
    (f : ((Fin (q+1) → ℝ) × (Fin (q+1) → ℝ)) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f (downSteps a z,upSteps b z) ∂volume) =
      ∫⁻ d : Fin (q+1) → ℝ, ∫⁻ u : Fin q → ℝ,
        f (d,insertTotal (Fin.last q) ((∑ i, d i) - (a-b)) u) ∂volume ∂volume := by
  let g := fun y : (Fin (q+1) → ℝ) × (Fin q → ℝ) =>
    f (y.1,insertTotal (Fin.last q) ((∑ i, y.1 i) - (a-b)) y.2)
  have hg : Measurable g := hf.comp (measurable_fst.prodMk
    ((insert_volume (Fin.last q)).measurable.comp
      ((show Measurable fun y : (Fin (q+1) → ℝ) × (Fin q → ℝ) =>
        (∑ i, y.1 i) - (a-b) by fun_prop).prodMk measurable_snd)))
  calc
    _ = ∫⁻ z, g (downSteps a z,upFree z) ∂volume := by
      apply lintegral_congr
      intro z
      rw [upSteps_eq a b z]
    _ = ∫⁻ y, g y ∂volume := (zigzag_volume q a).lintegral_comp hg
    _ = _ := by rw [Measure.volume_eq_prod]; exact lintegral_prod _ hg.aemeasurable

lemma segmentCoords (a b : ℝ) (i : Fin (q+1))
    (f : ((Fin (q+1) → ℝ) × (Fin (q+1) → ℝ)) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f (downSteps a z,upSteps b z) ∂volume) =
      ∫⁻ t : ℝ, ∫⁻ d : Fin q → ℝ, ∫⁻ u : Fin q → ℝ,
        f (insertTotal i t d,insertTotal (Fin.last q) (t - (a-b)) u) ∂volume ∂volume ∂volume := by
  let g := fun y : (Fin (q+1) → ℝ) × (Fin q → ℝ) =>
    f (y.1,insertTotal (Fin.last q) ((∑ j, y.1 j) - (a-b)) y.2)
  have hg : Measurable g := hf.comp (measurable_fst.prodMk
    ((insert_volume (Fin.last q)).measurable.comp
      ((show Measurable fun y : (Fin (q+1) → ℝ) × (Fin q → ℝ) =>
        (∑ j, y.1 j) - (a-b) by fun_prop).prodMk measurable_snd)))
  rw [segment_free a b f hf]
  change (∫⁻ d, ∫⁻ u, g (d,u) ∂volume ∂volume) = _
  rw [insert_integral i _ hg.lintegral_prod_right]
  simp only [g,insert_sum]
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

lemma iid_restrict {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → κ)
    (hf : Function.Injective f) :
    MeasurePreserving (fun w : κ → ℝ => w ∘ f)
      (Measure.pi fun _ => expMeasure 1) (Measure.pi fun _ => expMeasure 1) := by
  have hp := isProbabilityMeasure_expMeasure (show (0:ℝ) < 1 by norm_num)
  let : Fintype (Set.range f) := Subtype.fintype (fun i => i ∈ Set.range f)
  let e := Equiv.ofInjective f hf
  have hs := measurePreserving_piEquivPiSubtypeProd (fun _ : κ => expMeasure 1)
    (fun i => i ∈ Set.range f)
  have he := measurePreserving_arrowCongr' (fun _ : ι => expMeasure 1)
    (fun _ : Set.range f => expMeasure 1) e (MeasurableEquiv.refl ℝ)
    (fun _ => MeasurePreserving.id _)
  exact (he.symm _).comp (measurePreserving_fst.comp hs)

variable {n : ℕ}

def fit (m : ℕ) (i : Fin (n+1)) : Fin (m+1) := ⟨min i.val m, by omega⟩
def fitVertex (m : ℕ) (v : Vertex n) : Vertex m := (fit m v.1,fit m v.2)

lemma fit_zero (n m : ℕ) : fit m (0 : Fin (n+1)) = 0 := by ext; simp [fit]

lemma fit_inj {m : ℕ} {v u : Vertex n} (hv : level v ≤ m) (hu : level u ≤ m)
    (h : fitVertex m v = fitVertex m u) : v = u := by
  unfold level at *
  simp only [fitVertex,fit,Prod.mk.injEq,Fin.mk.injEq] at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def rearDepth (j : Fin (2*n)) := 2*n - (j.val+1)

def cutIndex (j : Fin (2*n)) (v : Vertex n) : Vertex j.val ⊕ Vertex (rearDepth j) :=
  if level v ≤ j.val then .inl (fitVertex j.val v)
  else .inr (fitVertex (rearDepth j) (mirror v))

lemma cutIndex_inj (j : Fin (2*n)) : Function.Injective (cutIndex j) := by
  intro v u h
  unfold cutIndex at h
  split at h <;> split at h
  · exact fit_inj (by assumption) (by assumption) (Sum.inl.inj h)
  · contradiction
  · contradiction
  · have hv := level_mirror v
    have hu := level_mirror u
    have hh := fit_inj (m := rearDepth j) (v := mirror v) (u := mirror u)
      (by unfold rearDepth; omega) (by unfold rearDepth; omega) (Sum.inr.inj h)
    simpa only [mirror_involutive] using congrArg mirror hh

abbrev CutArrays (j : Fin (2*n)) :=
  (Vertex j.val → ℝ) × (Vertex (rearDepth j) → ℝ)

def assemble (j : Fin (2*n)) (z : CutArrays j) : Vertex n → ℝ :=
  fun v => if level v ≤ j.val then z.1 (fitVertex j.val v)
    else z.2 (fitVertex (rearDepth j) (mirror v))

lemma assemble_preserves (j : Fin (2*n)) :
    MeasurePreserving (assemble j) ((grid j.val).prod (grid (rearDepth j))) (grid n) := by
  have hp := isProbabilityMeasure_expMeasure (show (0:ℝ) < 1 by norm_num)
  have h := (iid_restrict (cutIndex j) (cutIndex_inj j)).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ => expMeasure 1))
  convert h using 1 <;> try rfl
  funext z v
  simp only [Function.comp_apply,assemble,cutIndex]
  split <;> rfl

lemma fit_succ {m : ℕ} (i : Fin n) (hi : i.val < m) :
    fit m i.succ = (⟨i.val,hi⟩ : Fin m).succ := by
  apply Fin.ext; simp only [fit,Fin.val_succ];omega

lemma fit_cast {m : ℕ} (i : Fin n) (hi : i.val < m) :
    fit m i.castSucc = (⟨i.val,hi⟩ : Fin m).castSucc := by
  apply Fin.ext; simp only [fit,Fin.val_castSucc];omega

lemma fit_passage {m : ℕ} {w : Vertex n → ℝ} {u : Vertex m → ℝ}
    (hw : ∀ v, level v ≤ m → w v = u (fitVertex m v)) (v : Vertex n) (hv : level v ≤ m) :
    passage w v = passage u (fitVertex m v) := by
  have h := passage_recursion w
  have g := passage_recursion u
  obtain ⟨x,y⟩ := v
  induction x using Fin.induction generalizing y with
  | zero =>
    induction y using Fin.induction with
    | zero => rw [h.base,hw _ hv]; simp [fitVertex,fit_zero,g.base]
    | succ j ih =>
      have hj : j.val < m := by simpa [level] using hv
      have h₁ := h.left j
      have h₂ := g.left ⟨j.val,hj⟩
      unfold vertical at h₁ h₂
      rw [hw _ hv,ih (by simp [level]; omega)] at h₁
      simp only [fitVertex,fit_zero,fit_cast j hj,fit_succ j hj] at h₁ ⊢
      linarith
  | succ i hi =>
    induction y using Fin.induction with
    | zero =>
      have hx : i.val < m := by simpa [level] using hv
      have h₁ := h.bottom i
      have h₂ := g.bottom ⟨i.val,hx⟩
      unfold horizontal at h₁ h₂
      rw [hw _ hv,hi 0 (by simp [level]; omega)] at h₁
      simp only [fitVertex,fit_zero,fit_cast i hx,fit_succ i hx] at h₁ ⊢
      linarith
    | succ j hj =>
      have hv' : i.val+1+(j.val+1) ≤ m := hv
      have hi' : i.val < m := by omega
      have hj' : j.val < m := by omega
      rw [h.step,hw _ hv,hj (by simp only [level,Fin.val_succ,Fin.val_castSucc];omega),
        hi j.succ (by simp only [level,Fin.val_succ,Fin.val_castSucc];omega)]
      simp only [fitVertex,fit_cast i hi',fit_succ i hi',fit_cast j hj',fit_succ j hj',g.step]

lemma edge_levels (j : Fin (2*n)) {e : Edge n} (he : e ∈ edges j) :
    level e.1 = j.val ∧ level (mirror e.2) = rearDepth j := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
  refine ⟨path_level hp _,?_⟩
  have h := level_mirror (p j.succ)
  rw [path_level hp,Fin.val_succ] at h
  change level (mirror (p j.succ)) = 2*n - (j.val+1)
  omega

def paddedScore (j : Fin (2*n)) (e : Edge n) (z : CutArrays j) :=
  passage z.1 (fitVertex j.val e.1) +
    passage z.2 (fitVertex (rearDepth j) (mirror e.2))

lemma edge_padded (j : Fin (2*n)) {e : Edge n} (he : e ∈ edges j) (z : CutArrays j) :
    edgeScore j e (assemble j z) = paddedScore j e z := by
  rw [edge_passage j he]
  obtain ⟨h₁,h₂⟩ := edge_levels j he
  refine congrArg₂ (· + ·) (fit_passage (fun v h => ite_eq_left h) _ h₁.le)
    (fit_passage ?_ _ h₂.le)
  intro v hv
  have h := level_mirror v
  unfold rearDepth at hv
  have h' : ¬level (mirror v) ≤ j.val := by omega
  simp only [Function.comp_apply,assemble,ite_eq_right h',mirror_involutive]

abbrev cutLaw (j : Fin (2*n)) := (grid j.val).prod (grid (rearDepth j))

def picked (j : Fin (2*n)) (z : CutArrays j) := edge j (winner (assemble j z))

def winsCut (j : Fin (2*n)) (e : Edge n) (z : CutArrays j) :=
  e ∈ edges j ∧ ∀ a ∈ edges j, paddedScore j a z ≤ paddedScore j e z

lemma winsCut_iff (j : Fin (2*n)) (e : Edge n) (z : CutArrays j) :
    winsCut j e z ↔ EdgeWins j e (assemble j z) := by
  constructor
  · rintro ⟨he,h⟩
    exact ⟨he,fun a ha => by rw [edge_padded _ he,edge_padded _ ha]; exact h a ha⟩
  · rintro ⟨he,h⟩
    exact ⟨he,fun a ha => by rw [← edge_padded _ he,← edge_padded _ ha]; exact h a ha⟩

lemma measurable_winsCut (j : Fin (2*n)) (e : Edge n) : Measurable (winsCut j e) := by
  have he : winsCut j e = EdgeWins j e ∘ assemble j := by
    funext z; exact propext (winsCut_iff _ _ _)
  rw [he]
  exact (measurable_edgeWins j e).comp (assemble_preserves j).measurable

lemma picked_ae (j : Fin (2*n)) :
    ∀ᵐ z ∂cutLaw j, ∀ e, winsCut j e z ↔ picked j z = e := by
  filter_upwards [(assemble_preserves j).quasiMeasurePreserving.ae (edge_ae j)] with z hz e
  rw [winsCut_iff]
  exact hz e

lemma selected_integral (j : Fin (2*n)) (f : Edge n → CutArrays j → ℝ≥0∞)
    (hf : ∀ e, Measurable (f e)) :
    (∫⁻ z, f (picked j z) z ∂cutLaw j) =
      ∑ e ∈ edges j, ∫⁻ z in {z | winsCut j e z}, f e z ∂cutLaw j := by
  have hs (e : Edge n) := measurableSet_setOfPred.mpr (measurable_winsCut j e)
  simp_rw [← lintegral_indicator (hs _)]
  rw [← lintegral_finsetSum _ (fun e _ => (hf e).indicator (hs e))]
  apply lintegral_congr_ae
  filter_upwards [picked_ae j] with z hz
  simp only [indicator,mem_ofPred_eq,hz]
  rw [Finset.sum_eq_single_of_mem (picked j z) (edge_mem (winner_mem _) j)
    (fun b _ h => ite_eq_right h.symm)]
  simp

lemma padded_gap {j : Fin (2*n)} {z : CutArrays j} {a : Edge n}
    (h : Rival j (picked j z) a) :
    successorGap (assemble j z) j =
      some (paddedScore j (picked j z) z - paddedScore j a z) := by
  unfold picked at *
  rw [successorGap_edge j h,edge_padded _ (edge_mem (winner_mem _) j),edge_padded _ h.1]
open MeasureTheory ProbabilityTheory Set
open scoped Classical
variable {n : ℕ}

lemma visit (v : Vertex n) (k : Fin (2*n+1)) (h : level v = k.val) :
    ∃ p ∈ paths n, p k = v := by
  let x (r : Fin (2*n+1)) := min n (min r.val v.1.val + (r.val-k.val))
  have hx (r : Fin (2*n+1)) : x r ≤ r.val ∧ r.val - x r ≤ n := by
    unfold level at h
    unfold x
    omega
  let p : Route n := fun r => (⟨x r,by unfold x;omega⟩,⟨r.val-x r,by have := hx r;omega⟩)
  refine ⟨p,path_iff.mpr ⟨?_,?_,?_⟩,?_⟩
  · simp [p,x]
  · have he := hx (Fin.last (2*n))
    simp only [Fin.val_last] at he
    apply Prod.ext <;> apply Fin.ext <;> simp only [p,Fin.val_last] <;> unfold x at * <;> omega
  · intro r
    have hr := hx r.castSucc
    have hr' : x r.castSucc ≤ x r.succ ∧ x r.succ ≤ x r.castSucc + 1 := by
      simp only [x,Fin.val_castSucc,Fin.val_succ]
      unfold level at h
      omega
    simp only [IsStep,p,Fin.mk.injEq,Fin.val_succ,Fin.val_castSucc]
    simp only [Fin.val_castSucc] at hr
    omega
  · unfold level at h
    apply Prod.ext <;> apply Fin.ext <;> simp only [p,x] <;> omega

lemma mem_edges_iff (j : Fin (2*n)) (e : Edge n) :
    e ∈ edges j ↔ level e.1 = j.val ∧ IsStep e.1 e.2 := by
  constructor
  · intro h
    exact ⟨(edge_levels j h).1,edge_step j h⟩
  · rintro ⟨h,hs⟩
    obtain ⟨p,hp,he⟩ := visit e.1 j.castSucc h
    obtain ⟨q,hq,he'⟩ := visit e.2 j.succ (by rw [step_level hs,h]; rfl)
    refine Finset.mem_image.mpr ⟨splice p q j,splice_mem hp hq j (by rw [he,he']; exact hs),?_⟩
    rw [edge,splice_left _ _ _ le_rfl,splice_right _ _ _ le_rfl,he,he']

def rotate (b : Bool) (v : Vertex n) : Vertex n := if b then v.swap else v

lemma rotate_twice (b : Bool) (v : Vertex n) : rotate b (rotate b v) = v := by
  cases b <;> simp [rotate]

lemma rotate_level (b : Bool) (v : Vertex n) : level (rotate b v) = level v := by
  cases b <;> simp [level,rotate,add_comm]

lemma rotate_step (b : Bool) {u v : Vertex n} (h : IsStep u v) :
    IsStep (rotate b u) (rotate b v) := by
  cases b
  · exact h
  · rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact Or.inr ⟨h₂,h₁⟩
    · exact Or.inl ⟨h₂,h₁⟩

def position (b : Bool) (e : Edge n) :=
  (rotate b e.1).1.val + (rotate b e.2).1.val

def inChain (j : Fin (2*n)) (r : ℕ) :=
  r ≤ 2*n ∧ r ≤ 2*j.val+1 ∧ 2*j.val+1 ≤ 2*n+r

lemma position_bounds {j : Fin (2*n)} {e : Edge n} (he : e ∈ edges j) (b : Bool) :
    inChain j (position b e) := by
  have h₁ := (rotate_level b e.1).trans (edge_levels j he).1
  have h₂ := step_level (rotate_step b (edge_step j he))
  unfold inChain position
  unfold level at *
  omega

lemma position_coords {j : Fin (2*n)} {e : Edge n} (he : e ∈ edges j) (b : Bool) :
    (rotate b e.1).1.val = position b e / 2 ∧
    (rotate b e.2).1.val = (position b e + 1) / 2 := by
  unfold position
  rcases rotate_step b (edge_step j he) with ⟨h,_⟩|⟨h,_⟩
  · omega
  · rw [h];omega

def atLevel (n h x : ℕ) : Vertex n :=
  (⟨min n x,by omega⟩,⟨min n (h-x),by omega⟩)

def edgeAt (j : Fin (2*n)) (b : Bool) (r : ℕ) : Edge n :=
  (rotate b (atLevel n j.val (r/2)),rotate b (atLevel n (j.val+1) ((r+1)/2)))

lemma edgeAt_position {j : Fin (2*n)} {e : Edge n} (he : e ∈ edges j) (b : Bool) :
    edgeAt j b (position b e) = e := by
  obtain ⟨h₁,h₂⟩ := position_coords he b
  have h₃ := (rotate_level b e.1).trans (edge_levels j he).1
  have h₄ := step_level (rotate_step b (edge_step j he))
  have h (v : Vertex n) : atLevel n (level v) v.1.val = v := by
    apply Prod.ext <;> apply Fin.ext <;> simp only [atLevel,level] <;> omega
  rw [edgeAt,← h₁,← h₂,← h₃,← h₄,h,h,rotate_twice,rotate_twice]

lemma edgeAt_mem {j : Fin (2*n)} {r : ℕ} (hr : inChain j r) (b : Bool) :
    edgeAt j b r ∈ edges j := by
  unfold inChain at hr
  rw [mem_edges_iff,edgeAt]
  refine ⟨?_,rotate_step b ?_⟩
  · dsimp only; rw [rotate_level]; simp only [atLevel,level]; omega
  · simp only [atLevel,IsStep,Fin.mk.injEq]; omega

lemma position_edgeAt {j : Fin (2*n)} {r : ℕ} (hr : inChain j r) (b : Bool) :
    position b (edgeAt j b r) = r := by
  unfold inChain at hr
  simp only [position,edgeAt,rotate_twice,atLevel]
  omega

def direction (e : Edge n) : Bool := decide (e.2.1.val = e.1.1.val + 1)

lemma position_even {j : Fin (2*n)} {e : Edge n} (he : e ∈ edges j) :
    position (direction e) e = 2 * (rotate (direction e) e.1).1.val := by
  rcases edge_step j he with ⟨h,h'⟩|⟨h,h'⟩
  · simp [direction,h,position,rotate,h',two_mul]
  · simp [direction,h,position,rotate,two_mul]

lemma next_rival {j : Fin (2*n)} {e : Edge n} (he : e ∈ edges j)
    (h : inChain j (position (direction e) e + 1)) :
    Rival j e (edgeAt j (direction e) (position (direction e) e + 1)) := by
  have hl : (edgeAt j (direction e) (position (direction e) e + 1)).1 = e.1 := by
    have he' := congrArg Prod.fst (edgeAt_position he (direction e))
    have hdiv : (position (direction e) e + 1)/2 = position (direction e) e /2 := by
      rw [position_even he];omega
    simp only [edgeAt,hdiv] at he' ⊢
    exact he'
  refine ⟨edgeAt_mem h _,hl,fun hn => ?_⟩
  have hpos := position_edgeAt h (direction e)
  rw [Prod.ext hl hn] at hpos
  omega

lemma rival_next {j : Fin (2*n)} {e a : Edge n} (he : e ∈ edges j) (h : Rival j e a) :
    position (direction e) a = position (direction e) e + 1 := by
  have ha := position_coords h.1 (direction e)
  rw [h.2.1] at ha
  have hne : position (direction e) a ≠ position (direction e) e := by
    intro hp
    have h' := edgeAt_position h.1 (direction e)
    rw [hp,edgeAt_position he] at h'
    exact h.2.2 (congrArg Prod.snd h'.symm)
  have he' := position_even he
  omega

lemma forced_of_no_room {j : Fin (2*n)} {w : Vertex n → ℝ}
    (h : ¬inChain j (position (direction (edge j (winner w))) (edge j (winner w)) + 1)) :
    successorGap w j = none := by
  apply successorGap_forced
  intro a ha
  apply h
  rw [← rival_next (edge_mem (winner_mem w) j) ha]
  exact position_bounds ha.1 _

def chainScore (j : Fin (2*n)) (b : Bool) (z : CutArrays j) (r : ℕ) :=
  paddedScore j (edgeAt j b r) z

def chainLoss (j : Fin (2*n)) (e : Edge n) (z : CutArrays j) (k : ℕ) :=
  let r := position (direction e) e
  chainScore j (direction e) z r - chainScore j (direction e) z (r+k)

lemma cut_chain_iff {j : Fin (2*n)} {e : Edge n} (he : e ∈ edges j) (z : CutArrays j)
    (b : Bool) :
    winsCut j e z ↔ ∀ r, inChain j r → chainScore j b z r ≤ chainScore j b z (position b e) := by
  simp only [chainScore,edgeAt_position he]
  constructor
  · exact fun h r hr => h.2 _ (edgeAt_mem hr b)
  · intro h
    exact ⟨he,fun a ha => by simpa only [edgeAt_position ha] using h _ (position_bounds ha b)⟩

lemma loss_nonneg {j : Fin (2*n)} {e : Edge n} {z : CutArrays j}
    (h : winsCut j e z) {k : ℕ} (hk : inChain j (position (direction e) e + k)) :
    0 ≤ chainLoss j e z k :=
  sub_nonneg.mpr ((cut_chain_iff h.1 z (direction e)).mp h _ hk)

lemma gap_first_loss {j : Fin (2*n)} (z : CutArrays j)
    (h : inChain j (position (direction (picked j z)) (picked j z) + 1)) :
    successorGap (assemble j z) j = some (chainLoss j (picked j z) z 1) := by
  have he : picked j z ∈ edges j := edge_mem (winner_mem _) j
  rw [padded_gap (next_rival he h)]
  simp only [chainLoss,chainScore,edgeAt_position he]

def forwardPeak (j : Fin (2*n)) (b : Bool) (z : CutArrays j) (x : ℕ) :=
  passage z.1 (fitVertex j.val (rotate b (atLevel n j.val x)))

def backwardPeak (j : Fin (2*n)) (b : Bool) (z : CutArrays j) (x : ℕ) :=
  passage z.2 (fitVertex (rearDepth j) (mirror (rotate b (atLevel n (j.val+1) x))))

lemma chain_score_split (j : Fin (2*n)) (b : Bool) (z : CutArrays j) (r : ℕ) :
    chainScore j b z r = forwardPeak j b z (r/2) + backwardPeak j b z ((r+1)/2) := rfl

def stepLoss (j : Fin (2*n)) (e : Edge n) (z : CutArrays j) (i : ℕ) : ℝ :=
  let b := direction e
  let x := (rotate b e.1).1.val + i/2
  if i % 2 = 0 then backwardPeak j b z x - backwardPeak j b z (x+1)
  else forwardPeak j b z x - forwardPeak j b z (x+1)

lemma chainLoss_eq_sum {j : Fin (2*n)} {e : Edge n} (he : e ∈ edges j) (z : CutArrays j)
    (k : ℕ) : chainLoss j e z k = ∑ i ∈ Finset.range k, stepLoss j e z i := by
  induction k with
  | zero => simp [chainLoss]
  | succ k ih =>
    rw [Finset.sum_range_succ,← ih]
    unfold chainLoss stepLoss
    simp only [chain_score_split,position_even he]
    let x := (rotate (direction e) e.1).1.val
    have h₁ : (2*x+k)/2 = x+k/2 := by omega
    have h₂ : (2*x+k+1+1)/2 = x+k/2+1 := by omega
    rw [← Nat.add_assoc (2*x) k 1,h₁,h₂]
    split
    · rw [show (2*x+k+1)/2 = x+k/2 by omega]; ring
    · rw [show (2*x+k+1)/2 = x+k/2+1 by omega]; ring

lemma room_of_strip {j : Fin (2*n)} {e : Edge n} (he : e ∈ edges j)
    (k : ℕ)
    (h₁ : 2*k + |(e.1.1.val : ℤ) - e.1.2.val| + 2 ≤ j.val)
    (h₂ : 2*k + |(e.1.1.val : ℤ) - e.1.2.val| + j.val + 2 ≤ 2*(n : ℤ)) :
    ∀ b : Bool, (2*k ≤ position b e ∧ inChain j (position b e - 2*k)) ∧
      inChain j (position b e + 2*k) := by
  intro b
  have hl := (edge_levels j he).1
  unfold level at hl
  have hx := position_coords he b
  have ha := le_abs_self ((e.1.1.val : ℤ) - e.1.2.val)
  have hb := neg_le_abs ((e.1.1.val : ℤ) - e.1.2.val)
  unfold inChain
  cases b <;> simp only [rotate,Bool.false_eq_true,ite_true,ite_false,Prod.fst_swap] at hx <;> omega
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal

variable {n : ℕ} {w : Vertex n → ℝ}

lemma grid_nonneg (n : ℕ) : ∀ᵐ w ∂grid n, ∀ v, 0 ≤ w v := by
  have hp := isProbabilityMeasure_expMeasure (show (0:ℝ) < 1 by norm_num)
  have h : ∀ᵐ x ∂expMeasure 1, 0 ≤ x := by
    apply ae_iff.mpr
    apply measure_mono_null (t := Iic 0)
    · exact fun _ h => (not_le.mp h).le
    · rw [← ofReal_cdf,cdf_expMeasure_eq zero_lt_one]; simp
  exact ae_all_iff.mpr fun v => (measurePreserving_eval
    (fun _ : Vertex n => expMeasure 1) v).quasiMeasurePreserving.ae h

lemma mirror_preserves (n : ℕ) :
    MeasurePreserving (fun w => w ∘ mirror) (grid n) (grid n) :=
  iid_restrict mirror (Function.Involutive.injective mirror_involutive)

def errorRate (n : ℕ) (b : ℝ) := Real.exp (-(b^2/(n:ℝ))/256)

lemma site_tail (hn : 0 < n) {b : ℝ} (hb : 1 ≤ b) (hb' : b ≤ n) (u : Vertex n) :
    (grid n).real {w | 2*b < w u} ≤ 2*errorRate n b := by
  have h := absolute_tail (r := fun _ : Vertex n => (1:ℝ)) (fun _ => zero_lt_one)
    {u} (fun _ _ => by norm_num) (R := n) (by positivity)
    (by simp; linarith [show (1:ℝ) ≤ n from by exact_mod_cast hn]) (by linarith : 0 ≤ b) hb'
  refine le_trans (measureReal_mono ?_ (measure_ne_top (grid n) _)) h
  intro w hw
  change 2*b < w u at hw
  simp only [mem_ofPred_eq,centered,Finset.sum_singleton,div_one]
  exact (show b ≤ w u - 1 by linarith).trans (le_abs_self _)

def legRate (n : ℕ) (b : ℝ) := ((n:ℝ)+1)^2 * (4*errorRate n b)

lemma passage_measurable (n : ℕ) : Measurable (passage (n := n)) := by
  apply Measurable.of_eval
  rintro ⟨x,y⟩
  induction x using Fin.induction generalizing y with
  | zero =>
    induction y using Fin.induction with
    | zero => exact measurable_pi_apply (0,0)
    | succ j ih =>
      have he (w : Vertex n → ℝ) := (passage_recursion w).left j
      have he' (w : Vertex n → ℝ) : passage w (0,j.succ) = w (0,j.succ) + passage w (0,j.castSucc) :=
        sub_eq_iff_eq_add.mp (he w)
      change Measurable (fun w : Vertex n → ℝ => passage w (0,j.succ))
      simp_rw [he']
      exact (measurable_pi_apply _).add ih
  | succ i hi =>
    induction y using Fin.induction with
    | zero =>
      have he' (w : Vertex n → ℝ) : passage w (i.succ,0) = w (i.succ,0) + passage w (i.castSucc,0) :=
        sub_eq_iff_eq_add.mp ((passage_recursion w).bottom i)
      change Measurable (fun w : Vertex n → ℝ => passage w (i.succ,0))
      simp_rw [he']
      exact (measurable_pi_apply _).add (hi 0)
    | succ j hj =>
      change Measurable (fun w : Vertex n → ℝ => passage w (i.succ,j.succ))
      simp_rw [fun w => (passage_recursion w).step i j]
      exact (measurable_pi_apply _).add (hj.max (hi j.succ))

lemma bad_tilt {a b : ℝ} (ha : 1/4 ≤ a) (ha' : a ≤ 3/4)
    (hn : 0 < n) (hb : 0 ≤ b) (hb' : b ≤ n)
    {F : (Vertex n → ℝ) → (Vertex n → ℝ)} (hF : MeasurePreserving F (grid n) (grid n)) :
    (grid n).real {w | ¬GoodTilt a (2*b) (F w)} ≤ legRate n b := by
  let s := {w : Vertex n → ℝ | ∃ v, 2*b ≤ |tiltedPassage a w v - w (0,0) - shape a v|}
  have h : (grid n).real s ≤ legRate n b :=
    passage_uniform ha ha' (by positivity : (0:ℝ) < n) hb hb' (by linarith)
  have hs : MeasurableSet s := by
    have ht : Measurable (tiltedPassage (n := n) a) :=
      (passage_measurable n).comp (rescale_preserves n (by linarith : 0 < a) (by linarith)).measurable
    refine measurableSet_setOfPred.mpr (Measurable.exists fun v =>
      measurableSet_setOfPred.mp (measurableSet_le measurable_const ?_))
    fun_prop
  have sub : {w | ¬GoodTilt a (2*b) (F w)} ⊆ F ⁻¹' s := by
    intro w hw
    change ¬∀ v, |tiltedPassage a (F w) v - F w (0,0) - shape a v| ≤ 2*b at hw
    obtain ⟨v,hv⟩ := not_forall.mp hw
    exact ⟨v,(not_le.mp hv).le⟩
  apply (measureReal_mono sub).trans
  rw [Measure.real,← Measure.map_apply hF.measurable hs,hF.map_eq]
  exact h

def FailureBound (n : ℕ) (P : (Vertex n → ℝ) → Prop) (c : ℝ) :=
  (grid n).real {w | ¬P w} ≤ c

lemma FailureBound.and {P Q : (Vertex n → ℝ) → Prop} {c d : ℝ}
    (hp : FailureBound n P c) (hq : FailureBound n Q d) :
    FailureBound n (fun w => P w ∧ Q w) (c+d) := by
  have he : {w | ¬ (P w ∧ Q w)} = {w | ¬ P w} ∪ {w | ¬ Q w} := by
    ext w; simp [imp_iff_not_or]
  unfold FailureBound
  rw [he]
  exact (measureReal_union_le _ _).trans (add_le_add hp hq)

lemma FailureBound.imp {P Q : (Vertex n → ℝ) → Prop} {c d : ℝ}
    (hp : FailureBound n P c) (h : ∀ w, P w → Q w) (hd : c ≤ d) :
    FailureBound n Q d :=
  (measureReal_mono (show {w | ¬Q w} ⊆ {w | ¬P w} from
    fun w hw hw' => hw (h w hw'))).trans (le_trans hp hd)

def StripData (b d s : ℝ) (w : Vertex n → ℝ) :=
  (∀ v, 0 ≤ w v) ∧ w (0,0) ≤ 2*b ∧ w (Fin.last n,Fin.last n) ≤ 2*b ∧
  GoodTilt (1/2) (2*b) w ∧ GoodTilt (1/2) (2*b) (w ∘ mirror) ∧
  GoodTilt (1/2-d) (2*b) w ∧ GoodTilt (1/2+d) (2*b) w ∧
  GoodTilt (1/2-s) (2*b) w ∧ GoodTilt (1/2+s) (2*b) w

lemma strip_data_bound (hn : 0 < n) {b d s : ℝ} (hb : 1 ≤ b) (hb' : b ≤ n)
    (hd : 0 < d) (hd' : d ≤ 1/4) (hs : 0 < s) (hs' : s ≤ 1/4) :
    FailureBound n (StripData b d s) (4*errorRate n b + 6*legRate n b) := by
  have hw : FailureBound n (fun w => ∀ v, 0 ≤ w v) 0 := by
    unfold FailureBound
    simp only [Measure.real,ae_iff.mp (grid_nonneg n),ENNReal.toReal_zero,le_refl]
  have hc (u : Vertex n) : FailureBound n (fun w => w u ≤ 2*b) (2*errorRate n b) := by
    simpa [FailureBound] using site_tail hn hb hb' u
  have hg (a) (ha : 1/4 ≤ a) (ha' : a ≤ 3/4) :
      FailureBound n (GoodTilt a (2*b)) (legRate n b) :=
    bad_tilt ha ha' hn (by linarith) hb' (MeasurePreserving.id _)
  have hr : FailureBound n (fun w => GoodTilt (1/2) (2*b) (w ∘ mirror)) (legRate n b) :=
    bad_tilt (by norm_num) (by norm_num) hn (by linarith) hb' (mirror_preserves n)
  have h := hw.and ((hc (0,0)).and ((hc (Fin.last n,Fin.last n)).and
    ((hg (1/2) (by norm_num) (by norm_num)).and (hr.and
    ((hg (1/2-d) (by linarith) (by linarith)).and
    ((hg (1/2+d) (by linarith) (by linarith)).and
    ((hg (1/2-s) (by linarith) (by linarith)).and
     (hg (1/2+s) (by linarith) (by linarith)))))))))
  exact h.imp (fun _ h => h) (by linarith)

def InStrip (r : ℝ) (w : Vertex n → ℝ) :=
  ∀ k, |((winner w k).1.val : ℝ) - (winner w k).2.val| ≤ r

lemma strip_data_implies {r : ℝ} (hr : 4 ≤ r) (hrn : (n:ℝ) = r^10)
    (h : StripData (r^6) (1/r^2) (1/r) w) : InStrip (9*r^9) w := by
  obtain ⟨hw,h₁,h₂,hg,hrg,h₃,h₄,h₅,h₆⟩ := h
  have hr0 : 0 < r := by linarith
  have hsq : 4 ≤ r^2 := by nlinarith
  have hd : 0 < 1/r^2 := by positivity
  have hd' : 1/r^2 ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hsq
  have hs : 0 < 1/r := by positivity
  have hs' : 1/r ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hr
  have hpow : r^6 ≤ r^8 := pow_le_pow_right₀ (by linarith) (by decide)
  have he₁ : 16*n*(1/r^2)^2/(1-4*(1/r^2)^2) ≤ 32*r^6 := by
    have hden : 1/2 ≤ 1-4*(1/r^2)^2 := by nlinarith
    rw [div_le_iff₀ (by linarith),hrn]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hden (by positivity))
    field_simp
    ring
  have he₂ : (16*n*(1/r^2)^2/(1-4*(1/r^2)^2) + 2*(2*r^6))/(4*(1/r^2)) ≤ 9*r^8 := by
    rw [div_le_iff₀ (by positivity)]
    have he : 9*r^8*(4*(1/r^2)) = 36*r^6 := by field_simp; norm_num
    linarith
  have hl : 4*n-11*r^8 ≤ score w (winner w) := by
    linarith [winning_lower hw hd (by linarith) hg h₃ h₄]
  intro k
  have hl' := strip_bound hw hs (by linarith) hrg h₅ h₆ hl (by positivity) k
  dsimp only at hl'
  have h₇ : 16*(n : ℝ)*(1/r)^2 = 16*r^8 := by rw [hrn];field_simp
  have h₈ : 4*|( (winner w k).1.val : ℝ) - (winner w k).2.val| * (1/r) ≤ 36*r^8 :=
    by linarith [show 0 ≤ r^8 by positivity]
  rw [mul_one_div,div_le_iff₀ hr0] at h₈
  linarith

lemma winner_strip {r : ℝ} (hr : 4 ≤ r) (hrn : (n:ℝ) = r^10) :
    FailureBound n (InStrip (9*r^9)) (4*errorRate n (r^6) + 6*legRate n (r^6)) := by
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hn : 0 < n := by exact_mod_cast (show (0:ℝ) < n by rw [hrn]; positivity)
  exact (strip_data_bound hn (one_le_pow₀ hr1 (n := 6))
    (by rw [hrn]; exact pow_le_pow_right₀ hr1 (by decide))
    (by positivity : 0 < 1/r^2) (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
    (by positivity : 0 < 1/r) (one_div_le_one_div_of_le (by norm_num) hr)).imp
    (fun _ => strip_data_implies hr hrn) le_rfl
open MeasureTheory ProbabilityTheory Filter
open scoped Classical Topology

def rootScale (n : ℕ) := (n : ℝ) ^ (1/10 : ℝ)

lemma rootScale_tendsto : Tendsto rootScale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).comp tendsto_natCast_atTop_atTop

lemma rootScale_pow (n : ℕ) : rootScale n ^ 10 = (n:ℝ) := by
  rw [rootScale,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

lemma scaled_error_tendsto (k : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^k * errorRate n (rootScale n ^ 6)) atTop (𝓝 0) := by
  let x := fun n => rootScale n ^ 2 / 256
  have hx : Tendsto x atTop atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp rootScale_tendsto).atTop_div_const (by norm_num)
  have h : Tendsto (fun n => 256^(5*k) * (x n ^ (5*k) * Real.exp (-(x n)))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (5*k)).comp hx).const_mul
      ((256:ℝ)^(5*k))
  refine h.congr' ?_
  filter_upwards [rootScale_tendsto.eventually (eventually_gt_atTop 0)] with n hn
  have he : errorRate n (rootScale n ^ 6) = Real.exp (-(x n)) := by
    unfold x errorRate
    rw [← rootScale_pow n]
    congr 1
    field_simp
  rw [he,← mul_assoc,← mul_pow]
  have hu : 256 * x n = rootScale n ^ 2 := by unfold x; ring
  rw [hu,← pow_mul,← mul_assoc,show 2*5 = 10 by decide,pow_mul,rootScale_pow]

lemma strip_error_tendsto :
    Tendsto (fun n => 4*errorRate n (rootScale n ^ 6) +
      6*legRate n (rootScale n ^ 6)) atTop (𝓝 0) := by
  have h := (((scaled_error_tendsto 0).const_mul 28).add
    ((scaled_error_tendsto 1).const_mul 48)).add ((scaled_error_tendsto 2).const_mul 24)
  simp only [mul_zero,add_zero] at h
  refine h.congr (fun n => ?_)
  unfold legRate
  ring

lemma winnerStrip :
    Tendsto (fun n => (grid n).real {w | ¬InStrip (9*rootScale n ^ 9) w}) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ strip_error_tendsto
  filter_upwards [rootScale_tendsto.eventually (eventually_ge_atTop 4)] with n hn
  exact winner_strip hn (rootScale_pow n).symm
open Filter MeasureTheory ProbabilityTheory
open scoped Classical Topology

def meso (n : ℕ) := (n : ℝ) ^ (1/100 : ℝ)
def width (n : ℕ) := ⌊meso n ^ 80⌋₊

lemma meso_tendsto : Tendsto meso atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).comp tendsto_natCast_atTop_atTop

lemma meso_pow (n : ℕ) : meso n ^ 10 = rootScale n := by
  unfold meso rootScale
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

lemma meso_hundred (n : ℕ) : meso n ^ 100 = (n:ℝ) := by
  rw [show 100 = 10*10 by decide,pow_mul,meso_pow,rootScale_pow]

variable {n : ℕ}

def retained (j : Fin (2*n)) :=
  meso n ^ 97 ≤ (j.val : ℝ) ∧ meso n ^ 97 ≤ (rearDepth j : ℝ)

def hasRoom (j : Fin (2*n)) (k : ℕ) (e : Edge n) :=
  ∀ b, (2*k ≤ position b e ∧ inChain j (position b e - 2*k)) ∧
    inChain j (position b e + 2*k)

lemma width_strip_bound (hn : 16 ≤ meso n) :
    2*(width n : ℝ) + 9*rootScale n ^ 9 + 2 ≤ meso n ^ 97 := by
  have h : 1 ≤ meso n := by linarith
  have h₁ : (width n:ℝ) ≤ meso n ^ 80 := Nat.floor_le (by unfold meso;positivity)
  have h₂ : meso n ^ 80 ≤ meso n ^ 90 := pow_le_pow_right₀ h (by decide)
  have h₃ : 16 * meso n ^ 90 ≤ meso n ^ 97 := by
    calc
      _ ≤ meso n ^ 91 := by
        rw [show 91 = 90+1 by decide,pow_succ _ 90,mul_comm]
        exact mul_le_mul_of_nonneg_left hn (by exact one_pos.le.trans (one_le_pow₀ h))
      _ ≤ _ := pow_le_pow_right₀ h (by decide)
  rw [← meso_pow,← pow_mul]
  norm_num
  linarith [one_le_pow₀ h (n := 90)]

lemma room_of_retained (hn : 16 ≤ meso n) {j : Fin (2*n)} (hj : retained j)
    {w : Vertex n → ℝ} (hw : InStrip (9*rootScale n ^ 9) w) :
    hasRoom j (width n) (edge j (winner w)) := by
  have h := hw j.castSucc
  have h' := width_strip_bound hn
  have he : (rearDepth j : ℝ) + (j.val : ℝ) + 1 = 2*n := by
    exact_mod_cast (show rearDepth j + j.val + 1 = 2*n by unfold rearDepth;omega)
  apply room_of_strip (edge_mem (winner_mem _) j)
  · simp only [edge]
    exact_mod_cast (show 2*(width n:ℝ) +
      |((winner w j.castSucc).1.val : ℝ) - (winner w j.castSucc).2.val| + 2 ≤ (j.val:ℝ)
      by linarith [hj.1])
  · simp only [edge]
    exact_mod_cast (show 2*(width n:ℝ) +
      |((winner w j.castSucc).1.val : ℝ) - (winner w j.castSucc).2.val| + (j.val:ℝ) + 2 ≤ 2*n
      by linarith [hj.2])

def discarded (n : ℕ) := Finset.univ.filter (fun j : Fin (2*n) => ¬retained j)

lemma discarded_card (n : ℕ) : ((discarded n).card : ℝ) ≤ 2*(meso n ^ 97 + 1) := by
  let m := ⌈meso n ^ 97⌉₊
  let A := Finset.univ.filter (fun j : Fin (2*n) => j.val < m)
  let B := Finset.univ.filter (fun j : Fin (2*n) => rearDepth j < m)
  have hv : meso n ^ 97 ≤ m := Nat.le_ceil _
  have hs : discarded n ⊆ A ∪ B := by
    intro j hj
    by_contra h
    simp only [Finset.mem_union,A,B,Finset.mem_filter,Finset.mem_univ,true_and,
      not_or,not_lt] at h
    exact (Finset.mem_filter.mp hj).2
      ⟨hv.trans (by exact_mod_cast h.1),hv.trans (by exact_mod_cast h.2)⟩
  have ha : A.card ≤ (Finset.range m).card :=
    Finset.card_le_card_of_injOn Fin.val (fun i hi => Finset.mem_range.mpr
      (Finset.mem_filter.mp hi).2) Fin.val_injective.injOn
  have hb : B.card ≤ (Finset.range m).card := by
    apply Finset.card_le_card_of_injOn rearDepth (fun i hi =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    intro i _ j _ h
    unfold rearDepth at h
    omega
  have h : (discarded n).card ≤ 2*m := by
    rw [Finset.card_range] at ha hb
    have he := (Finset.card_le_card hs).trans (Finset.card_union_le A B)
    omega
  have hm : (m:ℝ) < meso n ^ 97 + 1 := Nat.ceil_lt_add_one (by unfold meso;positivity)
  exact le_trans (by exact_mod_cast h : ((discarded n).card : ℝ) ≤ 2*(m:ℝ)) (by linarith)


lemma discarded_fraction :
    Tendsto (fun n => ((discarded n).card : ℝ)/(2*n)) atTop (𝓝 0) := by
  have he : Tendsto (fun n => (2:ℝ)/meso n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop meso_tendsto
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ he
  filter_upwards [meso_tendsto.eventually (eventually_ge_atTop 1)] with n hn
  have hp : 0 < meso n := by linarith
  rw [← meso_hundred n]
  have h : 2*(meso n ^ 97 + 1) ≤ 4*meso n ^ 99 := by
    linarith [one_le_pow₀ hn (n := 97),pow_le_pow_right₀ hn (show 97 ≤ 99 by decide)]
  refine (div_le_div_of_nonneg_right ((discarded_card n).trans h) (by positivity : 0 ≤ 2*meso n ^ 100)).trans
    (le_of_eq ?_)
  field_simp
  ring

def cutRisk (n : ℕ) (A : (j : Fin (2*n)) → Set (CutArrays j)) : ℝ :=
  (∑ j, (cutLaw j).real (A j))/(2*n)

lemma cutRisk_nonneg (A : (j : Fin (2*n)) → Set (CutArrays j)) : 0 ≤ cutRisk n A :=
  div_nonneg (Finset.sum_nonneg fun _ _ => measureReal_nonneg) (by positivity)

lemma cutRisk_le (hn : 0 < n) (A : (j : Fin (2*n)) → Set (CutArrays j))
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ j, retained j → (cutLaw j).real (A j) ≤ c) :
    cutRisk n A ≤ ((discarded n).card:ℝ)/(2*n) + c := by
  have hi (j : Fin (2*n)) : (cutLaw j).real (A j) ≤ (if ¬retained j then (1:ℝ) else 0) + c := by
    split
    next hj => exact le_trans measureReal_le_one (by linarith)
    next hj => simpa using h j (not_not.mp hj)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hi j)
  rw [Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at hs
  unfold cutRisk discarded
  refine (div_le_div_of_nonneg_right hs (by positivity)).trans (le_of_eq ?_)
  rw [add_div,mul_div_cancel_left₀ _ (by positivity)]

lemma cutRisk_vanish (A : ∀ n, (j : Fin (2*n)) → Set (CutArrays j))
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ j, retained j → (cutLaw j).real (A n j) ≤ c n) :
    Tendsto (fun n => cutRisk n (A n)) atTop (𝓝 0) := by
  have ht := discarded_fraction.add hc.abs
  rw [abs_zero,add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => cutRisk_nonneg _) ?_ ht
  filter_upwards [eventually_gt_atTop 0,h] with n hn h'
  exact cutRisk_le hn _ (abs_nonneg _) (fun j hj => (h' j hj).trans (le_abs_self _))

lemma room_probability :
    Tendsto (fun n => cutRisk n (fun j => {z | ¬hasRoom j (width n) (picked j z)}))
      atTop (𝓝 0) := by
  apply cutRisk_vanish _ winnerStrip
  filter_upwards [meso_tendsto.eventually (eventually_ge_atTop 16)] with n hn
  intro j hj
  let s := {w : Vertex n → ℝ | ¬ InStrip (9*rootScale n ^ 9) w}
  have sub : {z | ¬hasRoom j (width n) (picked j z)} ⊆ assemble j ⁻¹' s :=
    fun z hz h => hz (room_of_retained hn hj h)
  exact (measureReal_mono sub).trans (ENNReal.toReal_mono (measure_ne_top _ _)
    ((assemble_preserves j).measure_preimage_le s))
open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical Topology

variable {d n : ℕ}

def indexRun (p : Vertex d) : Finset (Fin d) :=
  Finset.univ.filter fun i => p.1.val ≤ i.val ∧ i.val < p.2.val

def tiltSize (n : ℕ) := 1 / meso n ^ 5

def RunsGood (a b R : ℝ) (w : Vertex d → ℝ) :=
  ∀ p : Vertex d, ((indexRun p).card : ℝ) ≤ 2*R → StairGood a b (indexRun p) w

lemma runs_bound {a b R : ℝ} (ha : 1/4 ≤ a) (ha' : a ≤ 3/4) (hR : 0 < R)
    (hb : 0 ≤ b) (hb' : b ≤ R) :
    FailureBound d (RunsGood a b R) (((d:ℝ)+1)^2 * (4*Real.exp (-(b^2/R)/256))) := by
  let bad (p : Vertex d) := {w : Vertex d → ℝ |
    ((indexRun p).card : ℝ) ≤ 2*R ∧ ¬ StairGood a b (indexRun p) w}
  have hp (p : Vertex d) : (grid d).real (bad p) ≤ 4*Real.exp (-(b^2/R)/256) := by
    by_cases h : ((indexRun p).card : ℝ) ≤ 2*R
    · refine (measureReal_mono ?_).trans (staircase_tails ha ha' hR hb hb' (indexRun p) h)
      intro w hw
      have hh := hw.2
      unfold StairGood at hh
      push Not at hh
      exact or_iff_not_imp_left.mpr fun hl => (hh (not_le.mp hl).le).le
    · have he : bad p = ∅ := eq_empty_of_forall_notMem (fun _ hw => h hw.1)
      rw [he,measureReal_empty]
      positivity
  have sub : {w | ¬RunsGood a b R w} ⊆ ⋃ p ∈ Finset.univ, bad p := by
    intro w hw
    obtain ⟨p,h⟩ := not_forall.mp hw
    exact mem_iUnion₂.mpr ⟨p,Finset.mem_univ _,not_imp.mp h⟩
  refine (measureReal_mono sub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun p _ => hp p).trans ?_))
  simp [Vertex,sq]

def slopeData (n : ℕ) (w : Vertex d → ℝ) :=
  (∀ z, 0 ≤ w z) ∧ GoodTilt (1/2) (2*rootScale d ^ 6) w ∧
  GoodTilt (1/2-tiltSize n) (2*rootScale d ^ 6) w ∧
  GoodTilt (1/2+tiltSize n) (2*rootScale d ^ 6) w ∧
  RunsGood (1/2-tiltSize n) (rootScale d ^ 6) d w ∧
  RunsGood (1/2+tiltSize n) (rootScale d ^ 6) d w ∧
  RunsGood (1/2-tiltSize n) (meso n ^ 2) (meso n ^ 3) w ∧
  RunsGood (1/2+tiltSize n) (meso n ^ 2) (meso n ^ 3) w

lemma tilt_small (hn : 16 ≤ meso n) :
    0 < tiltSize n ∧ tiltSize n ≤ 1/4 := by
  have hh : 1 ≤ meso n := by linarith
  have h : 4 ≤ meso n ^ 5 :=
    le_trans (show 4 ≤ meso n ^ 1 by simpa using (show 4 ≤ meso n by linarith))
      (pow_le_pow_right₀ hh (by decide))
  exact ⟨one_div_pos.mpr (by linarith),one_div_le_one_div_of_le (by norm_num) h⟩

def slopeRate (n : ℕ) := ((2*(n:ℝ)+1)^2) * (28 * Real.exp (-(meso n)/256))

lemma slope_data_bound (hn : 16 ≤ meso n) (hd : meso n ^ 97 ≤ (d:ℝ)) (hd' : d ≤ 2*n) :
    FailureBound d (slopeData n) (slopeRate n) := by
  obtain ⟨ht,ht'⟩ := tilt_small hn
  have hh : 1 ≤ meso n := by linarith
  have h1 : 1 ≤ (d:ℝ) := (one_le_pow₀ hh).trans hd
  have hd0 : 0 < d := by exact_mod_cast (show (0:ℝ) < d by linarith)
  have hr : 1 ≤ rootScale d := Real.one_le_rpow h1 (by norm_num)
  have hr' : rootScale d ^ 6 ≤ (d : ℝ) :=
    (pow_le_pow_right₀ hr (show 6 ≤ 10 by decide)).trans_eq (rootScale_pow d)
  have hw : FailureBound d (fun w => ∀ v, 0 ≤ w v) 0 := by
    unfold FailureBound
    simp only [Measure.real,ae_iff.mp (grid_nonneg d),ENNReal.toReal_zero,le_refl]
  have hA (a) (ha : 1/4 ≤ a) (ha' : a ≤ 3/4) :
      FailureBound d (GoodTilt a (2*rootScale d ^ 6)) (legRate d (rootScale d ^ 6)) :=
    bad_tilt ha ha' hd0 (by positivity) hr' (MeasurePreserving.id _)
  have hB (a) (ha : 1/4 ≤ a) (ha' : a ≤ 3/4) :
      FailureBound d (RunsGood a (rootScale d ^ 6) d) (legRate d (rootScale d ^ 6)) :=
    runs_bound ha ha' (by positivity) (by positivity) hr'
  let c := ((d:ℝ)+1)^2 * (4*Real.exp (-(meso n)/256))
  have hC (a) (ha : 1/4 ≤ a) (ha' : a ≤ 3/4) :
      FailureBound d (RunsGood a (meso n ^ 2) (meso n ^ 3)) c := by
    have he : (meso n ^ 2)^2 / meso n ^ 3 = meso n := by
      have hp : 0 < meso n := by linarith
      field_simp
    have hb := runs_bound (d := d) ha ha' (R := meso n ^ 3) (b := meso n ^ 2)
      (by positivity) (by positivity) (pow_le_pow_right₀ hh (by decide))
    rw [he] at hb
    exact hb
  have hr₂ : meso n ≤ rootScale d ^ 2 := by
    by_contra! h
    have h' := pow_lt_pow_left₀ h (sq_nonneg _) (by decide : 5 ≠ 0)
    rw [← pow_mul,show 2*5 = 10 by decide,rootScale_pow] at h'
    exact not_lt.mpr ((pow_le_pow_right₀ hh (show 5 ≤ 97 by decide)).trans hd) h'
  have hcost : legRate d (rootScale d ^ 6) ≤ c := by
    have he : (rootScale d ^ 6)^2 / (d:ℝ) = rootScale d ^ 2 := by
      rw [← rootScale_pow d];field_simp
    unfold legRate errorRate c
    rw [he]
    gcongr
  have hp := hw.and ((hA (1/2) (by norm_num) (by norm_num)).and
    ((hA (1/2-tiltSize n) (by linarith) (by linarith)).and
    ((hA (1/2+tiltSize n) (by linarith) (by linarith)).and
    ((hB (1/2-tiltSize n) (by linarith) (by linarith)).and
    ((hB (1/2+tiltSize n) (by linarith) (by linarith)).and
    ((hC (1/2-tiltSize n) (by linarith) (by linarith)).and
      (hC (1/2+tiltSize n) (by linarith) (by linarith))))))))
  refine hp.imp (fun _ h => h) (le_trans (b := 7*c) (by linarith) ?_)
  unfold c slopeRate
  calc
    _ = ((d:ℝ)+1)^2 * (28*Real.exp (-(meso n)/256)) := by ring
    _ ≤ _ := by gcongr;exact_mod_cast hd'

lemma slope_rate_tendsto : Tendsto slopeRate atTop (𝓝 0) := by
  let x := fun n => meso n / 256
  have hx : Tendsto x atTop atTop := meso_tendsto.atTop_div_const (by norm_num)
  have h (k : ℕ) : Tendsto (fun n : ℕ => (n:ℝ)^k * Real.exp (-(meso n)/256)) atTop (𝓝 0) := by
    have h' : Tendsto (fun n => 256^(100*k) * (x n ^ (100*k) * Real.exp (-(x n)))) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (100*k)).comp hx).const_mul
        ((256:ℝ)^(100*k))
    refine h'.congr (fun n => ?_)
    have he : 256 * x n = meso n := by unfold x;ring
    rw [← mul_assoc,← mul_pow,he,pow_mul,meso_hundred,neg_div]
  have ht := (((h 2).const_mul 112).add ((h 1).const_mul 112)).add ((h 0).const_mul 28)
  simp only [mul_zero,add_zero] at ht
  refine ht.congr fun n => ?_
  unfold slopeRate
  ring

lemma slope_probability :
    Tendsto (fun n => cutRisk n (fun _j => {z | ¬(slopeData n z.1 ∧ slopeData n z.2)}))
      atTop (𝓝 0) := by
  have ht := slope_rate_tendsto.add slope_rate_tendsto
  rw [add_zero] at ht
  apply cutRisk_vanish _ ht
  filter_upwards [meso_tendsto.eventually (eventually_ge_atTop 16)] with n hn
  intro j hj
  have h₁ := slope_data_bound hn hj.1 (Nat.le_of_lt j.isLt)
  have h₂ := slope_data_bound hn hj.2 (show rearDepth j ≤ 2*n from Nat.sub_le _ _)
  have hf : MeasurePreserving Prod.fst (cutLaw j) (grid j.val) := measurePreserving_fst
  have hg : MeasurePreserving Prod.snd (cutLaw j) (grid (rearDepth j)) := measurePreserving_snd
  let A := {x : Vertex j.val → ℝ | ¬slopeData n x}
  let B := {x : Vertex (rearDepth j) → ℝ | ¬slopeData n x}
  have he : {z : CutArrays j | ¬(slopeData n z.1 ∧ slopeData n z.2)} =
      Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B := by ext; simp [A,B,imp_iff_not_or]
  rw [he]
  exact (measureReal_union_le _ _).trans (add_le_add
    ((ENNReal.toReal_mono (measure_ne_top _ _) (hf.measure_preimage_le A)).trans h₁)
    ((ENNReal.toReal_mono (measure_ne_top _ _) (hg.measure_preimage_le B)).trans h₂))

lemma rootScale_le {d n : ℕ} (hd' : d ≤ 2*n) :
    rootScale d ^ 6 ≤ 2 * meso n ^ 60 := by
  have hh : 0 ≤ meso n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hr : 0 ≤ rootScale d := Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_contra! h
  have hpow := pow_lt_pow_left₀ h (by positivity) (by decide : 10 ≠ 0)
  rw [mul_pow,← pow_mul (meso n) 60 10,← pow_mul (rootScale d) 6 10,
    show 6*10=10*6 by decide,pow_mul (rootScale d) 10 6,rootScale_pow,
    show 60*10=100*6 by decide,pow_mul (meso n) 100 6,meso_hundred] at hpow
  have hu := pow_le_pow_left₀ (Nat.cast_nonneg d)
    (show (d:ℝ) ≤ 2*n by exact_mod_cast hd') 6
  rw [mul_pow] at hu
  linarith [show (0:ℝ) ≤ (n:ℝ)^6 by positivity]

lemma near_beats (hn : 16 ≤ meso n) (hd : meso n ^ 97 ≤ (d:ℝ)) (hd' : d ≤ 2*n)
    {w : Vertex d → ℝ} (hw : slopeData n w) (z : Vertex d)
    (hz : d ≤ level z + 1)
    (hx : |(z.1.val:ℝ) - z.2.val| ≤ 12 * meso n ^ 90) :
    Beats (1/2-tiltSize n) (1/2+tiltSize n) w z := by
  have hp : 0 < meso n := by linarith
  have h₁ : 1 ≤ meso n := by linarith
  have h₂ : meso n ^ 97 ≤ (level z:ℝ) + 1 := hd.trans (by exact_mod_cast hz)
  have h₃ : 16*meso n ^ 95 ≤ meso n ^ 97 := by
    rw [show 97 = 2+95 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have h₄ := pow_le_pow_right₀ h₁ (show 70 ≤ 95 by decide)
  have h₅ : 4*(rootScale d ^ 6) * (meso n ^ 5)^2 ≤ 8 * meso n ^ 70 := by
    calc
      _ ≤ 4 * (2*meso n ^ 60) * (meso n ^ 5)^2 := by gcongr; exact rootScale_le hd'
      _ = _ := by ring
  have h₆ : 4*|(z.1.val:ℝ)-z.2.val| * meso n ^ 5 ≤ 48 * meso n ^ 95 := by
    calc
      _ ≤ 4*(12 * meso n ^ 90)*meso n ^ 5 := by gcongr
      _ = _ := by ring
  have hlt : 2*(2*rootScale d ^ 6) <
      8*(level z:ℝ)*tiltSize n ^ 2 - 4*|(z.1.val:ℝ)-z.2.val| * tiltSize n := by
    unfold tiltSize
    field_simp
    linarith [one_le_pow₀ h₁ (n := 95)]
  obtain ⟨ht,ht'⟩ := tilt_small hn
  constructor
  · rw [sub_eq_add_neg]
    have h := hw.2.2.1
    rw [sub_eq_add_neg] at h
    exact tilted_wins (by rw [abs_neg,abs_of_pos ht];linarith) h hw.2.1 _
      (by rwa [abs_neg,abs_of_pos ht,neg_sq])
  · exact tilted_wins (by rw [abs_of_pos ht];linarith) hw.2.2.2.1 hw.2.1 _
      (by rwa [abs_of_pos ht])

def centeredRun (n : ℕ) (A : Finset (Fin d)) :=
  ∀ i ∈ A, |(i.val:ℝ) - i.rev.val| ≤ 11 * meso n ^ 90

def slopeTest (n : ℕ) (b : ℝ) (A : Finset (Fin d)) (w : Vertex d → ℝ) :=
    |(∑ i ∈ A, horizontal (passage w) i i.rev.castSucc) - 2*A.card| ≤
      8*A.card*tiltSize n + b ∧
    |(∑ i ∈ A, vertical (passage w) i.rev.castSucc i) - 2*A.card| ≤
      8*A.card*tiltSize n + b

lemma run_comparison (hn : 16 ≤ meso n) (hd : meso n ^ 97 ≤ (d:ℝ)) (hd' : d ≤ 2*n)
    {w : Vertex d → ℝ} (hw : slopeData n w) {A : Finset (Fin d)} (hA : centeredRun n A)
    {b : ℝ} (hm : StairGood (1/2-tiltSize n) b A w) (hp : StairGood (1/2+tiltSize n) b A w) :
    slopeTest n b A w := by
  obtain ⟨ht,ht'⟩ := tilt_small hn
  apply staircase_slopes ht.le ht' hw.1 A hm hp
  intro i hi
  have hx := abs_le.mp (hA i hi)
  have hp' := one_le_pow₀ (n := 90) (show 1 ≤ meso n by linarith)
  refine ⟨?_,?_,?_,?_⟩ <;> apply near_beats hn hd hd' hw
  all_goals first
    | simp only [level,Fin.val_succ,Fin.val_castSucc,Fin.val_rev];omega
    | simp only [Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one,abs_le]
      constructor <;> linarith

def rootRegular (n : ℕ) (w : Vertex d → ℝ) :=
  ∀ p : Vertex d, centeredRun n (indexRun p) →
    slopeTest n (2*meso n ^ 60) (indexRun p) w ∧
    (((indexRun p).card:ℝ) ≤ 2*meso n ^ 3 → slopeTest n (meso n ^ 2) (indexRun p) w)

lemma regular_of_data (hn : 16 ≤ meso n) (hd : meso n ^ 97 ≤ (d:ℝ)) (hd' : d ≤ 2*n)
    {w : Vertex d → ℝ} (hw : slopeData n w) : rootRegular n w := by
  intro p hp
  have hle : ((indexRun p).card:ℝ) ≤ 2*d := by
    have hc := Finset.card_le_univ (indexRun p)
    rw [Fintype.card_fin] at hc
    exact_mod_cast (show (indexRun p).card ≤ 2*d by omega)
  have hm := hw.2.2.2.2
  constructor
  · have h := run_comparison hn hd hd' hw hp (hm.1 p hle) (hm.2.1 p hle)
    exact ⟨h.1.trans (by gcongr;exact rootScale_le hd'),h.2.trans (by gcongr;exact rootScale_le hd')⟩
  · intro h
    exact run_comparison hn hd hd' hw hp (hm.2.2.1 p h) (hm.2.2.2 p h)

lemma cutRisk_subadd {A B C : (j : Fin (2*n)) → Set (CutArrays j)}
    (h : ∀ j, A j ⊆ B j ∪ C j) :
    cutRisk n A ≤ cutRisk n B + cutRisk n C := by
  unfold cutRisk
  rw [← add_div,← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ =>
    (measureReal_mono (h j)).trans (measureReal_union_le _ _)) (by positivity)

def rootGood (j : Fin (2*n)) (z : CutArrays j) :=
  retained j ∧ InStrip (9*rootScale n ^ 9) (assemble j z) ∧
  hasRoom j (width n) (picked j z) ∧ rootRegular n z.1 ∧ rootRegular n z.2

lemma rootSlopes :
    Tendsto (fun n => cutRisk n (fun j => {z | ¬rootGood j z})) atTop (𝓝 0) := by
  have hstrip : Tendsto (fun n => cutRisk n (fun j => {z | ¬(retained j ∧
      InStrip (9*rootScale n ^ 9) (assemble j z))})) atTop (𝓝 0) := by
    apply cutRisk_vanish _ winnerStrip
    apply Eventually.of_forall
    intro n j hj
    let s := {w : Vertex n → ℝ | ¬InStrip (9*rootScale n ^ 9) w}
    have hsub : {z | ¬(retained j ∧ InStrip (9*rootScale n ^ 9) (assemble j z))} ⊆
        assemble j ⁻¹' s := fun z hz hw => hz ⟨hj,hw⟩
    exact (measureReal_mono hsub).trans (ENNReal.toReal_mono (measure_ne_top _ _)
      ((assemble_preserves j).measure_preimage_le s))
  have ht := hstrip.add slope_probability
  rw [add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => cutRisk_nonneg _) ?_ ht
  filter_upwards [meso_tendsto.eventually (eventually_ge_atTop 16)] with n hn
  apply cutRisk_subadd
  intro j z hz
  refine or_iff_not_imp_left.mpr fun h h' => ?_
  have he : retained j ∧ InStrip (9*rootScale n ^ 9) (assemble j z) := not_not.mp h
  exact hz ⟨he.1,he.2,room_of_retained hn he.1 he.2,regular_of_data hn he.1.1 j.isLt.le h'.1,
    regular_of_data hn he.1.2 (Nat.sub_le _ _) h'.2⟩
open MeasureTheory
open scoped Classical ENNReal

variable {ι : Type} [Fintype ι]

lemma diagonal_map (c : ι → ℝ) (hc : ∀ i, 0 < c i) :
    (volume : Measure (ι → ℝ)).map (fun x i => c i * x i) =
      (ENNReal.ofReal (∏ i, c i))⁻¹ • volume := by
  have hi (i) : (volume : Measure ℝ).map (fun x => c i*x) =
      (ENNReal.ofReal (c i))⁻¹ • volume := by
    simpa [smul_eq_mul,abs_of_pos (inv_pos.mpr (hc i)),ENNReal.ofReal_inv_of_pos (hc i)]
      using Measure.map_addHaar_smul (volume : Measure ℝ) (hc i).ne'
  have hm (i) : SigmaFinite ((volume : Measure ℝ).map (fun x => c i*x)) := by
    rw [hi]
    have : Fact ((ENNReal.ofReal (c i))⁻¹ ≠ ⊤) :=
      ⟨ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (hc i)).ne'⟩
    rw [← ENNReal.coe_toNNReal this.out]
    change SigmaFinite (((ENNReal.ofReal (c i))⁻¹).toNNReal • (volume : Measure ℝ))
    infer_instance
  rw [volume_pi,Measure.pi_map_pi (f := fun i x => c i*x)
    (fun _ => (measurable_const.mul measurable_id).aemeasurable)]
  apply Measure.pi_eq
  intro s _
  rw [Measure.smul_apply,smul_eq_mul,Measure.pi_pi]
  simp_rw [hi,Measure.smul_apply,smul_eq_mul]
  rw [Finset.prod_mul_distrib,ENNReal.ofReal_prod_of_nonneg (fun i _ => (hc i).le)]
  congr 1
  symm
  apply ENNReal.eq_inv_of_mul_eq_one_left
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ =>
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (hc i)).ne' ENNReal.ofReal_ne_top

lemma triangular_change (r : ι → ℕ) (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (F : (ι → ℝ) → (ι → ℝ)) (hF : Measurable F)
    (h : ∀ i u v, (∀ j, r j < r i → u j = v j) → F u i - F v i = c i * (u i - v i))
    (f : (ι → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂volume) =
      ENNReal.ofReal (∏ i, c i) * ∫⁻ x, f (F x) ∂volume := by
  let b := fun i u => F u i / c i - u i
  let g := fun i u (t : ℝ) => b i u + t
  have he (i u v) (huv : ∀ j, r j < r i → u j = v j) : g i u = g i v := by
    have hb : b i u = b i v := by
      have hp := hc i
      unfold b
      have h' := h i u v huv
      field_simp
      linarith
    funext x; simp only [g,hb]
  have hg := (triangular_volume r g (fun i => by unfold g b; fun_prop)
    (fun i u => measurePreserving_add_left volume (b i u))
    (fun i u => (Equiv.addLeft (b i u)).bijective) he).1
  let D := fun (x : ι → ℝ) i => c i*x i
  have hD : Measurable D := by unfold D; fun_prop
  have hcomp (x : ι → ℝ) : F x = D (fun i => g i x (x i)) := by
    funext i
    simp only [D,g,b,sub_add_cancel,mul_div_cancel₀ _ (hc i).ne']
  have hp := Finset.prod_pos (s := Finset.univ) (fun i _ => hc i)
  have heq : (∫⁻ x, f (F x) ∂volume) =
      (ENNReal.ofReal (∏ i, c i))⁻¹ * ∫⁻ x, f x ∂volume := by
    calc
      _ = ∫⁻ x, f (D x) ∂volume := by
        simp_rw [hcomp]
        exact hg.lintegral_comp (hf.comp hD)
      _ = _ := by
        rw [← lintegral_map hf hD]
        unfold D
        rw [diagonal_map c hc,lintegral_smul_measure,smul_eq_mul]
  rw [heq,ENNReal.mul_inv_cancel_left (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top]
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

variable {d : ℕ}

def lip (b : Bool) (i : Fin d) : Vertex d :=
  rotate b (i.castSucc,i.rev.castSucc)

def inward (b : Bool) (i : Fin d) : Vertex d :=
  rotate b (i.succ,i.rev.castSucc)

def outward (b : Bool) (i : Fin d) : Vertex d :=
  rotate b (i.castSucc,i.rev.succ)

lemma lip_level (b : Bool) (i : Fin d) : level (lip b i) + 1 = d := by
  rw [lip,rotate_level]; simp only [level,Fin.val_rev,Fin.val_castSucc];omega

lemma inward_level (b : Bool) (i : Fin d) : level (inward b i) = d := by
  rw [inward,rotate_level];simp only [level,Fin.val_rev,Fin.val_castSucc,Fin.val_succ];omega

lemma outward_level (b : Bool) (i : Fin d) : level (outward b i) = d := by
  rw [outward,rotate_level];simp only [level,Fin.val_rev,Fin.val_castSucc,Fin.val_succ];omega

lemma lip_step (b : Bool) (i : Fin d) :
    IsStep (lip b i) (inward b i) ∧ IsStep (lip b i) (outward b i) :=
  ⟨rotate_step b (Or.inl ⟨rfl,rfl⟩),rotate_step b (Or.inr ⟨rfl,rfl⟩)⟩

def marked (a L K : ℕ) (i : Fin d) := i.val + L < a ∧ a < i.val + K

def sector (a L K i : ℕ) (d : ℕ) :=
  Finset.univ.filter fun j : Fin d => i ≤ j.val ∧ marked a L K j

def fall (b : Bool) (D : Vertex d → ℝ) (i : Fin d) := D (inward b i) - D (lip b i)

def rise (b : Bool) (a L K : ℕ) (c θ : ℝ) (D : Vertex d → ℝ) (i : ℕ) :=
  if i < a ∧ a < i+K then c - θ * ∑ j ∈ sector a L K i d, fall b D j else 0

def addSide (b : Bool) (a L K : ℕ) (c θ : ℝ) (D : Vertex d → ℝ) (z : Vertex d) :=
  D z + if level z = d ∨ level z + 1 = d then
    rise b a L K c θ D (rotate b z).1.val else 0

def sideRank (b : Bool) (z : Vertex d) :=
  2 * (d - (rotate b z).1.val) + if level z = d then 1 else 0

def boosted (b : Bool) (a L K : ℕ) (z : Vertex d) :=
  level z + 1 = d ∧ (rotate b z).1.val + L < a ∧ a < (rotate b z).1.val + K

lemma lip_eq (b : Bool) {z : Vertex d} {i : Fin d}
    (h : level z + 1 = d) (he : (rotate b z).1.val = i.val) : lip b i = z := by
  have hh := rotate_level b z
  have ht : (i.castSucc,i.rev.castSucc) = rotate b z := by
    unfold level at *
    apply Prod.ext <;> apply Fin.ext <;> simp only [Fin.val_castSucc,Fin.val_rev] <;> omega
  rw [lip,ht,rotate_twice]

lemma addSide_measurable (b : Bool) (a L K : ℕ) (c θ : ℝ) :
    Measurable (addSide (d := d) b a L K c θ) := by
  apply Measurable.of_eval
  intro z
  unfold addSide rise fall
  split_ifs <;> fun_prop

lemma side_diagonal (b : Bool) (a L K : ℕ) (c θ : ℝ)
    (z : Vertex d) (D E : Vertex d → ℝ)
    (h : ∀ y, sideRank b y < sideRank b z → D y = E y) :
    addSide b a L K c θ D z - addSide b a L K c θ E z =
      (if boosted b a L K z then 1+θ else 1) * (D z - E z) := by
  let i := (rotate b z).1.val
  let s := sector a L K i d
  have h₁ (j : Fin d) (hj : j ∈ s) : D (inward b j) = E (inward b j) := by
    have hi : (rotate b z).1.val ≤ j.val := (Finset.mem_filter.mp hj).2.1
    apply h
    rw [sideRank,sideRank,inward_level,inward,rotate_twice]
    simp only [Fin.val_succ,ite_true]
    split <;> omega
  have h₂ (j : Fin d) (hj : j ∈ s) (hz : level z = d ∨ level z+1 = d) (hne : lip b j ≠ z) : D (lip b j) = E (lip b j) := by
    have hi : (rotate b z).1.val ≤ j.val := (Finset.mem_filter.mp hj).2.1
    have hl := lip_level b j
    have he : level z + 1 = d → (rotate b z).1.val ≠ j.val := fun hv hh => hne (lip_eq b hv hh)
    apply h
    rw [sideRank,sideRank,ite_eq_right (show level (lip b j) ≠ d by omega),lip,rotate_twice]
    simp only [Fin.val_castSucc]
    split <;> omega
  unfold addSide
  by_cases hz : level z = d ∨ level z+1 = d
  · simp only [ite_eq_left hz]
    unfold rise
    by_cases hb : boosted b a L K z
    · obtain ⟨hv,hm,hn⟩ := hb
      let j : Fin d := ⟨i, by unfold i;have hrot := rotate_level b z;unfold level at *;omega⟩
      have hj : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl,hm,hn⟩
      have he : lip b j = z := lip_eq b hv rfl
      have hsum : (∑ t ∈ s, fall b D t) - (∑ t ∈ s, fall b E t) = E z - D z := by
        rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem j hj]
        · unfold fall;rw [h₁ j hj,he];ring
        · intro t ht hne
          have hne' : lip b t ≠ z := by
            intro ht'
            apply hne
            rw [← he] at ht'
            have h' := congrArg (rotate b) ht'
            simpa [lip,rotate_twice] using h'
          unfold fall;rw [h₁ t ht,h₂ t ht hz hne',sub_self]
      have hu : (rotate b z).1.val < a ∧ a < (rotate b z).1.val+K := ⟨by omega,hn⟩
      rw [ite_eq_left hu,ite_eq_left hu,ite_eq_left (show boosted b a L K z from ⟨hv,hm,hn⟩)]
      unfold s i at hsum
      linarith [congrArg (fun t => θ*t) hsum]
    · rw [ite_eq_right hb]
      have he : (∑ t ∈ s, fall b D t) = ∑ t ∈ s, fall b E t := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have hne : lip b t ≠ z := by
          intro e
          subst z
          apply hb
          refine ⟨lip_level b t,?_⟩
          simpa only [lip,rotate_twice,Fin.val_castSucc,marked] using (Finset.mem_filter.mp ht).2.2
        unfold fall;rw [h₁ t ht,h₂ t ht hz hne]
      unfold s i at he
      rw [he];ring
  · have hb : ¬boosted b a L K z := fun h => hz (Or.inr h.1)
    simp [hz,hb]

lemma lip_injective (b : Bool) : Function.Injective (lip (d := d) b) := by
  intro i j h
  have he := congrArg (rotate b) h
  simp only [lip,rotate_twice,Prod.mk.injEq] at he
  exact Fin.castSucc_injective _ he.1

lemma sector_card {a L K : ℕ} (ha : a ≤ d) (hk : K ≤ a) :
    (sector a L K 0 d).card = K - 1 - L := by
  let s := Finset.Ico (a+1-K) (a-L)
  have h : (sector a L K 0 d).card = s.card := by
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      have he := (Finset.mem_filter.mp hi).2.2
      unfold marked at he
      exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
    · intro i _ j _ h
      exact Fin.ext h
    · intro j hj
      have h' := Finset.mem_Ico.mp hj
      refine ⟨⟨j,by omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.zero_le _,?_,?_⟩,rfl⟩ <;> dsimp <;> omega
  rw [h,Nat.card_Ico]
  omega

lemma boosted_count (b : Bool) {a L K : ℕ} (ha : a ≤ d) (hk : K ≤ a) :
    (Finset.univ.filter (boosted (d := d) b a L K)).card = K - 1 - L := by
  have he : Finset.univ.filter (boosted (d := d) b a L K) =
      (sector a L K 0 d).image (lip b) := by
    ext z
    rw [Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨_,hz,h₁,h₂⟩
      have he := rotate_level b z
      let i : Fin d := ⟨(rotate b z).1.val,by unfold level at *;omega⟩
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.zero_le _,h₁,h₂⟩,lip_eq b hz rfl⟩
    · rintro ⟨i,hi,rfl⟩
      refine ⟨Finset.mem_univ _,lip_level b i,?_⟩
      simpa only [lip,rotate_twice,Fin.val_castSucc,marked] using (Finset.mem_filter.mp hi).2.2
  rw [he,Finset.card_image_of_injective _ (lip_injective b),sector_card ha hk]

lemma side_change (b : Bool) {a L K : ℕ} (ha : a ≤ d) (hk : K ≤ a)
    (c : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (f : (Vertex d → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ D, f D ∂volume) = ENNReal.ofReal ((1+θ)^(K-1-L)) *
      ∫⁻ D, f (addSide b a L K c θ D) ∂volume := by
  have hp (z : Vertex d) : 0 < (if boosted b a L K z then 1+θ else 1) := by
    split <;> linarith
  have h := triangular_change (sideRank b) _ hp _ (addSide_measurable b a L K c θ)
    (side_diagonal b a L K c θ) f hf
  rwa [← Finset.prod_filter,Finset.prod_const,boosted_count b ha hk] at h
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
variable {d : ℕ}

lemma outward_injective (b : Bool) : Function.Injective (outward (d := d) b) := by
  intro i j h
  have he := congrArg (rotate b) h
  simp only [outward,rotate_twice,Prod.mk.injEq] at he
  exact Fin.castSucc_injective _ he.1

lemma outward_eq (b : Bool) {z : Vertex d} {i : Fin d}
    (h : level z = d) (he : (rotate b z).1.val = i.val) : outward b i = z := by
  have hh := rotate_level b z
  have ht : (i.castSucc,i.rev.succ) = rotate b z := by
    unfold level at *
    apply Prod.ext <;> apply Fin.ext <;>
      simp only [Fin.val_castSucc,Fin.val_succ,Fin.val_rev] <;> omega
  rw [outward,ht,rotate_twice]

lemma side_energy (b : Bool) {a : ℕ} (ha : a ≤ d) (L K : ℕ) (c θ : ℝ)
    (D : Vertex d → ℝ) :
    dualEnergy (addSide b a L K c θ D) = dualEnergy D := by
  let r := rise b a L K c θ D
  let f := fun z : Vertex d => if level z = d then r (rotate b z).1.val else 0
  let g := fun z : Vertex d => if level z + 1 = d then r (rotate b z).1.val else 0
  have hf : ∑ i : Fin d, r i.val = ∑ z, f z := by
    apply Fintype.sum_of_injective _ (outward_injective b)
    · intro z hz
      unfold f
      split
      next h =>
        by_cases hi : (rotate b z).1.val < d
        · exact (hz ⟨⟨_,hi⟩,outward_eq b h rfl⟩).elim
        · exact ite_eq_right (fun hx => hi (hx.1.trans_le ha))
      · rfl
    · intro i
      unfold f
      rw [ite_eq_left (outward_level b i),outward,rotate_twice]
      rfl
  have hg : ∑ i : Fin d, r i.val = ∑ z, g z := by
    apply Fintype.sum_of_injective _ (lip_injective b)
    · intro z hz
      unfold g
      split
      next h =>
        have he := rotate_level b z
        have hi : (rotate b z).1.val < d := by unfold level at *;omega
        exact (hz ⟨⟨_,hi⟩,lip_eq b h rfl⟩).elim
      · rfl
    · intro i
      unfold g
      rw [ite_eq_left (lip_level b i),lip,rotate_twice]
      rfl
  have he (z) : addSide b a L K c θ D z = D z + f z + g z := by
    unfold addSide f g r
    split_ifs <;> first | omega | ring
  have hv : valleySum (addSide b a L K c θ D) = valleySum D + ∑ z, g z := by
    unfold valleySum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    unfold addSide g r
    split_ifs <;> first | omega | ring
  unfold dualEnergy
  simp only [hv,he,Finset.sum_add_distrib]
  linarith

def raiseCenter (p : Vertex d) (c : ℝ) (D : Vertex d → ℝ) : Vertex d → ℝ :=
  (fun v => if v = p then c else 0) + D

def liftPeak (p : Vertex d) (L K : ℕ) (c θ : ℝ) (D : Vertex d → ℝ) :=
  raiseCenter p c (addSide true p.2.val L K c θ (addSide false p.1.val L K c θ D))

lemma center_energy {p : Vertex d} (hp : level p = d) (c : ℝ) (D : Vertex d → ℝ) :
    dualEnergy (raiseCenter p c D) = dualEnergy D + c := by
  have he : valleySum (raiseCenter p c D) = valleySum D := by
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : z = p
    · simp [h,hp]
    · simp [raiseCenter,h]
  rw [dualEnergy,he,dualEnergy]
  simp only [raiseCenter,Pi.add_apply,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  ring

lemma lift_energy {p : Vertex d} (hp : level p = d) (L K : ℕ) (c θ : ℝ) (D : Vertex d → ℝ) :
    dualEnergy (liftPeak p L K c θ D) = dualEnergy D + c := by
  rw [liftPeak,center_energy hp,side_energy _ (Nat.le_of_lt_succ p.2.isLt),
    side_energy _ (Nat.le_of_lt_succ p.1.isLt)]

lemma lift_change (p : Vertex d) (L K : ℕ) (hx : K ≤ p.1.val) (hy : K ≤ p.2.val)
    (c : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (f : (Vertex d → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ D, f D ∂volume) = ENNReal.ofReal ((1+θ)^(2*(K-1-L))) *
      ∫⁻ D, f (liftPeak p L K c θ D) ∂volume := by
  have he : (∫⁻ D, f D ∂volume) = ∫⁻ D, f (raiseCenter p c D) ∂volume :=
    (lintegral_add_left_eq_self f (fun v => if v = p then c else 0)).symm
  have hc : Measurable (fun D => f (raiseCenter p c D)) :=
    hf.comp (measurable_const.add measurable_id)
  have hc' : Measurable (fun D => f (raiseCenter p c (addSide true p.2.val L K c θ D))) :=
    hc.comp (addSide_measurable _ _ _ _ _ _)
  rw [he,side_change true (Nat.le_of_lt_succ p.2.isLt) hy c hθ _ hc,
    side_change false (Nat.le_of_lt_succ p.1.isLt) hx c hθ _ hc',← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity),two_mul,pow_add]
  rfl
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
variable {d : ℕ} {p : Vertex d} {D : Vertex d → ℝ} {L K : ℕ} {c θ : ℝ}

lemma rise_support (b : Bool) (a L K : ℕ) (c θ : ℝ) (D : Vertex d → ℝ)
    {i} (h : a ≤ i) : rise b a L K c θ D i = 0 :=
  ite_eq_right (fun e => not_lt.mpr h e.1)

lemma right_after_left (hp : level p = d) (L K : ℕ) (c θ : ℝ)
    (D : Vertex d → ℝ) (i : ℕ) :
    rise true p.2.val L K c θ (addSide false p.1.val L K c θ D) i =
      rise true p.2.val L K c θ D i := by
  have he (z : Vertex d) (h : p.1.val ≤ z.1.val) :
      addSide false p.1.val L K c θ D z = D z := by
    simp [addSide,rotate,rise_support _ _ _ _ _ _ _ h]
  unfold rise
  split
  · congr 2
    refine Finset.sum_congr rfl fun j hj => ?_
    have h := (Finset.mem_filter.mp hj).2.2.1
    unfold level at hp
    unfold fall
    rw [he,he] <;> simp only [lip,inward,rotate,ite_true,Prod.fst_swap,Fin.val_castSucc,Fin.val_rev] <;>
      omega
  · rfl

lemma lift_apply (hp : level p = d) (L K : ℕ) (c θ : ℝ)
    (D : Vertex d → ℝ) (z : Vertex d) :
    liftPeak p L K c θ D z = D z +
      if level z = d ∨ level z+1 = d then
        (if z = p then c else 0) + rise false p.1.val L K c θ D z.1.val +
          rise true p.2.val L K c θ D z.2.val
      else 0 := by
  unfold liftPeak raiseCenter
  rw [Pi.add_apply,addSide,right_after_left hp,addSide]
  by_cases h : level z = d ∨ level z+1 = d
  · simp only [ite_eq_left h,rotate,ite_true,Bool.false_eq_true,ite_false,Prod.fst_swap]
    ring
  · have he : z ≠ p := fun e => h (Or.inl (e ▸ hp))
    simp [he,h]

def Liftable (p : Vertex d) (L K : ℕ) (c θ : ℝ) (D : Vertex d → ℝ) :=
  ValidDual D ∧ 0 ≤ c ∧ 0 ≤ θ ∧
  ∀ b : Bool, θ * (∑ j ∈ sector (rotate b p).1.val L K 0 d, fall b D j) ≤ c

lemma fall_nonneg (h : ValidDual D) (b : Bool) (i : Fin d) : 0 ≤ fall b D i :=
  sub_nonneg.mpr (h.2.2.2 _ _ (lip_level b i) (lip_step b i).1)

def ramp (p : Vertex d) (L K : ℕ) (c θ : ℝ) (D : Vertex d → ℝ) (b : Bool) (i : ℕ) :=
  if i < (rotate b p).1.val then rise b (rotate b p).1.val L K c θ D i else c

lemma ramp_bounds (h : Liftable p L K c θ D) (b : Bool) (i : ℕ) :
    0 ≤ ramp p L K c θ D b i ∧ ramp p L K c θ D b i ≤ c := by
  let a := (rotate b p).1.val
  have he : (∑ j ∈ sector a L K i d, fall b D j) ≤ ∑ j ∈ sector a L K 0 d, fall b D j := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.zero_le _,(Finset.mem_filter.mp hj).2.2⟩
    · exact fun j _ _ => fall_nonneg h.1 b j
  have h₁ := (mul_le_mul_of_nonneg_left he h.2.2.1).trans (h.2.2.2 b)
  have h₂ := mul_nonneg h.2.2.1 (Finset.sum_nonneg (s := sector a L K i d)
    (fun j _ => fall_nonneg h.1 b j))
  unfold a at h₁ h₂
  unfold ramp rise
  split_ifs <;> constructor <;> linarith [h.2.1]

lemma ramp_mono (h : Liftable p L K c θ D) (b : Bool) : Monotone (ramp p L K c θ D b) := by
  intro i j hij
  have h₁ := (ramp_bounds h b i).2
  have h₂ := (ramp_bounds h b j).1
  let a := (rotate b p).1.val
  have he : (∑ r ∈ sector a L K j d, fall b D r) ≤ ∑ r ∈ sector a L K i d, fall b D r := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro r hr
      obtain ⟨hr',hr''⟩ := (Finset.mem_filter.mp hr).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij.trans hr',hr''⟩
    · exact fun r _ _ => fall_nonneg h.1 b r
  have h₃ := mul_le_mul_of_nonneg_left he h.2.2.1
  unfold a at h₃
  unfold ramp rise at h₁ h₂ ⊢
  split_ifs at * <;> first | omega | linarith

def riseAt (p : Vertex d) (L K : ℕ) (c θ : ℝ) (D : Vertex d → ℝ) (z : Vertex d) :=
  min (ramp p L K c θ D false z.1.val) (ramp p L K c θ D true z.2.val)

lemma lift_on_boundary (hp : level p = d) (h : Liftable p L K c θ D)
    {z : Vertex d} (hz : level z = d ∨ level z + 1 = d) :
    liftPeak p L K c θ D z = D z + riseAt p L K c θ D z := by
  rw [lift_apply hp,ite_eq_left hz,riseAt]
  have h₁ := (ramp_bounds h false z.1.val).2
  have h₂ := (ramp_bounds h true z.2.val).2
  simp only [ramp,rotate,Bool.false_eq_true,ite_false,ite_true,Prod.fst_swap] at h₁ h₂ ⊢
  unfold level at hp hz
  by_cases hx : z.1.val < p.1.val
  · have hy : p.2.val ≤ z.2.val := by omega
    have he : z ≠ p := fun e => by subst z; omega
    simp only [ite_eq_left hx,ite_eq_right he,ite_eq_right (not_lt.mpr hy),
      rise_support _ _ _ _ _ _ _ hy,zero_add,add_zero] at h₁ ⊢
    rw [min_eq_left h₁]
  have hx' := not_lt.mp hx
  by_cases hy : z.2.val < p.2.val
  · have he : z ≠ p := fun e => by subst z; omega
    simp only [ite_eq_left hy,ite_eq_right he,ite_eq_right hx,rise_support _ _ _ _ _ _ _ hx',
      zero_add,add_zero] at h₂ ⊢
    rw [min_eq_right h₂]
  have he : z = p := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  rw [ite_eq_left he,ite_eq_right hx,ite_eq_right hy,rise_support _ _ _ _ _ _ _ hx',
    rise_support _ _ _ _ _ _ _ (not_lt.mp hy),add_zero,add_zero,min_self]

lemma riseAt_bounds (h : Liftable p L K c θ D) (z : Vertex d) :
    0 ≤ riseAt p L K c θ D z ∧ riseAt p L K c θ D z ≤ c :=
  ⟨le_min (ramp_bounds h _ _).1 (ramp_bounds h _ _).1,
    (min_le_left _ _).trans (ramp_bounds h _ _).2⟩

lemma riseAt_step (h : Liftable p L K c θ D) {u v : Vertex d} (hs : IsStep u v) :
    riseAt p L K c θ D u ≤ riseAt p L K c θ D v := by
  apply min_le_min <;> apply ramp_mono h <;>
    rcases hs with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> omega

lemma lift_unchanged (hp : level p = d) (L K : ℕ) (c θ : ℝ)
    (D : Vertex d → ℝ) (z : Vertex d) (hz : ¬(level z = d ∨ level z+1 = d)) :
    liftPeak p L K c θ D z = D z := by rw [lift_apply hp,ite_eq_right hz,add_zero]

lemma lift_floor (hp : level p = d) (L K : ℕ) (c θ : ℝ)
    (D : Vertex d → ℝ) {v : Vertex d} (hv : level v + 1 = d) :
    floorValue (liftPeak p L K c θ D) v = floorValue D v := by
  have h (m : ℕ) : ∀ z : Vertex d, level z < m → m < d →
      passage (liftPeak p L K c θ D) z = passage D z := by
    induction m with
    | zero => intro z hz;omega
    | succ m ih =>
      intro z hz hm
      rw [incoming_eq,incoming_eq D,lift_unchanged hp L K c θ D z (by omega)]
      exact congrArg _ (incoming_local _ _ _ fun u hu => ih u (by omega) (by omega))
  exact incoming_local v _ _ fun u hu => h (level v) u hu (by omega)

lemma lift_valid (hp : level p = d) (h : Liftable p L K c θ D) :
    ValidDual (liftPeak p L K c θ D) := by
  refine ⟨fun v hv => ?_,fun u hu => ?_,fun v hv => ?_,fun u v hu hs => ?_⟩
  · rw [lift_unchanged hp L K c θ D v (by omega)]
    exact h.1.1 v hv
  · rw [lift_unchanged hp L K c θ D u (by omega)]
    exact h.1.2.1 u hu
  · rw [lift_floor hp L K c θ D hv,lift_on_boundary hp h (Or.inr hv)]
    exact (h.1.2.2.1 v hv).trans (le_add_of_nonneg_right (riseAt_bounds h v).1)
  · have hv := step_level hs
    rw [lift_on_boundary hp h (Or.inr hu),lift_on_boundary hp h (Or.inl (hv.trans hu))]
    exact add_le_add (h.1.2.2.2 u v hu hs) (riseAt_step h hs)

lemma ramp_full (b : Bool) (hK : L < K) (i : ℕ) (h : (rotate b p).1.val ≤ i+L) :
    ramp p L K c θ D b i = c := by
  have he : sector (rotate b p).1.val L K i d = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨hi,hj',_⟩ := (Finset.mem_filter.mp hj).2
    omega
  unfold ramp
  split
  next hi =>
    rw [rise,ite_eq_left (And.intro hi (by omega)),he,Finset.sum_empty,mul_zero,sub_zero]
  · rfl

lemma lift_full (hp : level p = d) (h : Liftable p L K c θ D) (hK : L < K)
    {z : Vertex d} (hz : level z = d ∨ level z+1 = d)
    (hx : p.1.val ≤ z.1.val + L) (hy : p.2.val ≤ z.2.val + L) :
    liftPeak p L K c θ D z = D z + c := by
  rw [lift_on_boundary hp h hz,riseAt,ramp_full false hK _ hx,ramp_full true hK _ hy,min_self]

def Clearance (p : Vertex d) (L : ℕ) (c : ℝ) (D : Vertex d → ℝ) :=
  ∀ z : Vertex d, level z + 1 = d → p.1.val ≤ z.1.val + L → p.2.val ≤ z.2.val + L →
    floorValue D z + c ≤ D z

lemma lift_clearance (hp : level p = d) (h : Liftable p L K c θ D) (hK : L < K) :
    Clearance p L c (liftPeak p L K c θ D) := by
  intro z hz hx hy
  rw [lift_floor hp _ _ _ _ _ hz,lift_full hp h hK (Or.inr hz) hx hy]
  exact add_le_add_left (h.1.2.2.1 z hz) _
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
variable {d : ℕ} {p : Vertex d} {L K : ℕ} {c θ : ℝ}

def boundaryData (w : Vertex d → ℝ) := dual (truncated w)

lemma boundary_measurable (d : ℕ) : Measurable (boundaryData (d := d)) :=
  (dual_volume d).1.measurable.comp (truncated_volume d).measurable

lemma weights_boundary (w : Vertex d → ℝ) : dualWeights (boundaryData w) = w := by
  rw [dualWeights,boundaryData,undual_dual,recover_truncated]

lemma boundary_weights (D : Vertex d → ℝ) : boundaryData (dualWeights D) = D := by
  rw [boundaryData,dualWeights,truncated_recover,dual_undual]

lemma boundary_passage (w : Vertex d → ℝ) (z : Vertex d)
    (hz : level z = d ∨ level z+1 = d) : boundaryData w z = passage w z := by
  rw [boundaryData,dual_outer _ _ (by omega),truncated,ite_eq_left (by omega)]

lemma valid_measurable (hd : 0 < d) : Measurable (ValidDual (n := d)) := by
  simp_rw [show ValidDual (n := d) = fun D => ∀ v, 0 ≤ dualWeights D v by
    funext D;exact propext (dualWeights_nonneg hd D).symm]
  exact Measurable.forall fun v => measurableSet_setOfPred.mp
    (measurableSet_le measurable_const ((measurable_pi_apply v).comp (dualWeights_volume d).measurable))

lemma liftable_measurable (hd : 0 < d) (p : Vertex d) (L K : ℕ) (c θ : ℝ) :
    Measurable (Liftable p L K c θ) := by
  refine (valid_measurable hd).and (measurable_const.and (measurable_const.and
    (Measurable.forall fun b => measurableSet_setOfPred.mp (measurableSet_le ?_ measurable_const))))
  exact measurable_const.mul (Finset.measurable_fun_sum _ fun i _ =>
    (measurable_pi_apply _).sub (measurable_pi_apply _))

lemma clearance_measurable (p : Vertex d) (L : ℕ) (c : ℝ) : Measurable (Clearance p L c) :=
  Measurable.forall fun z => measurable_const.imp (measurable_const.imp (measurable_const.imp
    (measurableSet_setOfPred.mp (measurableSet_le
      (((incoming_measurable z).comp (passage_measurable d)).add measurable_const)
        (measurable_pi_apply z)))))

def dualMass (D : Vertex d → ℝ) :=
  if ValidDual D then ENNReal.ofReal (Real.exp (-dualEnergy D)) else 0

lemma dualMass_measurable (hd : 0 < d) : Measurable (dualMass (d := d)) := by
  have h : Measurable (dualEnergy (n := d)) := by
    simp_rw [show dualEnergy (n := d) = fun D => ∑ z, dualWeights D z by
      funext D;exact (dual_energy D).symm]
    exact Finset.measurable_fun_sum _ fun z _ =>
      (measurable_pi_apply _).comp (dualWeights_volume d).measurable
  exact Measurable.ite (measurableSet_setOfPred.mpr (valid_measurable hd))
    h.neg.exp.ennreal_ofReal measurable_const

lemma dual_event (hd : 0 < d) (S : Set (Vertex d → ℝ)) (hS : MeasurableSet S) :
    grid d S = ∫⁻ D, dualMass D * S.indicator (fun _ => (1 : ℝ≥0∞)) (dualWeights D) ∂volume := by
  have he := dualTriangle hd (fun D => S.indicator (fun _ => (1 : ℝ≥0∞)) (dualWeights D))
    ((measurable_const.indicator hS).comp (dualWeights_volume d).measurable)
  simp only [← boundaryData.eq_def,weights_boundary,lintegral_indicator hS,setLIntegral_one] at he
  exact he

def liftRatio (L K : ℕ) (c θ : ℝ) := Real.exp (-c) * (1+θ)^(2*(K-1-L))

lemma lift_transport (hd : 0 < d) (hp : level p = d) (hx : K ≤ p.1.val) (hy : K ≤ p.2.val)
    (hθ : 0 ≤ θ) (A B : Set (Vertex d → ℝ)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hgood : ∀ w ∈ A, Liftable p L K c θ (boundaryData w))
    (hmap : ∀ w ∈ A, dualWeights (liftPeak p L K c θ (boundaryData w)) ∈ B) :
    ENNReal.ofReal (liftRatio L K c θ) * grid d A ≤ grid d B := by
  let f := fun D => dualMass D * B.indicator (fun _ => (1 : ℝ≥0∞)) (dualWeights D)
  have hf : Measurable f := (dualMass_measurable hd).mul
    ((measurable_const.indicator hB).comp (dualWeights_volume d).measurable)
  rw [dual_event hd A hA,dual_event hd B hB,lift_change p L K hx hy c hθ f hf,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro D
  by_cases h : dualWeights D ∈ A
  · have hg := hgood _ h
    have hm := hmap _ h
    rw [boundary_weights] at hg hm
    simp only [f,indicator_of_mem h,indicator_of_mem hm,mul_one,dualMass,ite_eq_left hg.1,
      ite_eq_left (lift_valid hp hg),lift_energy hp,neg_add,Real.exp_add,liftRatio,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact le_of_eq (by ac_rfl)
  · simp only [indicator_of_notMem h,mul_zero,zero_le]
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
variable {n d : ℕ} {p : Vertex d} {L K : ℕ} {c θ : ℝ}

def frontPeak (j : Fin (2*n)) (e : Edge n) := fitVertex j.val e.1
def backPeak (j : Fin (2*n)) (e : Edge n) := fitVertex (rearDepth j) (mirror e.2)

lemma fit_coords {v : Vertex n} (h : level v = d) :
    (fitVertex d v).1.val = v.1.val ∧ (fitVertex d v).2.val = v.2.val := by
  unfold level at h
  simp only [fitVertex,fit];omega

lemma fit_level {v : Vertex n} (h : level v = d) : level (fitVertex d v) = d := by
  rw [level,(fit_coords h).1,(fit_coords h).2]
  exact h

lemma front_level {j : Fin (2*n)} {e : Edge n} (he : e ∈ edges j) :
    level (frontPeak j e) = j.val := fit_level (edge_levels _ he).1

lemma back_level {j : Fin (2*n)} {e : Edge n} (he : e ∈ edges j) :
    level (backPeak j e) = rearDepth j := fit_level (edge_levels _ he).2

def prepared (L K : ℕ) (c θ : ℝ) (p : Vertex d) (w : Vertex d → ℝ) :=
  (K ≤ p.1.val ∧ K ≤ p.2.val) ∧ Liftable p L K c θ (boundaryData w)

def cleared (L : ℕ) (c : ℝ) (p : Vertex d) (w : Vertex d → ℝ) :=
  Clearance p L c (boundaryData w)

lemma prepared_measurable (hd : 0 < d) (L K : ℕ) (c θ : ℝ) (p : Vertex d) :
    Measurable (prepared L K c θ p) :=
  measurable_const.and ((liftable_measurable hd p L K c θ).comp (boundary_measurable d))

lemma cleared_measurable (L : ℕ) (c : ℝ) (p : Vertex d) :
    Measurable (cleared L c p) := (clearance_measurable p L c).comp (boundary_measurable d)

lemma lift_slice (hd : 0 < d) (hp : level p = d) (hK : L < K) (hθ : 0 ≤ θ)
    {A B : Set (Vertex d → ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hgood : ∀ w ∈ A, prepared L K c θ p w)
    (hmap : ∀ w ∈ A, ∀ u, cleared L c p u → passage u p = passage w p + c →
      (∀ v, level v = d → passage u v ≤ passage w v + c) → u ∈ B) :
    ENNReal.ofReal (liftRatio L K c θ) * grid d A ≤ grid d B := by
  rcases A.eq_empty_or_nonempty with h | ⟨w,hw⟩
  · simp [h]
  obtain ⟨hx,hy⟩ := (hgood w hw).1
  apply lift_transport hd hp hx hy hθ A B hA hB (fun a ha => (hgood a ha).2)
  intro a ha
  have h := (hgood a ha).2
  apply hmap a ha
  · rw [cleared,boundary_weights]
    exact lift_clearance hp h hK
  · rw [← boundary_passage _ _ (Or.inl hp),boundary_weights,
      lift_full hp h hK (Or.inl hp) (by omega) (by omega),boundary_passage _ _ (Or.inl hp)]
  · intro v hv
    rw [← boundary_passage _ _ (Or.inl hv),boundary_weights,lift_on_boundary hp h (Or.inl hv),
      boundary_passage _ _ (Or.inl hv)]
    exact add_le_add_right (riseAt_bounds h v).2 _

def cutEvent (j : Fin (2*n)) (e : Edge n)
    (A : (Vertex j.val → ℝ) → Prop) (B : (Vertex (rearDepth j) → ℝ) → Prop) :=
  {z : CutArrays j | winsCut j e z ∧ A z.1 ∧ B z.2}

lemma cutEvent_measurable {j : Fin (2*n)} (e : Edge n)
    {A : (Vertex j.val → ℝ) → Prop} {B : (Vertex (rearDepth j) → ℝ) → Prop}
    (ha : Measurable A) (hb : Measurable B) : MeasurableSet (cutEvent j e A B) :=
  measurableSet_setOfPred.mpr ((measurable_winsCut j e).and
    ((ha.comp measurable_fst).and (hb.comp measurable_snd)))

lemma raiseCut {j : Fin (2*n)} (hd : 0 < j.val) (hr : 0 < rearDepth j)
    {e : Edge n} (he : e ∈ edges j) (hK : L < K) (hθ : 0 ≤ θ) (c : ℝ) :
    ENNReal.ofReal (liftRatio L K c θ)^2 *
      cutLaw j (cutEvent j e (prepared L K c θ (frontPeak j e)) (prepared L K c θ (backPeak j e))) ≤
      cutLaw j (cutEvent j e (cleared L c (frontPeak j e)) (cleared L c (backPeak j e))) := by
  have h₁ := prepared_measurable hd L K c θ (frontPeak j e)
  have h₂ := prepared_measurable hr L K c θ (backPeak j e)
  have h₃ := cleared_measurable L c (frontPeak j e)
  have h₄ := cleared_measurable L c (backPeak j e)
  have ha := cutEvent_measurable e h₁ h₂
  have hb := cutEvent_measurable e h₃ h₂
  have hc := cutEvent_measurable e h₃ h₄
  rw [sq,mul_assoc]
  refine le_trans (b := ENNReal.ofReal (liftRatio L K c θ) *
    cutLaw j (cutEvent j e (cleared L c (frontPeak j e)) (prepared L K c θ (backPeak j e)))) ?_ ?_
  · apply mul_le_mul_right
    rw [Measure.prod_apply_symm ha,Measure.prod_apply_symm hb,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro y
    apply lift_slice hd (front_level he) hK hθ (measurable_prodMk_right ha)
      (measurable_prodMk_right hb) (fun w hw => hw.2.1)
    intro w hw u hu heq hle
    refine ⟨⟨he,fun a ha' => ?_⟩,hu,hw.2.2⟩
    have h := hw.1.2 a ha'
    change passage w (frontPeak j a) + passage y (backPeak j a) ≤
      passage w (frontPeak j e) + passage y (backPeak j e) at h
    change passage u (frontPeak j a) + passage y (backPeak j a) ≤
      passage u (frontPeak j e) + passage y (backPeak j e)
    linarith [hle _ (front_level ha')]
  · rw [Measure.prod_apply hb,Measure.prod_apply hc,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro x
    apply lift_slice hr (back_level he) hK hθ (measurable_prodMk_left hb)
      (measurable_prodMk_left hc) (fun w hw => hw.2.2)
    intro w hw u hu heq hle
    refine ⟨⟨he,fun a ha' => ?_⟩,hw.2.1,hu⟩
    have h := hw.1.2 a ha'
    change passage x (frontPeak j a) + passage w (backPeak j a) ≤
      passage x (frontPeak j e) + passage w (backPeak j e) at h
    change passage x (frontPeak j a) + passage u (backPeak j a) ≤
      passage x (frontPeak j e) + passage u (backPeak j e)
    linarith [hle _ (back_level ha')]

def atPicked (j : Fin (2*n)) (A : Edge n → (Vertex j.val → ℝ) → Prop)
    (B : Edge n → (Vertex (rearDepth j) → ℝ) → Prop) :=
  {z : CutArrays j | A (picked j z) z.1 ∧ B (picked j z) z.2}

lemma measurable_atPicked (j : Fin (2*n)) {A : Edge n → (Vertex j.val → ℝ) → Prop}
    {B : Edge n → (Vertex (rearDepth j) → ℝ) → Prop}
    (ha : ∀ e, Measurable (A e)) (hb : ∀ e, Measurable (B e)) :
    MeasurableSet (atPicked j A B) := by
  have h : atPicked j A B = {z | ∃ p, winner (assemble j z) = p ∧
      A (edge j p) z.1 ∧ B (edge j p) z.2} := by ext; simp [atPicked,picked]
  rw [h]
  exact measurableSet_setOfPred.mpr (Measurable.exists fun p =>
    ((measurable_winner_eq p).comp (assemble_preserves j).measurable).and
      (((ha _).comp measurable_fst).and ((hb _).comp measurable_snd)))

lemma mass_atPicked (j : Fin (2*n)) {A : Edge n → (Vertex j.val → ℝ) → Prop}
    {B : Edge n → (Vertex (rearDepth j) → ℝ) → Prop}
    (ha : ∀ e, Measurable (A e)) (hb : ∀ e, Measurable (B e)) :
    cutLaw j (atPicked j A B) = ∑ e ∈ edges j, cutLaw j (cutEvent j e (A e) (B e)) := by
  let T (e : Edge n) := {z : CutArrays j | A e z.1 ∧ B e z.2}
  have hm (e) : MeasurableSet (T e) := measurableSet_setOfPred.mpr
    (((ha e).comp measurable_fst).and ((hb e).comp measurable_snd))
  rw [← lintegral_indicator_one (measurable_atPicked j ha hb)]
  change (∫⁻ z, (T (picked j z)).indicator (fun _ => (1 : ℝ≥0∞)) z ∂cutLaw j) = _
  rw [selected_integral j (fun e => (T e).indicator (fun _ => (1 : ℝ≥0∞)))
    (fun e => measurable_const.indicator (hm e))]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [lintegral_indicator (hm e),setLIntegral_one,Measure.restrict_apply (hm e),inter_comm]
  rfl

def bothPrepared (j : Fin (2*n)) (L K : ℕ) (c θ : ℝ) :=
  atPicked j (fun e => prepared L K c θ (frontPeak j e))
    (fun e => prepared L K c θ (backPeak j e))

def bothCleared (j : Fin (2*n)) (L : ℕ) (c : ℝ) :=
  atPicked j (fun e => cleared L c (frontPeak j e)) (fun e => cleared L c (backPeak j e))

lemma selected_lift {j : Fin (2*n)} (hd : 0 < j.val) (hr : 0 < rearDepth j)
    (hK : L < K) (hθ : 0 ≤ θ) (c : ℝ) :
    liftRatio L K c θ ^ 2 * (cutLaw j).real (bothPrepared j L K c θ) ≤
      (cutLaw j).real (bothCleared j L c) := by
  have h : ENNReal.ofReal (liftRatio L K c θ)^2 * cutLaw j (bothPrepared j L K c θ) ≤
      cutLaw j (bothCleared j L c) := by
    unfold bothPrepared bothCleared
    rw [mass_atPicked j (fun e => prepared_measurable hd L K c θ (frontPeak j e))
        (fun e => prepared_measurable hr L K c θ (backPeak j e)),
      mass_atPicked j (fun e => cleared_measurable L c (frontPeak j e))
        (fun e => cleared_measurable L c (backPeak j e)),Finset.mul_sum]
    exact Finset.sum_le_sum fun e he => raiseCut hd hr he hK hθ c
  have hh := ENNReal.toReal_mono (measure_ne_top _ _) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by unfold liftRatio;positivity)] at hh
  exact hh
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical Topology
variable {n L : ℕ}

def downCap (n q : ℕ) := 2*(q:ℝ) + 8*q*tiltSize n + 2*meso n ^ 60
def expansion (n L : ℕ) := 100*(L:ℝ) / downCap n (width n - 1 - L)

lemma cap_pos (hn : 0 < meso n) (q : ℕ) : 0 < downCap n q := by
  unfold downCap tiltSize; positivity

lemma expansion_nonneg (hn : 0 < meso n) (L : ℕ) : 0 ≤ expansion n L :=
  div_nonneg (by positivity) (cap_pos hn _).le

lemma lift_length (hn : 100 ≤ meso n) (hL : (L:ℝ) ≤ meso n ^ 3) :
    L < width n ∧ meso n ^ 80 ≤ 2*((width n - 1 - L:ℕ):ℝ) := by
  have h : 1 ≤ meso n := by linarith
  have he : 100 * meso n ^ 3 ≤ meso n ^ 80 := by
    calc
      _ ≤ meso n ^ 4 := by rw [show 4 = 3+1 by decide,pow_succ _ 3,mul_comm];gcongr
      _ ≤ _ := pow_le_pow_right₀ h (by decide)
  have hf : meso n ^ 80 < (width n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hl : L + 1 ≤ width n := by
    exact_mod_cast (show (L:ℝ)+1 ≤ width n by linarith [one_le_pow₀ h (n := 3)])
  refine ⟨hl,?_⟩
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
  linarith [one_le_pow₀ h (n := 3)]

lemma cap_error (hn : 100 ≤ meso n) (hL : (L:ℝ) ≤ meso n ^ 3)
    {q : ℕ} (hq : meso n ^ 80 ≤ 2*(q:ℝ)) :
    meso n ^ 4 * (downCap n q + 100*L - 2*q) ≤ 2*q := by
  have h : 1 ≤ meso n := by linarith
  have h' : 0 < meso n := by linarith
  have h₁ : meso n ^ 4 * (8*q*tiltSize n) ≤ q := by
    unfold tiltSize
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) q]
  have h₂ : meso n ^ 4 * (2*meso n ^ 60 + 100*L) ≤ 102*meso n ^ 64 := by
    have hle := hL.trans (pow_le_pow_right₀ h (show 3 ≤ 60 by decide))
    calc
      _ ≤ meso n ^ 4 * (102*meso n ^ 60) := by gcongr;linarith
      _ = _ := by ring
  have h₃ : 10000 * meso n ^ 64 ≤ meso n ^ 80 := by
    calc
      _ ≤ meso n ^ 2 * meso n ^ 64 := by gcongr; nlinarith
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ h (by decide)
  unfold downCap
  linarith [one_le_pow₀ h (n := 64)]

lemma log_factor_lower {a c h : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hh : 0 < h)
    (hc' : c ≤ 100*h^3) {q : ℕ} (hq : 2*(q:ℝ) ≤ a)
    (he : h^4*(a+c-2*q) ≤ 2*q) :
    Real.exp (-(100/h)) ≤ liftRatio 0 (q+1) c (c/a) := by
  unfold liftRatio
  rw [Nat.add_sub_cancel,Nat.sub_zero,← Real.exp_log (by positivity : 0 < (1+c/a)^(2*q)),
    ← Real.exp_add,Real.exp_le_exp,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]
  have he' : c / (a+c) ≤ Real.log (1+c/a) := by
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos (by positivity))
    exact le_of_eq (by field_simp;ring)
  have hj : c*(a+c-2*q) ≤ (100/h)*(a+c) := by
    calc
      _ ≤ 100*h^3*(a+c-2*q) := by gcongr;linarith
      _ ≤ _ := by field_simp;linarith
  have hk : -(100/h) ≤ -c + 2*q*(c/(a+c)) := by
    rw [← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    linarith
  exact hk.trans (by gcongr)

lemma lift_lower (hn : 100 ≤ meso n) (hL : (L:ℝ) ≤ meso n ^ 3) :
    Real.exp (-(100/meso n)) ≤
      liftRatio L (width n) (100*L) (expansion n L) := by
  have h : 0 < meso n := by linarith
  let q := width n - 1 - L
  have he := log_factor_lower (cap_pos h q) (show (0:ℝ) ≤ 100*L by positivity)
    h (by gcongr) (q := q) (by unfold downCap tiltSize; exact
      (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
    (cap_error hn hL (lift_length hn hL).2)
  simpa only [liftRatio,expansion,q,Nat.add_sub_cancel,Nat.sub_zero] using he
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical Topology
variable {n d L : ℕ} {p : Vertex d}

def central (n : ℕ) (p : Vertex d) :=
  |(p.1.val : ℝ) - p.2.val| ≤ 9*meso n ^ 90

lemma central_rotate (h : central n p) (b : Bool) : central n (rotate b p) := by
  cases b
  · exact h
  · change |(p.2.val:ℝ) - p.1.val| ≤ _
    rw [abs_sub_comm];exact h

lemma central_space (hn : 100 ≤ meso n) (hd : meso n ^ 97 ≤ (d:ℝ)) (hp : level p = d)
    (h : central n p) : width n ≤ p.1.val ∧ width n ≤ p.2.val := by
  have hw := width_strip_bound (show 16 ≤ meso n by linarith)
  rw [← meso_pow,← pow_mul] at hw
  norm_num at hw
  have he : (p.1.val:ℝ) + p.2.val = d := by exact_mod_cast hp
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  constructor
  · exact_mod_cast (show (width n:ℝ) ≤ p.1.val by linarith)
  · exact_mod_cast (show (width n:ℝ) ≤ p.2.val by linarith)

lemma sector_run (a : Fin (d+1)) (L K : ℕ) (hk' : 0 < K) :
    ∃ v : Vertex d, indexRun v = sector a.val L K 0 d := by
  refine ⟨(⟨a.val+1-K,?_⟩,⟨a.val-L,by omega⟩),?_⟩
  · omega
  · ext i;rw [indexRun,sector,Finset.mem_filter,Finset.mem_filter];unfold marked;simp only [Finset.mem_univ,true_and];omega

lemma sector_centered (hn : 100 ≤ meso n) (hp : level p = d) (h : central n p) (L : ℕ) :
    centeredRun n (sector p.1.val L (width n) 0 d) := by
  intro i hi
  obtain ⟨_,hi₁,hi₂⟩ := (Finset.mem_filter.mp hi).2
  have hp' := hp
  unfold level at hp'
  have he : (i.val:ℝ) + i.rev.val + 1 = (p.1.val:ℝ) + p.2.val := by
    exact_mod_cast (show i.val+i.rev.val+1=p.1.val+p.2.val by rw [Fin.val_rev];omega)
  have ht : (i.val:ℝ)+1 ≤ p.1.val := by exact_mod_cast (show i.val+1 ≤ p.1.val by omega)
  have ht' : (p.1.val:ℝ) ≤ i.val + (width n:ℝ) := by exact_mod_cast hi₂.le
  have hw : (width n:ℝ) ≤ meso n ^ 90 :=
    (Nat.floor_le (by unfold meso;positivity : 0 ≤ meso n ^ 80)).trans
      (pow_le_pow_right₀ (by linarith) (by decide))
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (width n)]

lemma fall_passage (b : Bool) (w : Vertex d → ℝ) (i : Fin d) :
    fall b (boundaryData w) i =
      if b then vertical (passage w) i.rev.castSucc i
       else horizontal (passage w) i i.rev.castSucc := by
  rw [fall,boundary_passage _ _ (Or.inl (inward_level b i)),
    boundary_passage _ _ (Or.inr (lip_level b i))]
  cases b <;> rfl

lemma sector_bound (hn : 100 ≤ meso n) (hd : meso n ^ 97 ≤ (d:ℝ)) (hp : level p = d)
    (h : central n p) (L : ℕ) {w : Vertex d → ℝ} (hw : rootRegular n w) (b : Bool) :
    ∑ i ∈ sector (rotate b p).1.val L (width n) 0 d, fall b (boundaryData w) i ≤
      downCap n (width n-1-L) := by
  have hl := (rotate_level b p).trans hp
  have hx := (central_space hn hd hl (central_rotate h b)).1
  obtain ⟨v,hv⟩ := sector_run (rotate b p).1 L _ (lift_length hn (L := 0) (by simp; unfold meso; positivity)).1
  have ht := (hw v (by rw [hv];exact sector_centered hn hl (central_rotate h b) L)).1
  rw [hv,slopeTest,sector_card (Nat.le_of_lt_succ (rotate b p).1.isLt) hx] at ht
  have hx' := (abs_le.mp ht.1).2
  have hy' := (abs_le.mp ht.2).2
  unfold downCap
  cases b <;> simp only [fall_passage,Bool.false_eq_true,ite_true,ite_false] <;> linarith

lemma central_prepared (hn : 100 ≤ meso n) (hd : meso n ^ 97 ≤ (d:ℝ)) (hp : level p = d)
    (h : central n p) (L : ℕ) {w : Vertex d → ℝ} (hw : rootRegular n w) (hnn : ∀ z, 0 ≤ w z) :
    prepared L (width n) (100*L) (expansion n L) p w := by
  have hpos : 0 < meso n := by linarith
  have hd' : 0 < d := by exact_mod_cast (show (0:ℝ) < d by exact lt_of_lt_of_le (by positivity) hd)
  have he := expansion_nonneg hpos L
  refine ⟨central_space hn hd hp h, (dualWeights_nonneg hd' _).mp (by rwa [weights_boundary]),
    by positivity,he,fun b => ?_⟩
  apply le_trans (mul_le_mul_of_nonneg_left (sector_bound hn hd hp h L hw b) he)
  rw [expansion,div_mul_cancel₀ _ (cap_pos hpos _).ne']

lemma central_picked {j : Fin (2*n)} {z : CutArrays j} (h : rootGood j z) :
    central n (frontPeak j (picked j z)) ∧ central n (backPeak j (picked j z)) := by
  have he := edge_levels j (edge_mem (winner_mem (assemble j z)) j)
  have hf := h.2.1 j.castSucc
  have hg := h.2.1 j.succ
  rw [← meso_pow,← pow_mul] at hf hg
  norm_num at hf hg
  rw [central,frontPeak,picked,(fit_coords he.1).1,(fit_coords he.1).2,
    central,backPeak,(fit_coords he.2).1,(fit_coords he.2).2]
  refine ⟨hf,?_⟩
  let v := winner (assemble j z) j.succ
  change |((mirror v).1.val:ℝ) - (mirror v).2.val| ≤ _
  simp only [mirror,Fin.val_rev,Nat.add_sub_add_right, Nat.cast_sub (Nat.le_of_lt_succ v.1.isLt),
    Nat.cast_sub (Nat.le_of_lt_succ v.2.isLt)]
  rw [show (n:ℝ)-v.1.val-(n-v.2.val) = (v.2.val:ℝ) - v.1.val by ring,abs_sub_comm]
  exact hg

lemma good_prepared (hn : 100 ≤ meso n) (L : ℕ) (j : Fin (2*n)) :
    ∀ᵐ z ∂cutLaw j, rootGood j z → z ∈ bothPrepared j L (width n) (100*L) (expansion n L) := by
  have hf : MeasurePreserving Prod.fst (cutLaw j) (grid j.val) := measurePreserving_fst
  have hg : MeasurePreserving Prod.snd (cutLaw j) (grid (rearDepth j)) := measurePreserving_snd
  filter_upwards [hf.quasiMeasurePreserving.ae (grid_nonneg _),
    hg.quasiMeasurePreserving.ae (grid_nonneg _)] with z hz₁ hz₂ h
  have he : picked j z ∈ edges j := edge_mem (winner_mem _) _
  obtain ⟨h₁,h₂⟩ := central_picked h
  exact ⟨central_prepared hn h.1.1 (front_level he) h₁ L h.2.2.2.1 hz₁,
    central_prepared hn h.1.2 (back_level he) h₂ L h.2.2.2.2 hz₂⟩
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical Topology
variable {n L : ℕ}

def liftCost (n : ℕ) := 1 - Real.exp (-(100/meso n))^2

lemma liftCost_nonneg (hn : 100 ≤ meso n) : 0 ≤ liftCost n := by
  have h : 0 < meso n := by linarith
  exact sub_nonneg.mpr (pow_le_one₀ (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))

lemma liftCost_limit : Tendsto liftCost atTop (𝓝 0) := by
  have ht : Tendsto (fun n => 100 / meso n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop meso_tendsto
  have h := (tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ))).sub (ht.neg.rexp.pow 2)
  simpa using! h

lemma slack_cost (hn : 100 ≤ meso n) (hL : (L:ℝ) ≤ meso n ^ 3) (j : Fin (2*n)) :
    (cutLaw j).real (bothCleared j L (100*L))ᶜ ≤
    (cutLaw j).real {z | ¬rootGood j z} + liftCost n := by
  by_cases hj : retained j
  · have hpos : 0 < meso n := by linarith
    have hd : 0 < j.val := by exact_mod_cast ((show 0 < meso n ^ 97 by positivity).trans_le hj.1)
    have hr : 0 < rearDepth j := by exact_mod_cast ((show 0 < meso n ^ 97 by positivity).trans_le hj.2)
    let S := bothPrepared j L (width n) (100*L) (expansion n L)
    have hm : MeasurableSet S := measurable_atPicked j
      (fun e => prepared_measurable hd _ _ _ _ (frontPeak j e))
      (fun e => prepared_measurable hr _ _ _ _ (backPeak j e))
    have hm' : MeasurableSet (bothCleared j L (100*L)) := measurable_atPicked j
      (fun e => cleared_measurable _ _ (frontPeak j e))
      (fun e => cleared_measurable _ _ (backPeak j e))
    have hsub : (cutLaw j).real Sᶜ ≤ (cutLaw j).real {z | ¬rootGood j z} := by
      apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae _)
      filter_upwards [good_prepared hn L j] with z hz
      exact fun h h' => h (hz h')
    rw [probReal_compl_eq_one_sub hm] at hsub
    rw [probReal_compl_eq_one_sub hm']
    have hl : Real.exp (-(100/meso n))^2 * (cutLaw j).real S ≤
        (cutLaw j).real (bothCleared j L (100*L)) := by
      apply le_trans _ (selected_lift hd hr (lift_length hn hL).1 (expansion_nonneg hpos L) (100*L))
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le (lift_lower hn hL) _)
        measureReal_nonneg
    have hc := mul_nonneg (liftCost_nonneg hn) (sub_nonneg.mpr
      (show (cutLaw j).real S ≤ 1 from measureReal_le_one))
    unfold liftCost at *
    linarith
  · have h : {z | ¬rootGood j z} = univ := eq_univ_of_forall fun _ hg => hj hg.1
    rw [h,probReal_univ]
    exact measureReal_le_one.trans (le_add_of_nonneg_right (liftCost_nonneg hn))

lemma cutRisk_add_cost (hn : 0 < n) {A B : (j : Fin (2*n)) → Set (CutArrays j)} {r : ℝ}
    (h : ∀ j, (cutLaw j).real (A j) ≤ (cutLaw j).real (B j) + r) :
    cutRisk n A ≤ cutRisk n B + r := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at hs
  unfold cutRisk
  refine (div_le_div_of_nonneg_right hs (by positivity)).trans (le_of_eq ?_)
  rw [add_div,mul_div_cancel_left₀ _ (by positivity)]

lemma rootSlack (r : ℕ → ℕ) (hr : ∀ᶠ n in atTop, (r n:ℝ) ≤ meso n ^ 3) :
    Tendsto (fun n => cutRisk n (fun j => (bothCleared j (r n) (100*r n))ᶜ)) atTop (𝓝 0) := by
  have ht := rootSlopes.add liftCost_limit
  rw [add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => cutRisk_nonneg _) ?_ ht
  filter_upwards [eventually_gt_atTop 0,meso_tendsto.eventually (eventually_ge_atTop 100),hr]
    with n hn hn' hL
  exact cutRisk_add_cost hn (slack_cost hn' hL)
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
variable {k : ℕ}

def prefixMass (x : Fin k → ℝ) (m : ℕ) :=
  ∑ i, if i.val < m then x i else 0

lemma prefix_zero (x : Fin k → ℝ) : prefixMass x 0 = 0 := by simp [prefixMass]

lemma prefix_full (x : Fin k → ℝ) : prefixMass x k = ∑ i, x i := by
  simp [prefixMass]

lemma prefix_measurable (k m : ℕ) : Measurable fun x : Fin k → ℝ => prefixMass x m := by
  apply Finset.measurable_fun_sum
  intro i _
  by_cases h : i.val < m <;> simp [h]; fun_prop

def cycleShift (a : Fin k) (x : Fin k → ℝ) := fun i => x (i+a)

lemma shift_total [NeZero k] (a : Fin k) (x : Fin k → ℝ) :
    ∑ i, cycleShift a x i = ∑ i, x i :=
  Equiv.sum_comp (Equiv.addRight a) x

lemma prefix_shift [NeZero k] (a b : Fin k) (x : Fin k → ℝ) :
    prefixMass (cycleShift a x) b.val + prefixMass x a.val =
      prefixMass x (b+a).val + if k ≤ b.val+a.val then ∑ i, x i else 0 := by
  unfold prefixMass
  rw [← Equiv.sum_comp (Equiv.addRight a) (fun i => if i.val < a.val then x i else 0),
    ← Equiv.sum_comp (Equiv.addRight a) (fun i => if i.val < (b+a).val then x i else 0),
    ← shift_total a x,← Finset.sum_add_distrib]
  by_cases h : k ≤ b.val + a.val
  · rw [ite_eq_left h,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Equiv.coe_addRight,cycleShift,Fin.val_add_eq_ite]
    split_ifs <;> first | omega | ring
  · rw [ite_eq_right h,add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Equiv.coe_addRight,cycleShift,Fin.val_add_eq_ite]
    split_ifs <;> first | omega | ring

def chord (k : ℕ) (s : ℝ) :=
  {x : Fin k → ℝ | ∀ i : Fin k, 0 ≤ s * (prefixMass x i.val - i.val / (k:ℝ) * ∑ j, x j)}

lemma chord_measurable (k : ℕ) (s : ℝ) : MeasurableSet (chord k s) := by
  apply measurableSet_setOfPred.mpr
  refine Measurable.forall fun i => measurableSet_setOfPred.mp (measurableSet_le measurable_const ?_)
  exact measurable_const.mul ((prefix_measurable _ _).sub
    (measurable_const.mul (Finset.measurable_fun_sum _ fun j _ => measurable_pi_apply j)))

lemma cycle_chord [NeZero k] (x : Fin k → ℝ) (s : ℝ) :
    ∃ a, cycleShift a x ∈ chord k s := by
  let f := fun i : Fin k => s * (prefixMass x i.val - i.val / (k:ℝ) * ∑ j, x j)
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  refine ⟨a,fun i => ?_⟩
  have h := sub_nonneg.mpr (ha (i+a) (Finset.mem_univ _))
  apply le_trans h (le_of_eq _)
  have hk : (k:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  unfold f
  rw [shift_total,eq_sub_iff_add_eq.mpr (prefix_shift a i x),Fin.val_add_eq_ite]
  split
  next h' => rw [Nat.cast_sub h',Nat.cast_add];field_simp;ring
  next h' => rw [Nat.cast_add];ring

def simplexLaw (k : ℕ) : Measure (Fin k → ℝ) :=
  (Measure.pi (fun _ : Fin k => expMeasure 1)).map unitVector

lemma unit_preserves (k : ℕ) : MeasurePreserving unitVector
    (Measure.pi (fun _ : Fin k => expMeasure 1)) (simplexLaw k) :=
  ⟨unitVector_measurable _,rfl⟩

lemma simplex_probability (k : ℕ) : IsProbabilityMeasure (simplexLaw k) := by
  have hp := isProbabilityMeasure_expMeasure (show (0:ℝ) < 1 by norm_num)
  exact ⟨by rw [simplexLaw,Measure.map_apply (unitVector_measurable k) MeasurableSet.univ,
    preimage_univ,measure_univ]⟩

lemma cycle_preserves [NeZero k] (a : Fin k) :
    MeasurePreserving (cycleShift a) (simplexLaw k) (simplexLaw k) := by
  have hm : Measurable (cycleShift a) := Measurable.of_eval (fun i => measurable_pi_apply _)
  refine ⟨hm,?_⟩
  unfold simplexLaw
  rw [Measure.map_map hm (unitVector_measurable _)]
  have he : cycleShift a ∘ unitVector = unitVector ∘ cycleShift a := by
    funext x i; simp only [Function.comp_apply,unitVector,Pi.smul_apply,cycleShift.eq_def]
    congr 2
    exact (shift_total a x).symm
  rw [he,← Measure.map_map (unitVector_measurable _) hm,
    (show (Measure.pi (fun _ : Fin k => expMeasure 1)).map (cycleShift a) = _ from
      (iid_restrict (Equiv.addRight a) (Equiv.addRight a).injective).map_eq)]

lemma chord_probability [NeZero k] (s : ℝ) :
    1/(k:ℝ) ≤ (simplexLaw k).real (chord k s) := by
  let := simplex_probability k
  let A := fun a : Fin k => cycleShift a ⁻¹' chord k s
  have hall : (⋃ a, A a) = univ := eq_univ_of_forall fun x => mem_iUnion.mpr (cycle_chord x s)
  have he (a : Fin k) : (simplexLaw k).real (A a) = (simplexLaw k).real (chord k s) :=
    congrArg ENNReal.toReal ((cycle_preserves a).measure_preimage
      (chord_measurable k s).nullMeasurableSet)
  have ht := measureReal_iUnion_fintype_le (μ := simplexLaw k) A
  simp only [hall,probReal_univ,he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at ht
  exact (div_le_iff₀' (by exact_mod_cast NeZero.pos k : 0 < (k:ℝ))).mpr ht
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
variable {q k : ℕ} {r : ℝ}

lemma simplex_event (i : Fin (q+1)) {S : Set (Fin (q+1) → ℝ)} (hS : MeasurableSet S) :
    simplexLaw (q+1) S =
      radialMass q * volume (proportions q ∩ (insertTotal i 1 ⁻¹' S)) := by
  have h := exponential_simplex i (S.indicator 1) (measurable_one.indicator hS)
  rw [← lintegral_indicator_one hS,← (unit_preserves _).lintegral_comp (measurable_one.indicator hS),
    h]
  have hi : Measurable (insertTotal i 1) :=
    (insert_volume i).measurable.comp measurable_prodMk_left
  have he : (fun u => S.indicator (1 : (Fin (q+1) → ℝ) → ℝ≥0∞) (insertTotal i 1 u)) =
      (insertTotal i 1 ⁻¹' S).indicator 1 := rfl
  rw [he,lintegral_indicator_one (hi hS),Measure.restrict_apply (hi hS),inter_comm]

def pressed (a : Fin k) (s r : ℝ) :=
  {x : Fin k → ℝ | ∑ j, x j = 1 ∧ ∀ i : Fin k, 0 ≤ s * (prefixMass x i.val -
    (r * (i.val / (k:ℝ)) + if a.val < i.val then 1-r else 0))}

lemma pressed_measurable (a : Fin k) (s r : ℝ) : MeasurableSet (pressed a s r) := by
  apply MeasurableSet.inter (measurableSet_eq_fun
    (Finset.measurable_fun_sum _ fun j _ => measurable_pi_apply j) measurable_const)
  apply measurableSet_setOfPred.mpr
  exact Measurable.forall fun i => measurableSet_setOfPred.mp (measurableSet_le measurable_const
    (measurable_const.mul ((prefix_measurable _ _).sub measurable_const)))

lemma contraction_prefix (a : Fin (q+1)) (r : ℝ) (u : Fin q → ℝ) (m : ℕ) :
    prefixMass (insertTotal a 1 (r • u)) m =
      r * prefixMass (insertTotal a 1 u) m + if a.val < m then 1-r else 0 := by
  have he (i) : insertTotal a 1 (r • u) i = r * insertTotal a 1 u i +
      if i = a then 1-r else 0 := by
    revert i
    rw [Fin.forall_iff_succAbove a]
    simp [insertTotal,← Finset.mul_sum];ring
  unfold prefixMass
  rw [Finset.mul_sum,← show (∑ i : Fin (q+1), if i = a then
    (if i.val < m then 1-r else 0) else 0) = if a.val < m then 1-r else 0 by simp,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [he]
  split_ifs <;> ring

lemma contraction_event (a : Fin (q+1)) (s : ℝ) (hr : 0 < r) (hr' : r ≤ 1)
    (u : Fin q → ℝ) (hu : u ∈ proportions q) (hx : insertTotal a 1 u ∈ chord (q+1) s) :
    r • u ∈ proportions q ∩ (insertTotal a 1 ⁻¹' pressed a s r) := by
  refine ⟨⟨fun i => mul_nonneg hr.le (hu.1 i),?_⟩,insert_sum _ _ _,fun i => ?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hu.2 hr.le).trans (by rwa [mul_one])
  · have h := hx i
    rw [insert_sum,mul_one] at h
    rw [contraction_prefix]
    exact (mul_nonneg hr.le h).trans (le_of_eq (by ring))

lemma pressed_probability (a : Fin (q+1)) (s : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
    r^q * (1/((q+1:ℕ):ℝ)) ≤ (simplexLaw (q+1)).real (pressed a s r) := by
  let := simplex_probability (q+1)
  let A := proportions q ∩ (insertTotal a 1 ⁻¹' chord (q+1) s)
  let B := proportions q ∩ (insertTotal a 1 ⁻¹' pressed a s r)
  have hi : Measurable (insertTotal a 1) :=
    (insert_volume a).measurable.comp measurable_prodMk_left
  have ha := (proportions_measurable q).inter (hi (chord_measurable _ s))
  have hb := (proportions_measurable q).inter (hi (pressed_measurable a s r))
  have h : ENNReal.ofReal (r^q) * volume A ≤ volume B := by
    rw [← lintegral_indicator_one hb,scaling_integral hr (B.indicator 1)
      (measurable_one.indicator hb),Fintype.card_fin,← lintegral_indicator_one ha]
    apply mul_le_mul_right
    apply lintegral_mono
    intro u
    change A.indicator 1 u ≤ B.indicator (1 : (Fin q → ℝ) → ℝ≥0∞) (r • u)
    by_cases hu : u ∈ A
    · rw [indicator_of_mem hu,indicator_of_mem (show r • u ∈ B from contraction_event a s hr hr' u hu.1 hu.2)]
      exact le_rfl
    · rw [indicator_of_notMem hu]
      exact zero_le
  have hm : ENNReal.ofReal (r^q) * simplexLaw (q+1) (chord (q+1) s) ≤
      simplexLaw (q+1) (pressed a s r) := by
    rw [simplex_event a (chord_measurable _ _),simplex_event a (pressed_measurable _ _ _),
      mul_left_comm]
    exact mul_le_mul_right h _
  have he := ENNReal.toReal_mono (measure_ne_top _ _) hm
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at he
  exact (mul_le_mul_of_nonneg_left (chord_probability s) (by positivity)).trans he

def chordScale (k : ℕ) := 1 - 2/(k:ℝ)

lemma chordScale_bounds (hk : 4 ≤ k) : 0 < chordScale k ∧ chordScale k ≤ 1 := by
  have h : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  unfold chordScale
  constructor
  · rw [sub_pos,div_lt_iff₀ hp];linarith
  · exact sub_le_self _ (by positivity)

lemma chordScale_pow (hk : 4 ≤ k) :
    Real.exp (-4) ≤ chordScale k ^ (k-1) := by
  obtain ⟨hr,hr'⟩ := chordScale_bounds hk
  have h : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  have he : -(4/(k:ℝ)) ≤ Real.log (chordScale k) := by
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos hr)
    rw [← sub_nonneg,sub_right_comm,sub_nonneg,inv_le_iff_one_le_mul₀ hr,chordScale]
    field_simp;linarith
  rw [← Real.exp_log (pow_pos hr (k-1)),Real.exp_le_exp, Real.log_pow]
  calc
    _ = (k:ℝ)*(-(4/(k:ℝ))) := by field_simp
    _ ≤ ((k-1:ℕ):ℝ)*(-(4/(k:ℝ))) := by
      exact mul_le_mul_of_nonpos_right (by exact_mod_cast Nat.sub_le k 1) (by simp; positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

lemma pressed_lower (hk : 4 ≤ k) (a : Fin k) (s : ℝ) :
    Real.exp (-4) / k ≤ (simplexLaw k).real (pressed a s (chordScale k)) := by
  cases k with
  | zero => omega
  | succ q =>
    obtain ⟨hr,hr'⟩ := chordScale_bounds hk
    refine le_trans ?_ (pressed_probability a s hr hr')
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_right (chordScale_pow hk) (by positivity)
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
variable {k : ℕ} [NeZero k]

def lastSlot (k : ℕ) [NeZero k] : Fin k := ⟨k-1, Nat.sub_lt (NeZero.pos k) one_pos⟩

def reserve (k i : ℕ) (D U : ℝ) :=
  (if i = 0 then 0 else D) - if i = k then U else 0

def pairLoss (D U : ℝ) (x y : Fin k → ℝ) (i : ℕ) :=
  D * prefixMass x i - U * prefixMass y i

lemma pressed_pair {D U : ℝ} (hD : 0 ≤ D) (hU : 0 ≤ U)
    {x y : Fin k → ℝ} (hx : x ∈ pressed 0 1 (chordScale k))
    (hy : y ∈ pressed (lastSlot k) (-1) (chordScale k)) (i : ℕ) (hi : i ≤ k) :
    chordScale k * (i/(k:ℝ)) * (D-U) + (1-chordScale k)*reserve k i D U ≤
      pairLoss D U x y i := by
  by_cases h : i = 0
  · simp [h,pairLoss,prefix_zero,reserve,NeZero.ne' k]
  rcases hi.eq_or_lt with he|he
  · subst i
    have hp : (k:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
    rw [pairLoss,prefix_full,prefix_full,hx.1,hy.1,div_self hp,reserve,ite_eq_right h,ite_eq_left rfl]
    exact le_of_eq (by ring)
  have h₁ := hx.2 ⟨i,he⟩
  have h₂ := hy.2 ⟨i,he⟩
  rw [ite_eq_left (show (0 : Fin k).val < (⟨i,he⟩ : Fin k).val from Nat.pos_of_ne_zero h),
    one_mul,sub_nonneg] at h₁
  rw [ite_eq_right (show ¬(lastSlot k).val < (⟨i,he⟩ : Fin k).val by unfold lastSlot;simp;omega),
    add_zero,neg_one_mul,neg_nonneg,sub_nonpos] at h₂
  rw [pairLoss,reserve,ite_eq_right h,ite_eq_right he.ne]
  linarith [mul_le_mul_of_nonneg_left h₁ hD,mul_le_mul_of_nonneg_left h₂ hU]

def fourLaw (k : ℕ) := Measure.pi (fun _ : Fin 4 => simplexLaw k)

lemma four_probability (k : ℕ) : IsProbabilityMeasure (fourLaw k) := by
  let := simplex_probability k
  unfold fourLaw;infer_instance

def pressGroup (k : ℕ) [NeZero k] (j : Fin 4) :=
  if j = 0 ∨ j = 2 then pressed (0 : Fin k) 1 (chordScale k)
    else pressed (lastSlot k) (-1) (chordScale k)

def goodTotals (k : ℕ) (t : Fin 4 → ℝ) :=
  (∀ j, (k:ℝ) ≤ t j ∧ t j ≤ 3*k) ∧ 0 ≤ t 0 - t 1 + (t 2 - t 3)

def interleaved (t : Fin 4 → ℝ) (x : Fin 4 → Fin k → ℝ) (m : ℕ) :=
  pairLoss (t 0) (t 1) (x 0) (x 1) ((m+1)/2) +
  pairLoss (t 2) (t 3) (x 2) (x 3) (m/2)

def staysUp (k : ℕ) (t : Fin 4 → ℝ) :=
  {x : Fin 4 → Fin k → ℝ | ∀ m : ℕ, m ≤ 2*k → 0 ≤ interleaved t x m}

lemma measurable_staysUp (k : ℕ) (t : Fin 4 → ℝ) : MeasurableSet (staysUp k t) := by
  have hm (i j : Fin 4) (m : ℕ) : Measurable (fun x : Fin 4 → Fin k → ℝ =>
      pairLoss (t i) (t j) (x i) (x j) m) :=
    (measurable_const.mul ((prefix_measurable _ _).comp (measurable_pi_apply _))).sub
      (measurable_const.mul ((prefix_measurable _ _).comp (measurable_pi_apply _)))
  exact measurableSet_setOfPred.mpr (Measurable.forall fun m => measurable_const.imp
    (measurableSet_setOfPred.mp (measurableSet_le measurable_const
      ((hm 0 1 _).add (hm 2 3 _)))))

lemma reserve_even {t : Fin 4 → ℝ} (ht : goodTotals k t) (i : ℕ) :
    0 ≤ reserve k i (t 0) (t 1) + reserve k i (t 2) (t 3) := by
  have hp := NeZero.pos k
  unfold reserve
  split_ifs <;> first | omega | linarith [ht.2,(ht.1 0).1,(ht.1 2).1]

omit [NeZero k] in
lemma reserve_odd {t : Fin 4 → ℝ} (ht : goodTotals k t) (hk : 4 ≤ k) {i : ℕ} (hi : i < k) :
    (k:ℝ) ≤ reserve k (i+1) (t 0) (t 1) + reserve k i (t 2) (t 3) := by
  unfold reserve
  split_ifs <;> first | contradiction | omega | linarith [ht.2,(ht.1 0).1,(ht.1 2).1,(ht.1 3).1]

lemma pressed_staysUp (hk : 4 ≤ k) {t : Fin 4 → ℝ} (ht : goodTotals k t) :
    Set.pi univ (pressGroup k) ⊆ staysUp k t := by
  intro x hx m hm
  have h (j : Fin 4) := hx j (mem_univ _)
  have hn (j) := (Nat.cast_nonneg (α := ℝ) _).trans (ht.1 j).1
  have ho := pressed_pair (hn 0) (hn 1) (x := x 0) (y := x 1)
    (by simpa [pressGroup] using h 0) (by simpa [pressGroup] using h 1)
    ((m+1)/2) (by omega)
  have he := pressed_pair (hn 2) (hn 3) (x := x 2) (y := x 3)
    (by simpa [pressGroup] using h 2) (by simpa [pressGroup] using h 3)
    (m/2) (by omega)
  refine le_trans ?_ (add_le_add ho he)
  obtain ⟨hr,hr'⟩ := chordScale_bounds hk
  have hp : (0:ℝ) < k := by exact_mod_cast NeZero.pos k
  have hb := mul_nonneg (show 0 ≤ chordScale k * (((m/2:ℕ):ℝ)/k) by positivity) ht.2
  rcases (show (m+1)/2 = m/2 ∨ (m+1)/2 = m/2+1 by omega) with h'|h'
  · rw [h']
    linarith [mul_nonneg (sub_nonneg.mpr hr') (reserve_even ht (m/2))]
  · rw [h',Nat.cast_add,Nat.cast_one]
    have hres := mul_le_mul_of_nonneg_left (reserve_odd ht hk (i := m/2) (by omega))
      (sub_nonneg.mpr hr')
    have hbonus : (1 - chordScale k)*(k:ℝ) = 2 := by unfold chordScale;field_simp;ring
    have hd : -2 ≤ (t 0 - t 1)/(k:ℝ) := by
      rw [le_div_iff₀ hp];linarith [(ht.1 0).1,(ht.1 1).2]
    have hd' := mul_le_mul_of_nonneg_left hd hr.le
    simp only [div_eq_mul_inv] at hb hd' ⊢
    linarith

lemma chordPush (hk : 4 ≤ k) {t : Fin 4 → ℝ} (ht : goodTotals k t) :
    Real.exp (-16) / (k:ℝ)^4 ≤ (fourLaw k).real (staysUp k t) := by
  let := simplex_probability k
  let := four_probability k
  apply le_trans _ (measureReal_mono (pressed_staysUp hk ht))
  have hl (j : Fin 4) : Real.exp (-4) / k ≤ (simplexLaw k).real (pressGroup k j) := by
    unfold pressGroup;split <;> apply pressed_lower hk
  rw [Measure.real,fourLaw,Measure.pi_pi,ENNReal.toReal_prod]
  have he : Real.exp (-16) / (k:ℝ)^4 = ∏ _j : Fin 4, Real.exp (-4) / k := by
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,div_pow,← Real.exp_nat_mul]
    norm_num
  rw [he]
  change (∏ _j : Fin 4, Real.exp (-4) / k) ≤ ∏ j, (simplexLaw k).real (pressGroup k j)
  gcongr with j
  exact hl j

lemma slicePenalty (hk : 4 ≤ k) {t : Fin 4 → ℝ} (ht : goodTotals k t)
    {S : Set (Fin 4 → Fin k → ℝ)} {α : ℝ} (h : (fourLaw k).real S ≤ α) :
    (fourLaw k).real (staysUp k t ∩ S) ≤
      Real.exp 16 * (k:ℝ)^4 * α * (fourLaw k).real (staysUp k t) := by
  let := four_probability k
  have hp : (0:ℝ) < k := by exact_mod_cast NeZero.pos k
  have ha := measureReal_nonneg.trans h
  apply le_trans (measureReal_mono inter_subset_right)
  apply le_trans h
  apply le_trans _ (mul_le_mul_of_nonneg_left (chordPush hk ht) (by positivity))
  rw [Real.exp_neg]
  exact le_of_eq (by field_simp)
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
variable {q : ℕ}

def fixedVolume (q : ℕ) (t : ℝ) := ENNReal.ofReal (t^q) * volume (proportions q)
def sectionMass (q : ℕ) (t : Fin 4 → ℝ) := ∏ j, fixedVolume q (t j)

lemma sectionMass_bounds {t : Fin 4 → ℝ} (ht : ∀ j, 0 < t j) (q : ℕ) :
    sectionMass q t ≠ 0 ∧ sectionMass q t ≠ ⊤ := by
  obtain ⟨hv,hv'⟩ := simplex_volume_bounds q
  unfold sectionMass fixedVolume
  exact ⟨Finset.prod_ne_zero_iff.mpr (fun j _ => mul_ne_zero
    (ENNReal.ofReal_pos.mpr (pow_pos (ht _) _)).ne' hv),
    ENNReal.prod_ne_top (fun j _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv')⟩

def allowed (a : Fin (q+1)) (t : ℝ) := {u : Fin q → ℝ | 0 ≤ insertTotal a t u}

def normalizeFree (a : Fin (q+1)) (t : ℝ) (u : Fin q → ℝ) := t⁻¹ • insertTotal a t u

lemma normalizeFree_measurable (a : Fin (q+1)) (t : ℝ) : Measurable (normalizeFree a t) :=
  (show Measurable (insertTotal a t) from (insert_volume a).measurable.comp measurable_prodMk_left).const_smul t⁻¹

lemma allowed_measurable (a : Fin (q+1)) (t : ℝ) : MeasurableSet (allowed a t) :=
  ((insert_volume a).measurable.comp measurable_prodMk_left) (orthant_measurable _)

lemma allowed_scale (a : Fin (q+1)) {t : ℝ} (ht : 0 < t) (u : Fin q → ℝ) :
    t • u ∈ allowed a t ↔ u ∈ proportions q := by
  change 0 ≤ insertTotal a t (t • u) ↔ _
  rw [insert_smul,← show 0 ≤ insertTotal a 1 u ↔ u ∈ proportions q from insert_nonneg_iff a 1 u]
  exact forall_congr' fun j => mul_nonneg_iff_of_pos_left ht

lemma free_mass (a : Fin (q+1)) {t : ℝ} (ht : 0 < t) {S : Set (Fin (q+1) → ℝ)}
    (hS : MeasurableSet S) :
    volume (normalizeFree a t ⁻¹' S ∩ allowed a t) = fixedVolume q t * simplexLaw (q+1) S := by
  have hm := ((normalizeFree_measurable a t) hS).inter (allowed_measurable a t)
  have hi : Measurable (insertTotal a 1) :=
    (insert_volume a).measurable.comp measurable_prodMk_left
  have he : (fun u : Fin q → ℝ => (normalizeFree a t ⁻¹' S ∩ allowed a t).indicator
      (1 : (Fin q → ℝ) → ℝ≥0∞) (t • u)) = (proportions q ∩ insertTotal a 1 ⁻¹' S).indicator 1 := by
    funext u
    simp only [indicator,mem_inter_iff,mem_preimage,allowed_scale _ ht,normalizeFree,
      insert_smul,inv_smul_smul₀ ht.ne',and_comm,Pi.one_apply]
  rw [← lintegral_indicator_one hm,scaling_integral ht _ (measurable_one.indicator hm),
    Fintype.card_fin,he,lintegral_indicator_one ((proportions_measurable q).inter (hi hS)),
    fixedVolume,simplex_event a hS,← mul_assoc, mul_assoc _ (volume (proportions q)),
    mul_comm (volume (proportions q)) (radialMass q), simplex_mass, mul_one]

def freeRegion (a : Fin 4 → Fin (q+1)) (t : Fin 4 → ℝ) :=
  Set.pi univ (fun j => allowed (a j) (t j))

def normalizedFour (a : Fin 4 → Fin (q+1)) (t : Fin 4 → ℝ) (u : Fin 4 → Fin q → ℝ) :=
  fun j => normalizeFree (a j) (t j) (u j)

lemma normalizedFour_measurable (a : Fin 4 → Fin (q+1)) (t : Fin 4 → ℝ) :
    Measurable (normalizedFour a t) :=
  Measurable.of_eval fun j => (normalizeFree_measurable _ _).comp (measurable_pi_apply j)

lemma four_preserves (a : Fin 4 → Fin (q+1)) {t : Fin 4 → ℝ} (ht : ∀ j, 0 < t j) :
    MeasurePreserving (normalizedFour a t)
      ((sectionMass q t)⁻¹ • volume.restrict (freeRegion a t)) (fourLaw (q+1)) := by
  let := simplex_probability (q+1)
  have hm := normalizedFour_measurable a t
  refine ⟨hm,(Measure.pi_eq ?_).symm⟩
  intro s hs
  have he : normalizedFour a t ⁻¹' (Set.pi univ s) =
      Set.pi univ (fun j => normalizeFree (a j) (t j) ⁻¹' s j) := rfl
  obtain ⟨hz,hf⟩ := sectionMass_bounds ht q
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply (hm (MeasurableSet.univ_pi hs)),he,freeRegion,← Set.pi_inter_distrib,
    volume_pi_pi]
  simp_rw [free_mass _ (ht _) (hs _)]
  unfold sectionMass at *
  rw [Finset.prod_mul_distrib,← mul_assoc,ENNReal.inv_mul_cancel hz hf,one_mul]

lemma simplexSlice (a : Fin 4 → Fin (q+1)) {t : Fin 4 → ℝ} (ht : ∀ j, 0 < t j)
    (f : (Fin 4 → Fin (q+1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ u in freeRegion a t, f (normalizedFour a t u) ∂volume) =
      sectionMass q t * ∫⁻ x, f x ∂fourLaw (q+1) := by
  obtain ⟨hz,hf'⟩ := sectionMass_bounds ht q
  rw [← (four_preserves a ht).lintegral_comp hf,lintegral_smul_measure,smul_eq_mul,
    ← mul_assoc,ENNReal.mul_inv_cancel hz hf',one_mul]

lemma prefix_scaled {k : ℕ} (x : Fin k → ℝ) (r : ℝ) (m : ℕ) :
    prefixMass (r • x) m = r * prefixMass x m := by
  rw [prefixMass,prefixMass,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> simp

def rawLoss {k : ℕ} (x : Fin 4 → Fin k → ℝ) (m : ℕ) :=
    (prefixMass (x 0) ((m+1)/2) - prefixMass (x 1) ((m+1)/2)) +
    (prefixMass (x 2) (m/2) - prefixMass (x 3) (m/2))

def restoreFour (a : Fin 4 → Fin (q+1)) (t : Fin 4 → ℝ) (u : Fin 4 → Fin q → ℝ) :=
  fun j => insertTotal (a j) (t j) (u j)

lemma restore_normalized (a : Fin 4 → Fin (q+1)) {t : Fin 4 → ℝ} (ht : ∀ j, 0 < t j)
    (u : Fin 4 → Fin q → ℝ) :
    (fun j => t j • normalizedFour a t u j) = restoreFour a t u := by
  funext j
  exact smul_inv_smul₀ (ht _).ne' _

lemma raw_normalized (a : Fin 4 → Fin (q+1)) {t : Fin 4 → ℝ} (ht : ∀ j, 0 < t j)
    (u : Fin 4 → Fin q → ℝ) (m : ℕ) :
    rawLoss (restoreFour a t u) m = interleaved t (normalizedFour a t u) m := by
  rw [← restore_normalized a ht]
  simp only [rawLoss,prefix_scaled,interleaved,pairLoss]

lemma winning_slice (a : Fin 4 → Fin (q+1)) {t : Fin 4 → ℝ} (ht : ∀ j, 0 < t j)
    (f : (Fin 4 → Fin (q+1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ u in freeRegion a t, if ∀ m, m ≤ 2*(q+1) → 0 ≤ rawLoss (restoreFour a t u) m
      then f (restoreFour a t u) else 0 ∂volume) =
      sectionMass q t * ∫⁻ x in staysUp (q+1) t, f (fun j => t j • x j) ∂fourLaw (q+1) := by
  have hm : Measurable (fun x : Fin 4 → Fin (q+1) → ℝ => f (fun j => t j • x j)) :=
    hf.comp (Measurable.of_eval fun j => (measurable_pi_apply j).const_smul (t j))
  rw [← lintegral_indicator (measurable_staysUp _ _),
    ← simplexSlice a ht _ (hm.indicator (measurable_staysUp _ _))]
  apply lintegral_congr
  intro u
  simp only [indicator,staysUp,mem_ofPred,raw_normalized a ht,restore_normalized a ht]
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
variable {k q : ℕ}

lemma prefix_next (x : Fin k → ℝ) (i : Fin k) :
    prefixMass x (i.val+1) = prefixMass x i.val + x i := by
  have he : (∑ j : Fin k, if j = i then x j else 0) = x i := by simp
  rw [prefixMass,prefixMass,← he,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> first | omega | ring

lemma prefix_bounds {x : Fin k → ℝ} (hx : 0 ≤ x) (m : ℕ) :
    0 ≤ prefixMass x m ∧ prefixMass x m ≤ ∑ j, x j := by
  constructor
  · exact Finset.sum_nonneg fun i _ => ite_nonneg (hx i) le_rfl
  · exact Finset.sum_le_sum fun i _ => by split;exact le_rfl;exact hx i

def height (a : ℝ) (D U : Fin k → ℝ) (m : ℕ) :=
  a - prefixMass D m + prefixMass U m

lemma height_next (a : ℝ) (D U : Fin k → ℝ) (i : Fin k) :
    height a D U (i.val+1) = height a D U i.val - D i + U i := by
  rw [height,height,prefix_next,prefix_next]
  ring

def interior (a : ℝ) (D U : Fin (q+1) → ℝ) : Slots q → ℝ
  | .inl i => height a D U i.val - D i
  | .inr j => height a D U (j.val+1)

lemma interior_measurable (a : ℝ) :
    Measurable (Function.uncurry (interior (q := q) a)) := by
  have hm (m : ℕ) : Measurable fun x : (Fin (q+1) → ℝ) × (Fin (q+1) → ℝ) =>
      height a x.1 x.2 m :=
    (measurable_const.sub ((prefix_measurable _ _).comp measurable_fst)).add
      ((prefix_measurable _ _).comp measurable_snd)
  apply Measurable.of_eval
  rintro (i|j)
  · exact (hm _).sub ((measurable_pi_apply i).comp measurable_fst)
  · exact hm _

lemma before_interior (a : ℝ) (D U : Fin (q+1) → ℝ) (i : Fin (q+1)) :
    beforePeak a (interior a D U) i = height a D U i.val := by
  cases i using Fin.cases with
  | zero => simp [beforePeak,height,prefix_zero]
  | succ i => simp [beforePeak,interior]

lemma down_interior (a : ℝ) (D U : Fin (q+1) → ℝ) :
    downSteps a (interior a D U) = D := by
  funext i
  rw [downSteps,before_interior,interior,sub_sub_cancel]

lemma up_interior {a b : ℝ} {D U : Fin (q+1) → ℝ} (h : (∑ j, D j) - (∑ j, U j) = a-b) :
    upSteps b (interior a D U) = U := by
  funext i
  have he : height a D U (i.val+1) =
      Fin.lastCases (motive := fun _ => ℝ) b (fun j => interior a D U (.inr j)) i := by
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.lastCases_last,Fin.val_last,height,prefix_full,prefix_full]
      linarith
    | cast j => simp [interior]
  rw [upSteps,← he,height_next,interior]
  ring

lemma height_peak (a b : ℝ) (z : Slots q → ℝ) (i : Fin (q+1)) :
    height a (downSteps a z) (upSteps b z) i.val = beforePeak a z i := by
  induction i using Fin.induction with
  | zero => simp [height,prefix_zero,beforePeak]
  | succ j ih =>
    rw [Fin.val_succ,← Fin.val_castSucc j,height_next,ih]
    simp [downSteps,upSteps,beforePeak]

lemma interior_steps (a b : ℝ) (z : Slots q → ℝ) :
    interior a (downSteps a z) (upSteps b z) = z := by
  funext i
  cases i with
  | inl i => rw [interior,height_peak,downSteps,sub_sub_cancel]
  | inr j => rw [interior,← Fin.val_succ j,height_peak];simp [beforePeak]

lemma valley_lower (a : ℝ) {D U : Fin (q+1) → ℝ} (hd : 0 ≤ D) (hu : 0 ≤ U)
    (i : Fin (q+1)) : a - (∑ j, D j) ≤ interior a D U (.inl i) := by
  have he := (prefix_bounds hd (i.val+1)).2
  rw [prefix_next] at he
  rw [interior,height]
  linarith [(prefix_bounds hu i.val).1]

lemma segment_rebuild (a b : ℝ) (i : Fin (q+1))
    (f : (Slots q → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂volume) =
      ∫⁻ t : ℝ, ∫⁻ d : Fin q → ℝ, ∫⁻ u : Fin q → ℝ,
        f (interior a (insertTotal i t d) (insertTotal (Fin.last q) (t-(a-b)) u))
          ∂volume ∂volume ∂volume := by
  have h := segmentCoords a b i (f ∘ Function.uncurry (interior a))
    (hf.comp (interior_measurable a))
  simpa only [Function.comp_apply,Function.uncurry_apply_pair,interior_steps] using h
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
variable {q : ℕ}

abbrev FreePair (q : ℕ) := ℝ × (Fin q → ℝ) × (Fin q → ℝ)

def freeDown (q : ℕ) := fun y : FreePair q => (y.1,y.2.1)
def freeUp (q : ℕ) (a b : ℝ) := fun y : FreePair q => (y.1-(a-b),y.2.2)

def recoverPair (a b : ℝ) : FreePair q → Slots q → ℝ :=
  Function.uncurry (interior a) ∘ (fun y =>
    ((Function.uncurry (insertTotal (Fin.last q)) ∘ freeDown q) y,
     (Function.uncurry (insertTotal (Fin.last q)) ∘ freeUp q a b) y))

lemma recoverPair_measurable (a b : ℝ) : Measurable (recoverPair (q := q) a b) := by
  have hg : Measurable (freeDown q) := measurable_fst.prodMk measurable_snd.fst
  have hh : Measurable (freeUp q a b) := (measurable_fst.sub measurable_const).prodMk measurable_snd.snd
  have hi := (insert_volume (Fin.last q)).measurable
  exact (interior_measurable a).comp ((hi.comp hg).prodMk (hi.comp hh))

lemma integral_recoverPair (a b : ℝ) (f : (Slots q → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y : FreePair q, f (recoverPair a b y) ∂volume) = ∫⁻ z, f z ∂volume := by
  have he : Measurable fun y : FreePair q => f (recoverPair a b y) :=
    hf.comp (recoverPair_measurable a b)
  rw [segment_rebuild a b (Fin.last q) f hf,Measure.volume_eq_prod,lintegral_prod _ he.aemeasurable]
  apply lintegral_congr
  intro t
  have hg : Measurable (fun y : (Fin q → ℝ) × (Fin q → ℝ) => f (recoverPair a b (t,y))) :=
    he.comp measurable_prodMk_left
  exact lintegral_prod _ hg.aemeasurable

lemma pair_preserves (a b : ℝ) : MeasurePreserving (recoverPair (q := q) a b) volume volume := by
  have hm := recoverPair_measurable (q := q) a b
  refine ⟨hm,Measure.ext_of_lintegral _ (fun f hf => ?_)⟩
  rw [lintegral_map hf hm,integral_recoverPair a b f hf]

def groupPairs {α : Type} [MeasurableSpace α] (u : Fin 4 → α) : Fin 2 → α × α :=
  MeasurableEquiv.finTwoArrow.symm ((u 0,u 1),(u 2,u 3))

lemma group_preserves (α : Type) [MeasureSpace α] [SigmaFinite (volume : Measure α)] :
    MeasurePreserving (groupPairs (α := α)) volume volume := by
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  have h₁ := volume_preserving_arrowCongr' e.symm (MeasurableEquiv.refl α)
    (MeasurePreserving.id _)
  have h₂ := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => α)
  have h₃ := volume_preserving_finTwoArrow α
  have h₄ := (volume_preserving_finTwoArrow (α × α)).symm _
  exact h₄.comp ((h₃.prod h₃).comp (h₂.comp h₁))

abbrev TwoSegments (q : ℕ) := (Slots q → ℝ) × (Slots q → ℝ)
abbrev FreeFour (q : ℕ) := (Fin 2 → ℝ) × (Fin 4 → Fin q → ℝ)

def pairedInterior (a b : Fin 2 → ℝ) (y : FreeFour q) : TwoSegments q :=
  (recoverPair (a 0) (b 0) (y.1 0,y.2 0,y.2 1),
   recoverPair (a 1) (b 1) (y.1 1,y.2 2,y.2 3))

lemma paired_preserves (a b : Fin 2 → ℝ) :
    MeasurePreserving (pairedInterior (q := q) a b) volume volume := by
  have h₁ := (MeasurePreserving.id (volume : Measure (Fin 2 → ℝ))).prod
    (group_preserves (Fin q → ℝ))
  have h₂ := (volume_measurePreserving_arrowProdEquivProdArrow ℝ
    ((Fin q → ℝ) × (Fin q → ℝ)) (Fin 2)).symm _
  have h₃ := volume_preserving_pi (f := fun i => recoverPair (q := q) (a i) (b i))
    (fun i => pair_preserves (a i) (b i))
  have h₄ := volume_preserving_finTwoArrow (Slots q → ℝ)
  exact h₄.comp (h₃.comp (h₂.comp h₁))

def profileTotals (a b d : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![d 0, d 0 - (a 0 - b 0), d 1, d 1 - (a 1 - b 1)]

def rebuild (a : Fin 2 → ℝ) (x : Fin 4 → Fin (q+1) → ℝ) : TwoSegments q :=
  (interior (a 0) (x 0) (x 1),interior (a 1) (x 2) (x 3))

def eliminateLast (q : ℕ) := fun _ : Fin 4 => Fin.last q

lemma paired_integral (a b : Fin 2 → ℝ) (f : TwoSegments q → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂volume) = ∫⁻ d, ∫⁻ u, f (rebuild a (restoreFour (eliminateLast q)
      (profileTotals a b d) u)) ∂volume ∂volume := by
  have hp := paired_preserves (q := q) a b
  rw [← hp.lintegral_comp hf]
  exact lintegral_prod _ (hf.comp hp.measurable).aemeasurable

end Gaps

end LatticePaths
