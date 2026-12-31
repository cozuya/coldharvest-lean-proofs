module
public import Mathlib
public import QuakeTiming.Foundations
@[expose] public section
noncomputable section

namespace QuakeTiming

open MeasureTheory
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {P : Measure Ω} {P' : Measure Ω'}
variable {B : Ω → ℝ → ℝ} {B' : Ω' → ℝ → ℝ}
variable {h g : ℝ → ℝ}
open Filter Topology
variable {K : ℝ} {f u v q : ℝ → ℝ}
variable {z w : ℝ → ℝ}
open ProbabilityTheory
variable {X Z : Ω → ℝ}
open Forward
variable {p c : ℝ → ℝ} {T : ℝ}
variable {a b : ℕ → ℝ → ℝ}


namespace PastMap
variable {a b c d s k n : ℝ}

lemma cost_meas (hB : IsStationaryBackground P B) (hh : IsCurve h)
    (s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Measurable (cost B h s a b) :=
  (((mass_meas hB 0 s).add ((rate_meas hB 0).mul measurable_const)).add
    ((rate_meas hB s).mul measurable_const)).add (pair_meas hB (response_sol hh s ha hb).box.meas)

lemma cost_ge (hB : IsStationaryBackground P B) (hh : IsCurve h)
    (s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ω : Ω) :
    B ω 0*a + B ω s*b ≤ cost B h s a b ω := by
  have hi : 0 ≤ intervalMass B 0 s ω := integral_nonneg (hB.2.1 ω)
  unfold cost
  linarith [(response_sol hh s ha hb).source.pair_nn hB ω]

lemma cost_nn (hB : IsStationaryBackground P B) (hh : IsCurve h)
    (s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ω : Ω) : 0 ≤ cost B h s a b ω :=
  (add_nonneg (mul_nonneg (hB.2.1 _ _) ha) (mul_nonneg (hB.2.1 _ _) hb)).trans
    (cost_ge hB hh s ha hb ω)

variable [IsProbabilityMeasure P]

lemma cost_exp_int (hB : IsStationaryBackground P B) (hh : IsCurve h)
    (s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Integrable (fun ω => Real.exp (-cost B h s a b ω)) P :=
  exp_int (cost_meas hB hh s ha hb) (cost_nn hB hh s ha hb)

lemma cost_mono (hB : IsStationaryBackground P B) (hh : IsCurve h)
    (s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a ≤ c) (hbd : b ≤ d) :
    cost B h s a b ≤ᵐ[P] cost B h s c d := by
  have h1 := response_sol hh s ha hb
  have h2 := response_sol hh s (ha.trans hac) (hb.trans hbd)
  have h3 := Sol.mono hh (forcing_source hh s (ha.trans hac) (hb.trans hbd)) h1 h2
    (fun x => add_le_add (add_le_add_right (mul_le_mul_of_nonneg_right hac (hh.nn _)) _)
      (mul_le_mul_of_nonneg_right hbd (hh.nn _)))
  filter_upwards [pair_mono_ae hB h1.box.meas h1.int h2.box.meas h2.int h3] with ω hw
  exact add_le_add (add_le_add (add_le_add_right
    (mul_le_mul_of_nonneg_left hac (hB.2.1 ω 0)) _)
    (mul_le_mul_of_nonneg_left hbd (hB.2.1 ω s))) hw

lemma phi_mono (hB : IsStationaryBackground P B) (hh : IsCurve h)
    (s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a ≤ c) (hbd : b ≤ d) :
    phi P B h s c d ≤ phi P B h s a b := by
  apply integral_mono_ae (cost_exp_int hB hh s (ha.trans hac) (hb.trans hbd))
    (cost_exp_int hB hh s ha hb)
  filter_upwards [cost_mono hB hh s ha hb hac hbd] with ω hw
  exact Real.exp_le_exp.mpr (neg_le_neg hw)

lemma response_dist (hh : IsCurve h) (hs : 0 < s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a ≤ c) (hbd : b ≤ d) :
    (∫ x, response h s c d x) - (∫ x, response h s a b x) ≤
      area h / (1-area h) * (c-a+(d-b)) := by
  have hf := forcing_source hh s ha hb
  have hg := forcing_source hh s (ha.trans hac) (hb.trans hbd)
  have h1 := response_sol hh s ha hb
  have h2 := response_sol hh s (ha.trans hac) (hb.trans hbd)
  have h3 (x) : forcing h s a b x ≤ forcing h s c d x :=
    add_le_add (add_le_add_right (mul_le_mul_of_nonneg_right hac (hh.nn _)) _)
      (mul_le_mul_of_nonneg_right hbd (hh.nn _))
  have h4 := Sol.mono hh hg h1 h2 h3
  have hl := Sol.stability hh hg hf h2 h1
  simp_rw [fun x => abs_of_nonneg (sub_nonneg.mpr (h4 x)),
    fun x => abs_of_nonneg (sub_nonneg.mpr (h3 x))] at hl
  rw [integral_sub h2.int h1.int, integral_sub hg.int hf.int, forcing_total hh hs.le,
    forcing_total hh hs.le] at hl
  exact hl.trans_eq (by ring)

def Regular (P : Measure Ω) (B : Ω → ℝ → ℝ) (x : ℝ) :=
  RateTime P B x ∧ Integrable (fun ω => B ω x) P

lemma regular_ae (hB : IsStationaryBackground P B) : ∀ᵐ x : ℝ, Regular P B x := by
  obtain ⟨_,_,h⟩ := hB.2.2.1
  exact (ae_rate_time hB).and (h.mono fun x hx => hx.1)

lemma cost_int (hB : IsStationaryBackground P B) (hh : IsCurve h)
    (h0 : Regular P B 0) (h1 : Regular P B s) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Integrable (cost B h s a b) P := by
  have hi := (Source.seg 0 s).weighted hB
  rw [pairing_segment] at hi
  exact ((hi.add (h0.2.mul_const a)).add (h1.2.mul_const b)).add
    ((response_sol hh s ha hb).source.weighted hB)

lemma cost_total (hB : IsStationaryBackground P B) (hh : IsCurve h)
    (h0 : Regular P B 0) (h1 : Regular P B s) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ ω, cost B h s a b ω ∂P) = (∫ ω, intervalMass B 0 s ω ∂P) +
      (∫ ω, B ω 0 ∂P) * a + (∫ ω, B ω s ∂P) * b +
      (∫ ω, pairing B (response h s a b) ω ∂P) := by
  have hi := (Source.seg 0 s).weighted hB
  rw [pairing_segment] at hi
  have hj := h0.2.mul_const a
  have hk := h1.2.mul_const b
  have ht := integral_add' ((hi.add hj).add hk)
    ((response_sol hh s ha hb).source.weighted hB)
  rw [integral_add' (hi.add hj) hk, integral_add' hi hj, integral_mul_const,
    integral_mul_const] at ht
  exact ht

lemma cost_lipschitz (hB : IsStationaryBackground P B) (hh : IsCurve h)
    (hs : 0 < s) (h0 : Regular P B 0) (h1 : Regular P B s) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a b c d, 0 ≤ a → 0 ≤ b → a ≤ c → b ≤ d →
    (∫ ω, cost B h s c d ω ∂P) - (∫ ω, cost B h s a b ω ∂P) ≤ L * (c-a+(d-b)) := by
  obtain ⟨β,hβ,hm⟩ := mean_pair hB
  have hx : 0 ≤ ∫ ω, B ω 0 ∂P := integral_nonneg (fun ω => hB.2.1 _ _)
  have hy : 0 ≤ ∫ ω, B ω s ∂P := integral_nonneg (fun ω => hB.2.1 _ _)
  have hz := div_nonneg hh.area_nn (sub_nonneg.mpr hh.subcrit.le)
  refine ⟨(∫ ω, B ω 0 ∂P)+(∫ ω, B ω s ∂P)+β*(area h/(1-area h)),
    by positivity, fun a b c d ha hb hac hbd => ?_⟩
  have h3 := response_sol hh s ha hb
  have h4 := response_sol hh s (ha.trans hac) (hb.trans hbd)
  rw [cost_total hB hh h0 h1 (ha.trans hac) (hb.trans hbd),
    cost_total hB hh h0 h1 ha hb, hm _ h3.box.meas h3.int, hm _ h4.box.meas h4.int]
  linarith [mul_le_mul_of_nonneg_left (response_dist hh hs ha hb hac hbd) hβ.le,
    mul_nonneg hx (sub_nonneg.mpr hbd),mul_nonneg hy (sub_nonneg.mpr hac)]

end PastMap

namespace PastMap

def Quiet (B : Ω → ℝ → ℝ) (ω : Ω) := B ω =ᵐ[volume] (fun _ => 0)

def FloorAt (P : Measure Ω) (B : Ω → ℝ → ℝ) (x k : ℝ) :=
  ∀ᵐ ω ∂P, k ≤ B ω x ∨ Quiet B ω

variable {s e r n k : ℝ} [IsProbabilityMeasure P]

lemma Regular.quiet (hB : IsStationaryBackground P B) (hs : Regular P B s) :
    ∀ᵐ ω ∂P, Quiet B ω → B ω s = 0 := by
  filter_upwards [local_paths hB,hs.1] with ω hi hr
  intro hq
  have ht := mass_limit hi hr (fun n => by unfold Signed.width; positivity)
  apply tendsto_nhds_unique ht
  apply tendsto_const_nhds.congr
  intro n
  simp [intervalMass,integral_congr_ae (ae_restrict_of_ae (show B ω =ᵐ[volume] (fun _ => 0) from hq))]

omit [IsProbabilityMeasure P] [MeasurableSpace Ω] in
lemma quiet_cost {ω : Ω} (hw : Quiet B ω) (h0 : B ω 0 = 0) (h1 : B ω s = 0)
    (a b : ℝ) : cost B h s a b ω = 0 := by
  have hv : pairing B (response h s a b) ω = 0 := by
    rw [pairing, ← integral_zero ℝ ℝ (μ := volume)]
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    simp [hx]
  unfold Quiet at hw
  simp [cost,intervalMass,integral_congr_ae (ae_restrict_of_ae hw),hv,h0,h1]

lemma phi_drop (hB : IsStationaryBackground P B) (hh : IsCurve h)
    (h0 : Regular P B 0) (h1 : Regular P B s) (hf : FloorAt P B s k)
    {a b c d : ℝ} (hn : 0 ≤ n) (ha : 0 ≤ a) (hb : n ≤ b) (hac : a ≤ c) (hbd : b ≤ d) :
    phi P B h s a b - phi P B h s c d ≤
      Real.exp (-(k*n))*((∫ ω, cost B h s c d ω ∂P) - (∫ ω, cost B h s a b ω ∂P)) := by
  have hb' := hn.trans hb
  have h2 := cost_int hB hh h0 h1 ha hb'
  have h3 := cost_int hB hh h0 h1 (ha.trans hac) (hb'.trans hbd)
  have h4 := cost_exp_int hB hh s ha hb'
  have h5 := cost_exp_int hB hh s (ha.trans hac) (hb'.trans hbd)
  unfold phi
  rw [← integral_sub h4 h5, ← integral_sub h3 h2, ← integral_const_mul]
  apply integral_mono_ae (h4.sub h5) ((h3.sub h2).const_mul _)
  filter_upwards [hf,h0.quiet hB,h1.quiet hB,cost_mono hB hh s ha hb' hac hbd]
    with ω hw hw0 hw1 hm
  simp only [Pi.sub_apply]
  rcases hw with hx|hq
  · have h6 : k*n ≤ cost B h s a b ω :=
      (mul_le_mul hx hb hn (hB.2.1 _ _)).trans
        ((le_add_of_nonneg_left (mul_nonneg (hB.2.1 ω 0) ha)).trans (cost_ge hB hh _ ha hb' _))
    apply le_trans _ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg h6))
      (sub_nonneg.mpr hm))
    have h7 := mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (cost B h s a b ω - cost B h s c d ω))
      (Real.exp_pos (-cost B h s a b ω)).le
    rw [← Real.exp_add, sub_eq_add_neg, neg_add_cancel_left] at h7
    linarith
  · simp [quiet_cost (h := h) hq (hw0 hq) (hw1 hq)]

def contrast (P : Measure Ω) (B : Ω → ℝ → ℝ) (h : ℝ → ℝ) (s r n : ℝ) :=
  phi P B h s (n+2*r) 0 - 2 * phi P B h s (n+r) 1 + phi P B h s n 2

lemma contrast_bound [IsProbabilityMeasure P']
    (hB : IsStationaryBackground P B) (hB' : IsBackground P' B')
    (hh : IsCurve h) (hg : IsCurve (fun _ => 0))
    (hlaw : SameTiming P B h P' B' (fun _ => 0))
    (hs : 0 < s) (h0 : Regular P B 0) (h1 : Regular P B s)
    (he : 0 < e) (hlim : Tendsto h (𝓝[>] 0) (𝓝 e))
    (hr : h s = e*r) (hr' : r ∈ Set.Ioo (0:ℝ) 1) (hf : FloorAt P B s k) :
    ∃ K : ℝ, ∀ n : ℝ, 0 ≤ n →
      contrast P B h s r n ≤ K * Real.exp (-((k+h s)*n)) := by
  obtain ⟨L,hL,hl⟩ := cost_lipschitz hB hh hs h0 h1
  let γ := gap h s
  let C := invAmp e 2 + Real.exp (γ+e*r*2)/e
  refine ⟨2*L*C,fun n hn => ?_⟩
  have par : Range e γ r n := ⟨he,gap_nn hh hs,hr',hn⟩
  have eq := fun {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 2) =>
    reflected_masses hB hB' hh hg hlaw hs h0.1 h1.1 hlim hr par hz
  have hz0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 2 := by constructor <;> norm_num
  have hz1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 2 := by constructor <;> norm_num
  have hz2 : (2:ℝ) ∈ Set.Icc (0:ℝ) 2 := by constructor <;> norm_num
  let b := back e γ r n 2
  let c := front e γ r n 1
  let d := back e γ r n 1
  have hb : n ≤ b := par.boost hz2
  have hc : 0 ≤ c := (par.front_le hz1).1
  have hd : b ≤ d := sub_nonneg.mp (par.close hz1).1
  have hu (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 2) :
      phi P B h s (n+(2-z)*r) z ≤ phi P B h s 0 b := by
    rw [eq hz]
    exact phi_mono hB hh s le_rfl (hn.trans hb) (par.front_le hz).1
      (sub_nonneg.mp (par.close hz).1)
  have hbound : c-0+(d-b) ≤ C*Real.exp (-(e*r)*n) := by
    rw [sub_zero,show C = invAmp e 2 + Real.exp (γ+e*r*2)/e from rfl,add_mul]
    exact add_le_add (par.front_le hz1).2 (par.close hz1).2
  have hdiff := (phi_drop hB hh h0 h1 hf hn le_rfl hb hc hd).trans
    (mul_le_mul_of_nonneg_left ((hl _ _ _ _ le_rfl (hn.trans hb) hc hd).trans
      (mul_le_mul_of_nonneg_left hbound hL)) (Real.exp_pos _).le)
  have h2 := hu _ hz0
  have h3 := hu _ hz2
  have h4 : phi P B h s (n+(2-1)*r) 1 = phi P B h s c d := eq hz1
  norm_num at h2 h3 h4
  unfold contrast
  rw [hr,add_mul,neg_add,Real.exp_add,← neg_mul (e*r)]
  linarith

end PastMap

namespace PastMap
variable {s r a b c d t : ℝ}

lemma response_mix (hh : IsCurve h) (s : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∀ x, t*response h s a b x + (1-t)*response h s c d x ≤
      response h s (t*a+(1-t)*c) (t*b+(1-t)*d) x := by
  have h1 := ht.1
  have h2 := sub_nonneg.mpr ht.2
  apply Sol.mix hh (forcing_source hh _ (by positivity) (by positivity))
    (response_sol hh _ ha hb) (response_sol hh _ hc hd)
    (response_sol hh _ (by positivity) (by positivity)) h1 h2 (by ring)
  intro x
  unfold forcing
  exact le_of_eq (by ring)

lemma response_scale (hh : IsCurve h) (s : ℝ)
    (ha : 0 ≤ a) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∀ x, t*response h s a 0 x ≤ response h s (t*a) 0 x := by
  intro x
  have hi := response_mix hh s ha le_rfl le_rfl le_rfl ht x
  simp only [mul_zero,add_zero] at hi
  exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ht.2)
    ((response_sol hh s le_rfl le_rfl).box.nn _))).trans hi

def pastCharge (B : Ω → ℝ → ℝ) (h : ℝ → ℝ) (s a b : ℝ) :=
  pairing B (response h s a b)

variable [IsProbabilityMeasure P]

lemma charge_mix (hB : IsStationaryBackground P B) (hh : IsCurve h) (s : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∀ᵐ ω ∂P, t*pastCharge B h s a b ω + (1-t)*pastCharge B h s c d ω ≤
      pastCharge B h s (t*a+(1-t)*c) (t*b+(1-t)*d) ω := by
  have h1 := ht.1
  have h2 := sub_nonneg.mpr ht.2
  have hu := (response_sol hh s ha hb).source.scale h1
  have hv := (response_sol hh s hc hd).source.scale h2
  have hw := (response_sol hh s (add_nonneg (mul_nonneg h1 ha) (mul_nonneg h2 hc))
    (add_nonneg (mul_nonneg h1 hb) (mul_nonneg h2 hd))).source
  filter_upwards [pair_mono_ae hB (hu.add hv).meas (hu.add hv).int hw.meas hw.int
    (response_mix hh s ha hb hc hd ht),hu.pair_add hB hv] with ω hm he
  rw [he] at hm
  have eq (u : ℝ) (f : ℝ → ℝ) : pairing B (fun x => u*f x) ω = u*pairing B f ω := by
    unfold pairing
    rw [← integral_const_mul]
    simp_rw [mul_left_comm (B ω _) u]
  rw [eq,eq] at hm
  exact hm

lemma charge_vanish (hB : IsStationaryBackground P B) (hh : IsCurve h)
    (s : ℝ) {A : ℕ → ℝ} (ha : ∀ j, 1 ≤ A j) (ht : Tendsto A atTop atTop) :
    ∀ᵐ ω ∂P, Tendsto (fun j => pastCharge B h s (A j) 0 ω / A j) atTop (𝓝 0) := by
  have hn (j) := zero_lt_one.trans_le (ha j)
  have hv (j) := response_sol hh s (hn j).le le_rfl
  have hu := response_sol hh s zero_le_one le_rfl
  filter_upwards [pair_ae hB hu.box.meas hu.int] with ω hw
  let F := fun j x => B ω x * response h s (A j) 0 x / A j
  have hi : Tendsto (fun j => ∫ x, F j x) atTop (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun x => B ω x * response h s 1 0 x)
      (fun j => ?_) hw
    · intro j
      refine ae_of_all _ fun x => ?_
      have hb := hB.2.1 ω x
      have ht' : (A j)⁻¹ ∈ Set.Icc (0:ℝ) 1 :=
        ⟨_root_.inv_nonneg.mpr (hn j).le, inv_le_one_of_one_le₀ (ha j)⟩
      have h1 := response_scale hh s (hn j).le ht' x
      rw [inv_mul_cancel₀ (hn j).ne'] at h1
      unfold F
      rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg
        (mul_nonneg hb ((hv j).box.nn _)) (hn j).le),mul_div_assoc,div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left h1 hb
    · refine ae_of_all _ fun x => ?_
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((tendsto_const_nhds (x := B ω x)).div_atTop ht)
        (fun j => div_nonneg (mul_nonneg (hB.2.1 _ _) ((hv j).box.nn _)) (hn j).le)
        (fun j => div_le_div_of_nonneg_right
          (mul_le_of_le_one_right (hB.2.1 _ _) ((hv j).box.ub _)) (hn j).le)
    · exact (((hB.1.comp (measurable_const.prodMk measurable_id)).mul
        (hv j).box.meas).div_const _).aestronglyMeasurable
  simpa only [integral_zero,F,integral_div,pastCharge,pairing] using hi

lemma charge_slope (hB : IsStationaryBackground P B) (hh : IsCurve h)
    (s : ℝ) (hr : 0 < r) (ha : 0 ≤ a) :
    ∀ᵐ ω ∂P, cost B h s (a+2*r) 0 ω - cost B h s (a+r) 1 ω ≤
      r*B ω 0 - B ω s + r * (pastCharge B h s (a+2*r) 0 ω / (a+2*r)) := by
  let t := (a+r)/(a+2*r)
  have hn : 0 < a+2*r := by positivity
  have ht : t ∈ Set.Icc (0:ℝ) 1 := ⟨by unfold t; positivity,(div_le_one hn).mpr (by linarith)⟩
  have hl := charge_mix hB hh s hn.le le_rfl le_rfl le_rfl ht
  have he : t*(a+2*r) = a+r := div_mul_cancel₀ _ hn.ne'
  simp only [mul_zero,add_zero,he] at hl
  have h1 : ∀ᵐ ω ∂P, pastCharge B h s (a+r) 0 ω ≤ pastCharge B h s (a+r) 1 ω := by
    have hu := response_sol hh s (show 0 ≤ a+r by positivity) le_rfl
    have hv := response_sol hh s (show 0 ≤ a+r by positivity) zero_le_one
    apply pair_mono_ae hB hu.box.meas hu.int hv.box.meas hv.int
    apply Sol.mono hh (forcing_source hh _ (by positivity) zero_le_one) hu hv
    intro x; simp [forcing,hh.nn]
  filter_upwards [hl,h1] with ω hw hm
  have hz : 0 ≤ (1-t)*pastCharge B h s 0 0 ω :=
    mul_nonneg (sub_nonneg.mpr ht.2) ((response_sol hh s le_rfl le_rfl).source.pair_nn hB _)
  have ht' : t = 1-r/(a+2*r) := by unfold t; field_simp; ring
  rw [ht'] at hz
  rw [ht',sub_mul,one_mul,div_mul_eq_mul_div,mul_div_assoc] at hw
  unfold cost pastCharge at *
  linarith

end PastMap

namespace PastMap
variable {s r a : ℝ} [IsProbabilityMeasure P]

def secondDiff (B : Ω → ℝ → ℝ) (h : ℝ → ℝ) (s r a : ℝ) (ω : Ω) :=
  Real.exp (-cost B h s (a+2*r) 0 ω) - 2 * Real.exp (-cost B h s (a+r) 1 ω)
    + Real.exp (-cost B h s a 2 ω)

lemma square_bound (hB : IsStationaryBackground P B) (hh : IsCurve h)
    (s : ℝ) (hr : 0 < r) (ha : 0 ≤ a) :
    ∀ᵐ ω ∂P, Real.exp (-cost B h s (a+2*r) 0 ω) *
      (1-Real.exp (cost B h s (a+2*r) 0 ω - cost B h s (a+r) 1 ω))^2 ≤
        secondDiff B h s r a ω := by
  have h1 := charge_mix hB hh s (show 0 ≤ a+2*r by positivity) le_rfl ha
    (show (0:ℝ) ≤ 2 by norm_num) (show (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num)
  rw [show 1/2*(a+2*r) + (1-1/2)*a = a+r by ring,
    show (1/2:ℝ)*0+(1-1/2)*2 = 1 by norm_num] at h1
  filter_upwards [h1] with ω hw
  let x := cost B h s (a+2*r) 0 ω
  let y := cost B h s (a+r) 1 ω
  let z := cost B h s a 2 ω
  have h2 : x-2*y ≤ -z := by
    unfold x y z cost
    unfold pastCharge at hw
    linarith
  have h3 : Real.exp (-x) * Real.exp (x-y) = Real.exp (-y) := by
    rw [← Real.exp_add]; congr 1; ring
  have h4 : Real.exp (-x) * Real.exp (x-y)^2 ≤ Real.exp (-z) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    norm_num
    linarith
  change Real.exp (-x)*(1-Real.exp (x-y))^2 ≤ Real.exp (-x) - 2*Real.exp (-y) + Real.exp (-z)
  linarith

lemma second_int (hB : IsStationaryBackground P B) (hh : IsCurve h)
    (s : ℝ) (hr : 0 < r) (ha : 0 ≤ a) :
    Integrable (secondDiff B h s r a) P ∧
    (∫ ω, secondDiff B h s r a ω ∂P) = contrast P B h s r a := by
  have hi := cost_exp_int hB hh s (show 0 ≤ a+2*r by positivity) le_rfl
  have hj := (cost_exp_int hB hh s (show 0 ≤ a+r by positivity) zero_le_one).const_mul 2
  have hk := cost_exp_int hB hh s ha (show (0:ℝ) ≤ 2 by norm_num)
  refine ⟨(hi.sub hj).add hk,?_⟩
  have he := integral_add' (hi.sub hj) hk
  rw [integral_sub' hi hj, integral_const_mul] at he
  exact he

omit [IsProbabilityMeasure P] in
lemma ae_small_subseq {F : ℕ → Ω → ℝ} (hi : ∀ n, Integrable (F n) P)
    (hn : ∀ n, ∀ᵐ ω ∂P, 0 ≤ F n ω)
    (ht : Tendsto (fun n => ∫ ω, F n ω ∂P) atTop (𝓝 0)) :
    ∃ i : ℕ → ℕ, Tendsto i atTop atTop ∧
      ∀ᵐ ω ∂P, Tendsto (fun n => F (i n) ω) atTop (𝓝 0) := by
  have hl : TendstoInMeasure P F atTop (0 : Ω → ℝ) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    have h := ENNReal.tendsto_ofReal ht
    rw [ENNReal.ofReal_zero] at h
    apply h.congr
    intro n
    rw [sub_zero,eLpNorm_one_eq_lintegral_enorm (hi n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm (hi n)]
    congr 1
    apply integral_congr_ae
    filter_upwards [hn n] with ω hw
    rw [Real.norm_eq_abs, abs_of_nonneg hw]
  obtain ⟨i,h1,h2⟩ := hl.exists_seq_tendsto_ae
  exact ⟨i,h1.tendsto_atTop,h2⟩

end PastMap

namespace PastMap

variable [IsProbabilityMeasure P] {s r k K y : ℝ}

lemma small_square (hB : IsStationaryBackground P B) (hh : IsCurve h)
    (hr : 0 < r) (hy : 0 < y)
    (hu : ∀ a : ℝ, 0 ≤ a → contrast P B h s r a ≤ K * Real.exp (-((k+y)*a))) :
    ∃ A : ℕ → ℝ, (∀ j, 1 ≤ A j) ∧ Tendsto A atTop atTop ∧
      ∀ᵐ ω ∂P, Tendsto (fun j => Real.exp ((k+y/2)*(A j+2*r)) *
        secondDiff B h s r (A j) ω) atTop (𝓝 0) := by
  let a := fun j : ℕ => (j:ℝ)+1
  let F := fun j ω => Real.exp ((k+y/2)*(a j+2*r)) * secondDiff B h s r (a j) ω
  have ha (j) : 0 ≤ a j := by unfold a; positivity
  have ht : Tendsto a atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hi (j) : Integrable (F j) P := (second_int hB hh s hr (ha j)).1.const_mul _
  have hn (j) : ∀ᵐ ω ∂P, 0 ≤ F j ω := by
    filter_upwards [square_bound hB hh s hr (ha j)] with ω hw
    exact mul_nonneg (Real.exp_pos _).le ((mul_nonneg (Real.exp_pos _).le (sq_nonneg _)).trans hw)
  have hl : Tendsto (fun j => ∫ ω, F j ω ∂P) atTop (𝓝 0) := by
    have hl' := (Real.tendsto_exp_atBot.comp
      (ht.const_mul_atTop_of_neg (show -(y/2) < 0 by linarith))).const_mul
        (K*Real.exp ((k+y/2)*(2*r)))
    rw [mul_zero] at hl'
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl'
      (fun j => integral_nonneg_of_ae (hn j))
    intro j
    dsimp only [F, Function.comp_apply]
    rw [integral_const_mul,(second_int hB hh s hr (ha j)).2]
    apply (mul_le_mul_of_nonneg_left (hu _ (ha j)) (Real.exp_pos _).le).trans_eq

    rw [mul_left_comm, ← Real.exp_add, mul_assoc K, ← Real.exp_add]
    congr 2
    ring
  obtain ⟨i,h1,h2⟩ := ae_small_subseq hi hn hl
  exact ⟨a ∘ i, fun j => by simp [a],ht.comp h1,h2⟩

lemma low_rate (hB : IsStationaryBackground P B) (hh : IsCurve h)
    (hr : 0 < r) (hy : 0 < y)
    (hu : ∀ a : ℝ, 0 ≤ a → contrast P B h s r a ≤ K * Real.exp (-((k+y)*a))) :
    ∀ᵐ ω ∂P, B ω 0 < k+y/2 → B ω s ≤ r * B ω 0 := by
  obtain ⟨A,hA,ht,hl⟩ := small_square hB hh hr hy hu
  have hn (j) := zero_le_one.trans (hA j)
  let D := fun j => A j+2*r
  have hD (j) : 1 ≤ D j := (hA j).trans (le_add_of_nonneg_right (by positivity))
  have hd : Tendsto D atTop atTop := tendsto_atTop_add_const_right _ _ ht
  filter_upwards [hl,charge_vanish hB hh s hD hd,
    ae_all_iff.mpr (fun j => square_bound hB hh s hr (hn j)),
    ae_all_iff.mpr (fun j => charge_slope hB hh s hr (hn j))] with ω hsmall hz hsq hs
  intro hx
  by_contra! hbad
  let d := (r*B ω 0 - B ω s)/2
  have hd' : d < 0 := by unfold d; linarith
  have hq : 0 < (1-Real.exp d)^2 :=
    sq_pos_of_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr hd'))
  have h1 := ((hz.const_mul r).const_add (r*B ω 0-B ω s)).eventually
    (gt_mem_nhds (show r*B ω 0-B ω s+r*0 < d by unfold d; linarith))
  have h2 := (((tendsto_const_nhds (x := intervalMass B 0 s ω)).div_atTop hd).add hz).eventually
    (gt_mem_nhds (show (0:ℝ)+0 < k+y/2-B ω 0 by linarith))
  obtain ⟨j,h3,h4,h5⟩ := (h1.and (h2.and (hsmall.eventually (gt_mem_nhds hq)))).exists
  have h6 : cost B h s (D j) 0 ω - cost B h s (A j+r) 1 ω < d :=
    (hs j).trans_lt h3
  have h7 : cost B h s (D j) 0 ω ≤ (k+y/2)*D j := by
    have h8 : intervalMass B 0 s ω/D j + pastCharge B h s (D j) 0 ω/D j <
        k+y/2-B ω 0 := h4
    rw [← add_div,div_lt_iff₀ (zero_lt_one.trans_le (hD j))] at h8
    unfold cost
    unfold pastCharge at h8
    linarith
  have h8 := mul_le_mul_of_nonneg_left (hsq j) (Real.exp_pos ((k+y/2)*D j)).le
  rw [← mul_assoc,← Real.exp_add] at h8
  have h9 : (1-Real.exp d)^2 ≤ (1-Real.exp
      (cost B h s (D j) 0 ω - cost B h s (A j+r) 1 ω))^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hd'.le))
      (sub_le_sub_left (Real.exp_le_exp.mpr h6.le) _) 2
  have h10 : 1 ≤ Real.exp ((k+y/2)*D j + -cost B h s (D j) 0 ω) :=
    Real.one_le_exp_iff.mpr (by linarith)
  exact (show _ < _ from h5).not_ge (h9.trans ((le_mul_of_one_le_left (sq_nonneg _) h10).trans h8))

end PastMap

namespace PastMap
variable [IsProbabilityMeasure P] {x y z k : ℝ}

lemma regular_near (hB : IsStationaryBackground P B) (x : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ y : ℝ, dist y x < δ ∧ Regular P B y :=
  Measure.exists_mem_of_measure_ne_zero_of_ae
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hd)).ne'
    (ae_restrict_of_ae (regular_ae hB))

def Linked (P : Measure Ω) (B : Ω → ℝ → ℝ) (x y : ℝ) :=
  ∀ᵐ ω ∂P, B ω x = 0 ↔ B ω y = 0

omit [IsProbabilityMeasure P] in
lemma Linked.trans (h1 : Linked P B x y) (h2 : Linked P B y z) : Linked P B x z :=
  (h1.and h2).mono fun _ hw => hw.1.trans hw.2

omit [IsProbabilityMeasure P] in
lemma Linked.symm (h1 : Linked P B x y) : Linked P B y x :=
  h1.mono fun _ hw => hw.symm

lemma propagate (hB : IsStationaryBackground P B) {m δ : ℝ} (hd : 0 < δ)
    (ha : ∀ x y, Regular P B x → Regular P B y → dist (y-x) m < δ → Linked P B x y)
    (hx : Regular P B x) (hy : Regular P B y) : Linked P B x y := by
  have hb (u v) (hu : Regular P B u) (hv : Regular P B v)
      (h : dist v u < δ/2) : Linked P B u v := by
    obtain ⟨w,hw,hw'⟩ := regular_near hB (u+m) (half_pos hd)
    rw [Real.dist_eq,abs_lt] at hw h
    apply (ha u w hu hw' ?_).trans (ha v w hv hw' ?_).symm <;>
      rw [Real.dist_eq,abs_lt] <;> constructor <;> linarith
  choose f hf hf' using fun t => regular_near hB t (show 0 < δ/8 by positivity)
  have hc : Linked P B (f x) (f y) := by
    apply isPreconnected_univ.induction₂ (fun a b => Linked P B (f a) (f b))
      _ _ _ (Set.mem_univ x) (Set.mem_univ y)
    · intro a _
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a
        (show 0 < δ/8 by positivity))] with b h
      apply hb _ _ (hf' a) (hf' b)
      have h' : dist b a < δ/8 := h
      linarith [dist_triangle (f b) b (f a), dist_triangle b a (f a),hf b,hf a,
        dist_comm (f a) a]
    · exact fun _ _ _ _ _ _ h1 h2 => Linked.trans h1 h2
    · exact fun _ _ _ _ h => Linked.symm h
  exact (hb _ _ hx (hf' x) (by linarith [hf x])).trans
    (hc.trans (hb _ _ hy (hf' y) (by linarith [hf y])).symm)

lemma all_quiet (hB : IsStationaryBackground P B)
    (ha : ∀ y, Regular P B y → Linked P B x y) :
    ∀ᵐ ω ∂P, B ω x = 0 → Quiet B ω := by
  have hm : MeasurableSet {p : Ω × ℝ | B p.1 x = 0 → B p.1 p.2 = 0} := by
    simp only [imp_iff_not_or]
    exact ((measurableSet_eq_fun ((rate_meas hB x).comp measurable_fst) measurable_const).compl).union
      (measurableSet_eq_fun hB.1 measurable_const)
  have he : ∀ᵐ ω ∂P, ∀ᵐ y : ℝ, B ω x = 0 → B ω y = 0 := by
    apply (Measure.ae_ae_comm (p := fun ω y => B ω x = 0 → B ω y = 0) hm).mpr
    filter_upwards [regular_ae hB] with y hy
    exact (ha y hy).mono fun _ hw => hw.mp
  exact he.mono fun _ hw hx => hw.mono fun _ h => h hx

lemma reverse_low (hB : IsBackground P B) (hx : Regular P B x) (hy : Regular P B y)
    {r : ℝ} (hl : ∀ᵐ ω ∂P, B ω x < k → B ω y ≤ r * B ω x) :
    ∀ᵐ ω ∂P, B ω y < k → B ω x ≤ r * B ω y := by
  let f : Fin 2 → ℝ := ![x,y]
  let g : Fin 2 → ℝ := ![y,x]
  have h1 : ∀ i, RateTime P B (f i) := by
    intro i; fin_cases i
    · exact hx.1
    · exact hy.1
  have h2 : ∀ i, RateTime P B (g i) := by
    intro i; fin_cases i
    · exact hy.1
    · exact hx.1
  have he := rate_reflected hB h1 h2 (a := x+y) (by
    intro i; fin_cases i <;> simp [f,g])
  let pred := fun z : Fin 2 → ℝ => z 0 < k → z 1 ≤ r*z 0
  have hm : MeasurableSet {z | pred z} := by
    simp only [pred,imp_iff_not_or]
    exact (measurableSet_lt (measurable_pi_apply 0) measurable_const).compl.union
      (measurableSet_le (measurable_pi_apply 1) (measurable_const.mul (measurable_pi_apply 0)))
  have hmap (q : Fin 2 → ℝ) : Measurable (fun ω i => B ω (q i)) :=
    Measurable.of_eval fun _ => rate_meas hB.1 _
  have h3 : ∀ᵐ z ∂P.map (fun ω i => B ω (f i)), pred z :=
    (ae_map_iff (hmap f).aemeasurable hm).mpr hl
  rw [he] at h3
  exact (ae_map_iff (hmap g).aemeasurable hm).mp h3

lemma link_low (hB : IsBackground P B) (hx : Regular P B x) (hy : Regular P B y)
    {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) (hk : 0 < k)
    (hl : ∀ᵐ ω ∂P, B ω x < k → B ω y ≤ r * B ω x) :
    Linked P B x y ∧ ∀ᵐ ω ∂P, B ω x < k → B ω x = 0 := by
  have hrev := reverse_low hB hx hy hl
  constructor
  · filter_upwards [hl,hrev] with ω h1 h2
    constructor
    · intro h
      have := h1 (by rwa [h])
      exact le_antisymm (by simpa [h] using this) (hB.1.2.1 _ _)
    · intro h
      have := h2 (by rwa [h])
      exact le_antisymm (by simpa [h] using this) (hB.1.2.1 _ _)
  · filter_upwards [hl,hrev] with ω h1 h2
    intro h
    apply le_antisymm _ (hB.1.2.1 _ _)
    by_contra! hp
    have h3 := (h1 h).trans_lt (mul_lt_of_lt_one_left hp hr.2)
    exact h3.not_ge ((h2 (h3.trans h)).trans (mul_le_of_le_one_left (hB.1.2.1 _ _) hr.2.le))

end PastMap

lemma IsCurve.middle_band {e : ℝ} (hh : IsCurve h) (he : 0 < e)
    (hl : Tendsto h (𝓝[>] 0) (𝓝 e)) :
    ∃ m δ : ℝ, 0 < δ ∧ ∀ s, dist s m < δ → 0 < s ∧ e/4 < h s ∧ h s < e := by
  have hlo : ∃ x : ℝ, 0 < x ∧ h x < e/2 := by
    by_contra! hbad
    have hj : IntegrableOn (fun _ => e/2) (Set.Ioc (0:ℝ) (2/e)) volume :=
      integrableOn_const measure_Ioc_lt_top.ne
    have h1 := setIntegral_mono_on hj hh.int.integrableOn measurableSet_Ioc
      (fun x hx => hbad x hx.1)
    rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left (by positivity),
      smul_eq_mul,show 2/e*(e/2) = 1 by field_simp] at h1
    have h2 := setIntegral_le_integral (μ := volume) (s := Set.Ioc 0 (2/e))
      hh.int (ae_of_all _ hh.nn)
    rw [PastMap.curve_total hh] at h2
    exact hh.subcrit.not_ge (h1.trans h2)
  obtain ⟨x,hx,hx'⟩ := hlo
  obtain ⟨y,hy,hy'⟩ := (eventually_mem_nhdsWithin.and
    (hl.eventually (lt_mem_nhds (half_lt_self he)))).exists
  obtain ⟨m,hm,hm'⟩ := isPreconnected_Ioi.intermediate_value
    (show x ∈ Set.Ioi 0 from hx) hy hh.2.2.2.2.1 (show e/2 ∈ Set.Icc (h x) (h y) from
      ⟨hx'.le,le_of_lt hy'⟩)
  have hc : ContinuousAt h m := hh.2.2.2.2.1.continuousAt (isOpen_Ioi.mem_nhds hm)
  have hf : ∀ᶠ s in 𝓝 m, 0 < s ∧ e/4 < h s ∧ h s < e :=
    (lt_mem_nhds (show 0 < m from hm) : ∀ᶠ s in 𝓝 m, 0 < s).and
      (hc.eventually (Ioo_mem_nhds (show e/4 < h m by linarith) (show h m < e by linarith)))
  obtain ⟨δ,hd,hb⟩ := Metric.mem_nhds_iff.mp hf
  exact ⟨m,δ,hd,fun _ h => hb h⟩

namespace PastMap
variable {x y e k : ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

omit [IsProbabilityMeasure P] in
lemma moved_regular (hx : Regular P B y) (x : ℝ) : Regular P (translate B x) (y-x) := by
  refine ⟨RateTime.shift (by simpa using hx.1),?_⟩
  simpa only [translate,sub_add_cancel] using hx.2

omit [MeasurableSpace Ω] in
lemma moved_quiet {ω : Ω} (hw : Quiet B ω) (x : ℝ) : Quiet (translate B x) ω :=
  (measurePreserving_add_right volume x).quasiMeasurePreserving.ae hw

lemma low_pair (hB : IsBackground P B) (hB' : IsBackground P' B')
    (hh : IsCurve h) (hg : IsCurve (fun _ => 0))
    (hlaw : SameTiming P B h P' B' (fun _ => 0))
    (he : 0 < e) (ht : Tendsto h (𝓝[>] 0) (𝓝 e))
    (hk : 0 ≤ k) (hx : Regular P B x) (hy : Regular P B y) (hf : FloorAt P B y k)
    (hs : 0 < y-x) (h1 : e/4 < h (y-x)) (h2 : h (y-x) < e) :
    Linked P B x y ∧ ∀ᵐ ω ∂P, B ω x < k+e/8 → B ω x = 0 := by
  let r := h (y-x)/e
  have hp : 0 < h (y-x) := by linarith
  have hr : r ∈ Set.Ioo (0:ℝ) 1 := ⟨div_pos hp he,(div_lt_one he).mpr h2⟩
  have hx' : Regular P (translate B x) 0 := by simpa using moved_regular hx x
  have hy' := moved_regular hy x
  have hf' : FloorAt P (translate B x) (y-x) k := by
    filter_upwards [hf] with ω hw
    exact hw.imp (by simp [translate]) (fun h => moved_quiet h x)
  obtain ⟨K,hK⟩ := contrast_bound (hB.1.translate_by x) (hB'.translate_by x) hh hg
    (hlaw.translate_by x) hs hx' hy' he ht (mul_div_cancel₀ _ he.ne').symm hr hf'
  apply link_low hB hx hy hr (by positivity)
  filter_upwards [low_rate (hB.1.translate_by x) hh hr.1 hp hK] with ω hw
  simp only [translate,zero_add,sub_add_cancel] at hw
  exact fun h => hw (by linarith)

lemma raise_floor (hB : IsBackground P B) (hB' : IsBackground P' B')
    (hh : IsCurve h) (hg : IsCurve (fun _ => 0))
    (hlaw : SameTiming P B h P' B' (fun _ => 0))
    (he : 0 < e) (ht : Tendsto h (𝓝[>] 0) (𝓝 e))
    (hk : 0 ≤ k) (hf : ∀ x, Regular P B x → FloorAt P B x k) :
    ∀ x, Regular P B x → FloorAt P B x (k+e/8) := by
  obtain ⟨m,δ,hd,hband⟩ := hh.middle_band he ht
  have hpair (x y : ℝ) (hx : Regular P B x) (hy : Regular P B y) (hd' : dist (y-x) m < δ) :=
    low_pair hB hB' hh hg hlaw he ht hk hx hy (hf y hy)
      (hband _ hd').1 (hband _ hd').2.1 (hband _ hd').2.2
  have hlink {a b} (ha : Regular P B a) (hb : Regular P B b) :=
    propagate hB.1 hd (m := m) (fun u v hu hv h => (hpair u v hu hv h).1) ha hb
  intro x hx
  have hq := all_quiet hB.1 (x := x) (fun y hy => hlink hx hy)
  obtain ⟨y,hy,hy'⟩ := regular_near hB.1 (x+m) hd
  have hdist : dist (y-x) m < δ := by
    rw [Real.dist_eq,show y-x-m = y-(x+m) by ring,← Real.dist_eq]
    exact hy
  filter_upwards [hq,(hpair x y hx hy' hdist).2] with ω hw h
  exact or_iff_not_imp_left.mpr fun hn => hw (h (lt_of_not_ge hn))

lemma no_zero (hB : IsBackground P B) (hB' : IsBackground P' B')
    (hh : IsCurve h) (hg : IsCurve (fun _ => 0))
    (hlaw : SameTiming P B h P' B' (fun _ => 0))
    (hne : ∃ t, 0 < t ∧ 0 < h t) : False := by
  obtain ⟨e,he,ht⟩ := positive_height_of_scale hB.1 hB'.1 hh hg hlaw hne
    le_rfl zero_lt_one (fun x _ => (zero_mul (h x)).symm)
  have hall (n : ℕ) : ∀ x, Regular P B x → FloorAt P B x (n*(e/8)) := by
    induction n with
    | zero =>
      intro x _
      exact ae_of_all _ fun ω => Or.inl (by simpa using hB.1.2.1 ω x)
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      exact raise_floor hB hB' hh hg hlaw he ht (by positivity) ih
  obtain ⟨β,hβ,hmean⟩ := hB.1.2.2.1
  obtain ⟨x,hx,hx'⟩ := ((regular_ae hB.1).and hmean).exists
  have hz : (fun ω => B ω x) =ᵐ[P] (fun _ => 0) := by
    filter_upwards [ae_all_iff.mpr (fun n => hall n x hx),hx.quiet hB.1] with ω hw hw'
    obtain ⟨n,hn⟩ := exists_nat_gt (B ω x / (e/8))
    exact hw' ((hw n).resolve_left ((div_lt_iff₀ (by positivity : 0 < e/8)).mp hn).not_ge)
  have h0 := hx'.2
  rw [integral_congr_ae hz,integral_zero] at h0
  exact hβ.ne h0

end PastMap

namespace Broad

def clipped (h : ℝ → ℝ) (A x : ℝ) := h x * min 1 (max 0 (x/A))

variable {A L δ : ℝ}

lemma clip_le (h : ℝ → ℝ) (A x : ℝ) (hh : IsCurve h) :
    0 ≤ clipped h A x ∧ clipped h A x ≤ h x :=
  ⟨mul_nonneg (hh.nn _) (le_min zero_le_one (le_max_left _ _)),
    mul_le_of_le_one_right (hh.nn _) (min_le_left _ _)⟩

lemma clip_curve (hh : IsCurve h) (A : ℝ) : IsCurve (clipped h A) := by
  have hm : Measurable (clipped h A) := hh.1.mul (by fun_prop)
  have hl (x) := clip_le h A x hh
  obtain ⟨M,hM⟩ := hh.2.2.2.1
  have hi := hh.int.mono_nonneg hm.aestronglyMeasurable (ae_of_all _ fun x => (hl x).1)
    (ae_of_all _ fun x => (hl x).2)
  exact ⟨hm,fun x => (hl x).1,fun x hx => by simp [clipped,hh.2.2.1 x hx],
    ⟨M,fun x => (hl x).2.trans (hM x)⟩,hh.2.2.2.2.1.mul (by fun_prop),hi,
    (integral_mono hi.restrict hh.int.restrict (fun x => (hl x).2)).trans_lt hh.subcrit⟩

lemma clip_small (hh : IsCurve h) (hd : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ area (clipped h A) ≤ δ^2/2 := by
  have ht : Tendsto (fun n : ℕ => area (clipped h n)) atTop (𝓝 0) := by
    rw [← integral_zero ℝ ℝ (μ := volume.restrict (Set.Ioi 0))]
    apply tendsto_integral_of_dominated_convergence h
      (fun n => (clip_curve hh n).int.restrict.aestronglyMeasurable) hh.int.restrict
    · exact fun n => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (clip_le h n x hh).1]
        exact (clip_le h n x hh).2
    · refine ae_of_all _ fun x => ?_
      have h1 := (tendsto_const_nhds (x := x)).div_atTop tendsto_natCast_atTop_atTop (α := ℕ)
      have h2 := (tendsto_const_nhds (x := (1:ℝ))).min
        ((tendsto_const_nhds (x := (0:ℝ))).max h1)
      simpa [clipped] using h2.const_mul (h x)
  obtain ⟨n,hn,hp⟩ := ((ht.eventually (gt_mem_nhds (show 0 < δ^2/2 by positivity))).and
    (eventually_gt_atTop 0)).exists
  exact ⟨n,by exact_mod_cast hp,le_of_lt hn⟩

def pad (L x : ℝ) := Real.exp (min 0 (1 - |x|/L))

lemma pad_box (L : ℝ) : Box 1 (pad L) :=
  ⟨by unfold pad; fun_prop,fun _ => (Real.exp_pos _).le,
    fun _ => Real.exp_le_one_iff.mpr (min_le_left _ _)⟩

lemma pad_int (hL : 0 < L) :
    Integrable (pad L) volume ∧ (∫ x, pad L x) ≤ 2*Real.exp 1*L := by
  let f := (Set.Ici (0:ℝ)).indicator (fun x => Real.exp (-L⁻¹*x))
  have hneg := neg_lt_zero.mpr (inv_pos.mpr hL)
  have hi : Integrable f volume := (integrable_indicator_iff measurableSet_Ici).mpr
    ((integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_mul_Ioi hneg 0))
  have he : (∫ x, f x) = L := by
    unfold f
    rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,
      integral_exp_mul_Ioi hneg]
    simp
  have hb (x) : pad L x ≤ Real.exp 1 * f |x| := by
    unfold pad f
    rw [Set.indicator_of_mem (show |x| ∈ Set.Ici 0 from abs_nonneg _),← Real.exp_add]
    apply Real.exp_le_exp.mpr
    simpa [sub_eq_add_neg,div_eq_mul_inv,mul_comm] using
      (min_le_right (0:ℝ) (1-|x|/L))
  have hnn (x) : 0 ≤ f x := Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
  have hu (x) : pad L x ≤ Real.exp 1 * (f x + f (-x)) := by
    apply (hb x).trans
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]; exact le_add_of_nonneg_right (hnn _)
    · rw [abs_of_nonpos hx]; exact le_add_of_nonneg_left (hnn _)
  have hj : Integrable (fun x => Real.exp 1 * (f x + f (-x))) volume :=
    (hi.add hi.comp_neg).const_mul _
  have hp := hj.mono_nonneg (pad_box L).meas.aestronglyMeasurable (ae_of_all _ (pad_box L).nn)
    (ae_of_all _ hu)
  refine ⟨hp,(integral_mono hp hj hu).trans_eq ?_⟩
  rw [integral_const_mul,integral_add hi hi.comp_neg,integral_neg_eq_self,he]
  ring

def Slow (f : ℝ → ℝ) (A δ : ℝ) := ∀ x y : ℝ, dist x y ≤ A → f x ≤ (1+δ)*f y

lemma pad_slow (hL : 0 < L) (hA : Real.exp (A/L) ≤ 1+δ) : Slow (pad L) A δ := by
  intro x y hxy
  rw [Real.dist_eq] at hxy
  apply le_trans _ (mul_le_mul_of_nonneg_right hA ((pad_box L).nn y))
  unfold pad
  rw [← Real.exp_add, Real.exp_le_exp,add_min]
  have h1 := (abs_sub_abs_le_abs_sub y x).trans (show |y-x| ≤ A by rwa [abs_sub_comm])
  have h2 := div_le_div_of_nonneg_right h1 hL.le
  rw [sub_div] at h2
  apply le_min
  · linarith [min_le_left (0:ℝ) (1-|x|/L),div_nonneg ((abs_nonneg _).trans hxy) hL.le]
  · linarith [min_le_right (0:ℝ) (1-|x|/L)]

end Broad

namespace Broad

def next (g : ℝ → ℝ) (δ L : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  (1-δ)*pad L x + (future g f x + future g f (-x))/δ

structure Setup (g : ℝ → ℝ) (A δ L : ℝ) : Prop where
  curve : IsCurve g
  pos : 0 < δ
  small : δ < 1
  area_le : area g ≤ δ^2/2
  len : 0 < L
  slow : Real.exp (A/L) ≤ 1+δ

variable {f : ℝ → ℝ} {A δ L : ℝ}

lemma Slow.through (hf : Box 1 f) (hs : Slow f A δ) (hg : IsCurve g) :
    Slow (future g f) A δ := by
  intro x y hxy
  unfold future
  rw [← integral_const_mul]
  apply integral_mono (future_int hg hf x) ((future_int hg hf y).const_mul _)
  intro r
  dsimp only
  rw [mul_left_comm (1+δ)]
  exact mul_le_mul_of_nonneg_left (hs _ _ (by simpa using hxy)) (hg.nn r)

namespace Setup
variable (par : Setup g A δ L)
include par

lemma step_box (hf : Box 1 f) : Box 1 (next g δ L f) := by
  have hm := future_meas par.curve hf.meas
  have hn := future_nn par.curve hf.nn
  have hb (x) : future g f x ≤ δ^2/2 :=
    (future_bound par.curve hf x).trans (by simpa using par.area_le)
  refine ⟨(measurable_const.mul (pad_box L).meas).add
    ((hm.add (hm.comp measurable_id.neg)).div_const _),fun x => ?_,fun x => ?_⟩
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr par.small.le) ((pad_box _).nn _))
      (div_nonneg (add_nonneg (hn _) (hn _)) par.pos.le)
  · have h1 : (future g f x + future g f (-x))/δ ≤ δ :=
      (div_le_iff₀ par.pos).mpr (by linarith [hb x,hb (-x)])
    unfold next
    linarith [mul_le_of_le_one_right (sub_nonneg.mpr par.small.le) ((pad_box L).ub x)]

lemma step_slow (hf : Box 1 f) (hs : Slow f A δ) : Slow (next g δ L f) A δ := by
  intro x y hxy
  have h1 := hs.through hf par.curve
  have h2 := mul_le_mul_of_nonneg_left (pad_slow par.len par.slow x y hxy)
    (sub_nonneg.mpr par.small.le)
  have h3 := div_le_div_of_nonneg_right (add_le_add (h1 x y hxy)
    (h1 (-x) (-y) (by simpa using hxy))) par.pos.le
  unfold next
  rw [mul_add, mul_left_comm (1+δ) (1-δ)]
  apply add_le_add h2
  rwa [← mul_add, mul_div_assoc] at h3

lemma step_int (hf : Box 1 f) (hi : Integrable f volume)
    (hb : (∫ x, f x) ≤ 2*Real.exp 1*L) :
    Integrable (next g δ L f) volume ∧ (∫ x, next g δ L f x) ≤ 2*Real.exp 1*L := by
  obtain ⟨hp,hp'⟩ := pad_int par.len
  obtain ⟨hg,he⟩ := future_mass par.curve hf.meas hi
  have hj : Integrable (fun x => (future g f x + future g f (-x))/δ) volume :=
    (hg.add hg.comp_neg).div_const _
  refine ⟨(hp.const_mul _).add hj,?_⟩
  unfold next
  rw [integral_add (hp.const_mul _) hj, integral_const_mul,integral_div,
    integral_add hg hg.comp_neg, integral_neg_eq_self,he]
  have h1 : (area g * (∫ x, f x) + area g * (∫ x, f x))/δ ≤ δ * ∫ x, f x := by
    rw [div_le_iff₀ par.pos]
    linarith [mul_le_mul_of_nonneg_right par.area_le (integral_nonneg (μ := volume) hf.nn)]
  linarith [mul_le_mul_of_nonneg_left hp' (sub_nonneg.mpr par.small.le),
    mul_le_mul_of_nonneg_left hb par.pos.le]

lemma build :
    ∃ f : ℝ → ℝ, Box 1 f ∧ Integrable f volume ∧ (∫ x, f x) ≤ 2*Real.exp 1*L ∧
      Slow f A δ ∧ f = next g δ L f := by
  let a (n : ℕ) := (next g δ L)^[n] (fun _ => 0)
  have eq (n : ℕ) : a (n+1) = next g δ L (a n) := Function.iterate_succ_apply' _ _ _
  have ha (n) : Box 1 (a n) ∧ Integrable (a n) volume ∧ (∫ x, a n x) ≤ 2*Real.exp 1*L ∧
      Slow (a n) A δ := by
    induction n with
    | zero =>
      have hL := par.len
      exact ⟨⟨measurable_const,fun _ => le_rfl,fun _ => zero_le_one⟩,integrable_zero _ _ _,
        by change (∫ _ : ℝ, (0:ℝ)) ≤ _; rw [integral_zero]; positivity,fun _ _ _ => by simp [a]⟩
    | succ n ih =>
      have hi := par.step_int ih.1 ih.2.1 ih.2.2.1
      rw [eq]
      exact ⟨par.step_box ih.1,hi.1,hi.2,par.step_slow ih.1 ih.2.2.2⟩
  have hm : Monotone a := by
    apply monotone_nat_of_le_succ
    intro n
    induction n with
    | zero => exact (ha 1).1.nn
    | succ n ih =>
      have h := future_mono par.curve (ha n).1 (ha (n+1)).1 ih
      intro x
      rw [eq (n+1)]
      conv_lhs => rw [eq n]
      exact add_le_add_right (div_le_div_of_nonneg_right
        (add_le_add (h x) (h (-x))) par.pos.le) _
  obtain ⟨f,hf,ht⟩ := box_limit (fun n => (ha n).1) hm
  have hi := int_of_inc (fun n => (ha n).1) (fun n => (ha n).2.1) hm ht (fun n => (ha n).2.2.1)
  have hl : Tendsto (fun n => ∫ x, a n x) atTop (𝓝 (∫ x, f x)) := by
    apply tendsto_integral_of_dominated_convergence f
      (fun n => (ha n).2.1.aestronglyMeasurable) hi
    · intro n
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg ((ha n).1.nn _)]
      exact ge_of_tendsto (ht x) ((eventually_ge_atTop n).mono fun _ h => hm h x)
    · exact ae_of_all _ ht
  refine ⟨f,hf,hi,le_of_tendsto' hl (fun n => (ha n).2.2.1),?_,?_⟩
  · exact fun x y hxy => le_of_tendsto_of_tendsto' (ht x) ((ht y).const_mul _)
      (fun n => (ha n).2.2.2 x y hxy)
  · ext x
    have h1 := future_lim par.curve (fun n => (ha n).1) ht
    apply tendsto_nhds_unique ((ht x).comp (tendsto_add_atTop_nat 1))
    exact (((h1 x).add (h1 (-x))).div_const δ |>.const_add ((1-δ)*pad L x)).congr
      (fun n => (congrFun (eq n) x).symm)

end Setup
end Broad

namespace Broad

structure Cover (h f : ℝ → ℝ) (A δ L : ℝ) : Prop where
  curve : IsCurve h
  pos : 0 < δ
  small : δ < 1
  len : 0 < L
  far : 0 < A
  space : 4*A ≤ L
  box : Box 1 f
  int : Integrable f volume
  mass : (∫ x, f x) ≤ 2*Real.exp 1*L
  even : ∀ x, f (-x) = f x
  core : ∀ x, |x| ≤ L → 1-δ ≤ f x
  slow : Slow f A δ
  tail : ∀ x, future (clipped h A) f x ≤ δ*f x
  area_le : area (clipped h A) ≤ δ^2/2

variable {A δ L : ℝ} {f : ℝ → ℝ}

lemma cover_exists (hh : IsCurve h) (hd : 0 < δ) (hd' : δ < 1) (R : ℝ) :
    ∃ A L f, R ≤ L ∧ Cover h f A δ L := by
  obtain ⟨A,ha,ht⟩ := clip_small hh hd
  have hh' : Tendsto (fun L : ℝ => Real.exp (A/L)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := A)).div_atTop (tendsto_id : Tendsto (fun l : ℝ => l) atTop atTop)).rexp
  obtain ⟨L,hl,hR,hL⟩ := ((hh'.eventually (gt_mem_nhds
    (show (1:ℝ) < 1+δ by linarith))).and ((eventually_ge_atTop R).and
    (eventually_ge_atTop (4*A)))).exists
  have hpos : 0 < L := (by positivity : 0 < 4*A).trans_le hL
  have hc := clip_curve hh A
  have hsetup : Setup (clipped h A) A δ L := ⟨hc,hd,hd',ht,hpos,le_of_lt hl⟩
  obtain ⟨f,hf,hi,hm,hs,he⟩ := hsetup.build
  have hnn := future_nn hc hf.nn
  refine ⟨A,L,f,hR,hh,hd,hd',hpos,ha,hL,hf,hi,hm,?_,?_,hs,?_,ht⟩
  · intro x
    rw [congrFun he (-x),congrFun he x]
    simp [next,pad,add_comm]
  · intro x hx
    have hp : pad L x = 1 := by
      rw [pad,min_eq_left (sub_nonneg.mpr ((div_le_one hpos).mpr hx)),Real.exp_zero]
    rw [congrFun he x,next,hp,mul_one]
    exact le_add_of_nonneg_right (div_nonneg (add_nonneg (hnn _) (hnn _)) hd.le)
  · intro x
    have h1 : future (clipped h A) f x / δ ≤ f x := by
      rw [congrFun he x,next]
      exact (div_le_div_of_nonneg_right (le_add_of_nonneg_right (hnn _)) hd.le).trans
        (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hd'.le) ((pad_box _).nn x)))
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp h1

namespace Cover
variable (cov : Cover h f A δ L)
include cov

lemma dominated (hg : IsCurve g) (hle : g ≤ h) : Cover g f A δ L := by
  have hc := clip_curve hg A
  have hd := clip_curve cov.curve A
  have he (x) : clipped g A x ≤ clipped h A x :=
    mul_le_mul_of_nonneg_right (hle x) (le_min zero_le_one (le_max_left _ _))
  refine {cov with curve := hg,tail := ?_,area_le := ?_}
  · intro x
    exact (integral_mono (future_int hc cov.box x) (future_int hd cov.box x)
      fun r => mul_le_mul_of_nonneg_right (he r) (cov.box.nn _)).trans (cov.tail _)
  · exact (integral_mono hc.int.restrict hd.int.restrict he).trans cov.area_le

lemma clip_eq {r : ℝ} (hr : A ≤ r) : clipped h A r = h r := by
  have h1 : 1 ≤ r/A := (one_le_div cov.far).mpr hr
  rw [clipped,min_eq_left (h1.trans (le_max_right _ _)),mul_one]

lemma advance (x) : future h f x ≤ (area h+2*δ)*f x := by
  have hh := cov.curve
  have hc := clip_curve hh A
  have hd := cov.pos
  have hb (r : ℝ) : h r*f (x+r) ≤ h r*((1+δ)*f x) + clipped h A r*f (x+r) := by
    rcases le_or_gt r 0 with hr|hr
    · rw [hh.2.2.1 r hr,hc.2.2.1 r hr]; simp
    rcases le_or_gt r A with hr'|hr'
    · apply (mul_le_mul_of_nonneg_left (cov.slow (x+r) x (by simpa [Real.dist_eq,abs_of_pos hr] using hr')) (hh.nn r)).trans
      exact le_add_of_nonneg_right (mul_nonneg (hc.nn _) (cov.box.nn _))
    · rw [cov.clip_eq hr'.le]
      exact le_add_of_nonneg_left (mul_nonneg (hh.nn _) (mul_nonneg (by positivity) (cov.box.nn _)))
  have hi := hh.int.restrict (s := Set.Ioi 0) |>.mul_const ((1+δ)*f x)
  have hj := future_int hc cov.box x
  have h1 := integral_mono (future_int hh cov.box x) (hi.add hj) hb
  rw [integral_add' hi hj, integral_mul_const] at h1
  change future h f x ≤ area h * ((1+δ)*f x) + future (clipped h A) f x at h1
  linarith [cov.tail x,mul_le_mul_of_nonneg_right hh.subcrit.le (mul_nonneg hd.le (cov.box.nn x))]

lemma shrink (x y : ℝ) (hxy : dist x y ≤ A) : |f x-f y| ≤ δ*f y := by
  have h1 := cov.slow x y hxy
  have h2 := cov.slow y x (by rwa [dist_comm])
  rw [abs_le]
  constructor
  · rcases le_total (f x) (f y) with hx|hx
    · linarith [mul_le_mul_of_nonneg_left hx cov.pos.le]
    · linarith [mul_nonneg cov.pos.le (cov.box.nn y)]
  · linarith

end Cover
end Broad

namespace Broad
variable {A δ L D b c : ℝ} {f : ℝ → ℝ}

lemma self_bound {K : ℝ} (hh : IsCurve h) (hu : Box K u) (hf : Box 1 f)
    (hb : 0 ≤ b)
    (hbase : ∀ x, D*f x + b*future h f x ≤ b*f x)
    (hstep : ∀ x, u x ≤ D*f x + future h u x) :
    ∀ x, u x ≤ b*f x := by
  have h1 (n : ℕ) (x) : u x ≤ b*f x + K * area h ^ n := by
    induction n generalizing x with
    | zero =>
      rw [pow_zero,mul_one]
      exact (hu.ub x).trans (le_add_of_nonneg_left (mul_nonneg hb (hf.nn _)))
    | succ n ih =>
      have hj : future h u x ≤ b*future h f x + area h * (K*area h^n) := by
        unfold future area
        rw [← integral_const_mul, ← integral_mul_const, ← integral_add
          ((future_int hh hf x).const_mul _) (hh.int.restrict.mul_const _)]
        apply integral_mono (future_int hh hu x)
          (((future_int hh hf x).const_mul _).add (hh.int.restrict.mul_const _))
        intro r
        dsimp only [Pi.add_apply]
        rw [mul_left_comm b,← mul_add]
        exact mul_le_mul_of_nonneg_left (ih _) (hh.nn _)
      rw [pow_succ']
      linarith [hbase x,hstep x]
  intro x
  have ht := (tendsto_const_nhds (x := b*f x)).add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hh.area_nn hh.subcrit).const_mul K)
  simpa using ge_of_tendsto' ht (fun n => h1 n x)

def Near (f z : ℝ → ℝ) (ε η : ℝ) := ∀ x, |1-z x-(1-ε)*f x| ≤ η*f x

structure Margin (h f : ℝ → ℝ) (A δ L D : ℝ) : Prop extends Cover h f A δ L where
  slack : 1 ≤ D
  room : 1 + D*(area h + 2*δ) ≤ D

variable {ε η : ℝ}

namespace Margin
variable (mar : Margin h f A δ L D)
include mar

lemma barrier {K : ℝ} (hu : Box K u) (hc : 0 ≤ c) (hstep : ∀ x, u x ≤ c*f x + future h u x) :
    ∀ x, u x ≤ c*D*f x := by
  have hD := zero_le_one.trans mar.slack
  refine self_bound mar.curve hu mar.box (mul_nonneg hc hD) ?_ hstep
  intro x
  have h1 := mul_le_mul_of_nonneg_left (mar.advance x) (mul_nonneg hc hD)
  have h2 := mul_le_mul_of_nonneg_left mar.room (mul_nonneg hc (mar.box.nn x))
  linarith

lemma bound (hz : Box 1 z) (hu : Box 1 u) (he : u = update h z u)
    (hnear : Near f z ε η) (hε : 0 ≤ ε) (hη : η ≤ 1) : ∀ x, u x ≤ 2*D*f x := by
  apply mar.barrier hu (by norm_num)
  intro x
  have hx := (abs_le.mp (hnear x)).2
  have h1 : 1-z x ≤ 2*f x := by
    linarith [mul_nonneg hε (mar.box.nn x),mul_le_of_le_one_left (mar.box.nn x) hη]
  have ht := future_nn mar.curve hu.nn x
  rw [congrFun he x,update]
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-future h u x)) (hz.nn x),
    mul_le_mul_of_nonneg_right (hz.ub x) ht]

lemma variation (hz : Box 1 z) (hu : Box 1 u) (he : u = update h z u)
    (hnear : Near f z ε η) (hε : ε ∈ Set.Icc (0:ℝ) 1) (hη : 0 ≤ η)
    {a : ℝ} (ha : |a| ≤ A) :
    ∀ x, |u (x+a)-u x| ≤ (3*η+δ)*D*f x := by
  let v := fun x => |u (x+a)-u x|
  have hv : Box 1 v := by
    refine ⟨((hu.meas.comp (measurable_id.add measurable_const)).sub hu.meas).abs,
      fun _ => abs_nonneg _,fun x => abs_le.mpr ?_⟩
    constructor <;> linarith [hu.ub (x+a),hu.nn (x+a),hu.ub x,hu.nn x]
  have hd := mar.pos
  apply mar.barrier hv (by positivity)
  intro x
  have h1 : dist (x+a) x ≤ A := by simpa [Real.dist_eq] using ha
  have h2 : f (x+a) ≤ 2*f x := (mar.slow _ _ h1).trans
    (mul_le_mul_of_nonneg_right (by linarith [mar.small]) (mar.box.nn _))
  have h3 : |z (x+a) - z x| ≤ (3*η+δ)*f x := by
    have h4 := abs_le.mp (hnear (x+a))
    have h5 := abs_le.mp (hnear x)
    have h6 := abs_le.mp (mar.shrink _ _ h1)
    have h7 := sub_nonneg.mpr hε.2
    rw [abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_left h2 hη,
      mul_le_mul_of_nonneg_left h6.1 h7,mul_le_mul_of_nonneg_left h6.2 h7,
      mul_nonneg hε.1 (mul_nonneg hd.le (mar.box.nn x))]
  have h4 : |future h u (x+a)-future h u x| ≤ future h v x := by
    unfold future
    rw [← integral_sub (future_int mar.curve hu _) (future_int mar.curve hu _),
      ← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (future_int mar.curve hv _)
    refine ae_of_all _ fun r => ?_
    rw [← mul_sub, Real.norm_eq_abs, abs_mul,abs_of_nonneg (mar.curve.nn r),add_right_comm]
  have h5 := (PastMap.exp_dist (future_nn mar.curve hu.nn (x+a))
      (future_nn mar.curve hu.nn x)).trans h4
  have h6 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (future_nn mar.curve hu.nn x))
  have h7 : |(z (x+a)-z x) * Real.exp (-future h u x)| ≤ (3*η+δ)*f x := by
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) h6).trans h3
  have h8 : |z (x+a)*(Real.exp (-future h u (x+a))-Real.exp (-future h u x))| ≤
      future h v x := by
    rw [abs_mul,abs_of_nonneg (hz.nn _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hz.ub _)).trans h5
  change |u (x+a)-u x| ≤ _
  rw [congrFun he (x+a),congrFun he x,update,update,abs_le]
  constructor <;> linarith [abs_le.mp h7,abs_le.mp h8]

end Margin
end Broad

def flipTime (u : ℝ → ℝ) (x : ℝ) := u (-x)

lemma Box.flip (hu : Box K u) : Box K (flipTime u) :=
  ⟨hu.meas.comp measurable_id.neg,fun _ => hu.nn _,fun _ => hu.ub _⟩

namespace Broad
variable {A δ L D ε η : ℝ} {f : ℝ → ℝ}

lemma Margin.reverse_error (mar : Margin h f A δ L D)
    (hz : Box 1 z) (hu : Box 1 u) (he : u = update h z u)
    (hnear : Near f z ε η) (hε : ε ∈ Set.Icc (0:ℝ) 1) (hη : η ∈ Set.Icc (0:ℝ) 1) (x : ℝ) :
    |future h (flipTime u) x - future h u (-x)| ≤ 6*D*(η+δ)*f x := by
  let C := (3*η+δ)*D*f x
  let g := clipped h A
  have hg := clip_curve mar.curve A
  have hh := mar.curve
  have hn := hη.1
  have hd := mar.pos
  have hD := zero_le_one.trans mar.slack
  have hF := mar.box.nn x
  have hp : 0 ≤ C := by unfold C; positivity
  let W := fun r => h r*(2*C) + 2*D*(g r*f (x+r) + g r*f (-x+r))
  have h1 : ∀ᵐ r ∂volume.restrict (Set.Ioi 0),
      ‖h r * flipTime u (x+r) - h r*u (-x+r)‖ ≤ W r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [← mul_sub, Real.norm_eq_abs,abs_mul,abs_of_nonneg (hh.nn _)]
    unfold W
    rcases le_or_gt r A with ha | ha
    · have hb : |r| ≤ A := by rwa [abs_of_pos hr]
      have h2 := mar.variation hz hu he hnear hε hn hb (-x)
      have h3 := mar.variation hz hu he hnear hε hn
        (a := -r) (by rwa [abs_neg]) (-x)
      rw [mar.even] at h2 h3
      have h4 : |flipTime u (x+r) - u (-x+r)| ≤ 2*C := by
        rw [flipTime,neg_add]
        exact (abs_sub_le _ (u (-x)) _).trans (by
          rw [abs_sub_comm (u (-x))]
          unfold C; linarith)
      apply (mul_le_mul_of_nonneg_left h4 (hh.nn _)).trans
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (add_nonneg
        (mul_nonneg (hg.nn _) (mar.box.nn _)) (mul_nonneg (hg.nn _) (mar.box.nn _))))
    · have h2 := mar.bound hz hu he hnear hε.1 hη.2
      have h3 := h2 (-(x+r))
      rw [mar.even] at h3
      have h4 : |flipTime u (x+r) - u (-x+r)| ≤ 2*D*f (x+r)+2*D*f (-x+r) := by
        apply (abs_sub _ _).trans
        rw [abs_of_nonneg (hu.flip.nn _),abs_of_nonneg (hu.nn _)]
        exact add_le_add h3 (h2 _)
      apply (mul_le_mul_of_nonneg_left h4 (hh.nn _)).trans
      rw [show g r = h r from mar.clip_eq ha.le]
      linarith [mul_nonneg (hh.nn r) hp]
  have hi := hh.int.restrict (s := Set.Ioi 0) |>.mul_const (2*C)
  have hj := future_int hg mar.box x
  have hk := future_int hg mar.box (-x)
  have hi' : Integrable W (volume.restrict (Set.Ioi 0)) :=
    hi.add ((hj.add hk).const_mul _)
  rw [future,future,← integral_sub (future_int hh hu.flip x) (future_int hh hu (-x)),
    ← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le hi' h1).trans
  have h5 := integral_add' hi ((hj.add hk).const_mul (2*D))
  rw [integral_mul_const,integral_const_mul, integral_add' hj hk] at h5
  change (∫ r in Set.Ioi (0:ℝ), W r) =
    area h*(2*C)+2*D*(future g f x+future g f (-x)) at h5
  rw [h5]
  have h6 := mar.tail (-x)
  rw [mar.even] at h6
  have h7 := mul_le_mul_of_nonneg_left (add_le_add (mar.tail x) h6) hD
  have h8 := mul_le_mul_of_nonneg_right hh.subcrit.le hp
  unfold g C at *
  linarith

def turn (h u : ℝ → ℝ) (x : ℝ) :=
  (1 - flipTime u x) * Real.exp (future h (flipTime u) x)

lemma turn_eq (h u : ℝ → ℝ) :
    flipTime u = update h (turn h u) (flipTime u) := by
  ext x
  rw [update,turn,mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one,sub_sub_cancel]

lemma exp_change {a : ℝ} (ha : a ≤ 1) :
    |Real.exp a - 1| ≤ Real.exp 1 * |a| := by
  have h1 := Real.add_one_le_exp a
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-a)) (Real.exp_pos a).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h2
  have h3 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) (abs_nonneg a)
  have h4 := mul_le_mul_of_nonneg_left (le_abs_self a) (Real.exp_pos a).le
  have h5 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp 1) (abs_nonneg a)
  rw [abs_le]
  constructor <;> linarith [neg_le_abs a, abs_nonneg a]

lemma Margin.turn_near (mar : Margin h f A δ L D)
    (hz : Box 1 z) (hu : Box 1 u) (he : u = update h z u)
    (hnear : Near f z ε η) (hε : ε ∈ Set.Icc (0:ℝ) 1) (hη : η ∈ Set.Icc (0:ℝ) 1) :
    Near f (turn h u) ε (η+Real.exp 1*6*D*(η+δ)) := by
  intro x
  let a := future h (flipTime u) x - future h u (-x)
  have h1 : a ≤ 1 := by
    unfold a
    linarith [future_bound mar.curve hu.flip x,mar.curve.subcrit,future_nn mar.curve hu.nn (-x)]
  have h2 := (exp_change h1).trans (mul_le_mul_of_nonneg_left
    (mar.reverse_error hz hu he hnear hε hη x) (Real.exp_pos _).le)
  have h3 := hnear (-x)
  rw [mar.even] at h3
  have h4 : turn h u x = z (-x)*Real.exp a := by
    rw [turn,flipTime,congrFun he (-x),update,sub_sub_cancel,mul_assoc,← Real.exp_add]
    unfold a
    rw [sub_eq_add_neg,add_comm]
  have h5 : |z (-x)*(Real.exp a - 1)| ≤ Real.exp 1 * (6*D*(η+δ)*f x) := by
    rw [abs_mul,abs_of_nonneg (hz.nn _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hz.ub _)).trans h2
  rw [h4,abs_le]
  constructor <;> linarith [abs_le.mp h3,abs_le.mp h5]

end Broad

namespace Broad

open Classical in
def fitted (h z : ℝ → ℝ) :=
  if H : ∃ u, Box 1 u ∧ Integrable u volume ∧ u = update h z u then H.choose
  else fun _ => 0

structure Valid (z : ℝ → ℝ) : Prop where
  box : Box 1 z
  pos : ∀ x, 0 < z x
  int : Integrable (complTest z) volume

structure Tilt (h z u : ℝ → ℝ) : Prop where
  curve : IsCurve h
  valid : Valid z
  box : Box 1 u
  int : Integrable u volume
  eqn : u = update h z u

lemma fitted_ok (hh : IsCurve h) (hz : Valid z) : Tilt h z (fitted h z) := by
  have H := solve hh hz.box hz.int
  rw [fitted,dite_eq_left H]
  exact ⟨hh,hz,H.choose_spec.1,H.choose_spec.2.1,H.choose_spec.2.2⟩

lemma Tilt.lt (ht : Tilt h z u) (x : ℝ) : u x < 1 := by
  rw [congrFun ht.eqn x,update]
  exact sub_lt_self _ (mul_pos (ht.valid.pos _) (Real.exp_pos _))

lemma Tilt.ge (ht : Tilt h z u) (x : ℝ) : 1-z x ≤ u x := by
  rw [congrFun ht.eqn x,update]
  exact sub_le_sub_left (mul_le_of_le_one_right (ht.valid.box.nn x)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (future_nn ht.curve ht.box.nn x)))) _

lemma Tilt.turn (ht : Tilt h z u) (hv : Valid (turn h u)) :
    fitted h (Broad.turn h u) = flipTime u := by
  have hf := fitted_ok ht.curve hv
  exact le_antisymm
    (solution_le ht.curve hv.box hf.box ht.box.flip hf.eqn (turn_eq _ _) le_rfl)
    (solution_le ht.curve hv.box ht.box.flip hf.box (turn_eq _ _) hf.eqn le_rfl)

lemma turn_meas (ht : Tilt h z u) : Measurable (turn h u) :=
  (measurable_const.sub ht.box.flip.meas).mul (future_meas ht.curve ht.box.flip.meas).exp

variable {ε δ η L A D : ℝ} {f : ℝ → ℝ}

structure Wide (h f : ℝ → ℝ) (A δ L D ε : ℝ) : Prop extends Margin h f A δ L D where
  small_delta : δ ≤ ε/2
  active : 0 < ε
  tiny : ε ≤ 1/4

namespace Wide
variable (wide : Wide h f A δ L D ε)
include wide

lemma protect (hm : Measurable z) (hnear : Near f z ε η) (hη : η ≤ ε/2) :
    Valid z ∧ (∀ x, f x/2 ≤ 1-z x) ∧ (∀ x, |x| ≤ L → z x ≤ 2*ε) := by
  have he := wide.tiny
  have hl := wide.active
  have hb (x) : f x/2 ≤ 1-z x ∧ 1-z x ≤ (1-ε/2)*f x := by
    have h1 := abs_le.mp (hnear x)
    have h2 := wide.box.nn x
    constructor <;> linarith [mul_le_mul_of_nonneg_right hη h2,
      mul_le_mul_of_nonneg_right he h2]
  have hp (x) : 0 < z x := by
    linarith [(hb x).2,mul_le_of_le_one_right
      (show 0 ≤ 1-ε/2 by linarith) (wide.box.ub x)]
  have hi : Integrable (complTest z) volume := by
    refine wide.int.mono_nonneg (measurable_const.sub hm).aestronglyMeasurable
      (ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · exact (div_nonneg (wide.box.nn x) (by norm_num : (0:ℝ) ≤ 2)).trans (hb x).1
    · exact (hb x).2.trans (mul_le_of_le_one_left (wide.box.nn x) (by linarith))
  refine ⟨⟨⟨hm,fun x => (hp x).le,fun x => by linarith [(hb x).1,wide.box.nn x]⟩,hp,hi⟩,
    fun x => (hb x).1,?_⟩
  intro x hx
  have h1 := (abs_le.mp (hnear x)).1
  linarith [wide.core x hx,wide.small_delta,
    mul_le_mul_of_nonneg_right hη (wide.box.nn x),
    mul_le_of_le_one_right hl.le (wide.box.ub x)]

lemma smaller (hg : IsCurve g) (hle : g ≤ h) : Wide g f A δ L D ε := by
  have he : area g ≤ area h := integral_mono hg.int.restrict wide.curve.int.restrict hle
  refine ⟨⟨wide.toCover.dominated hg hle,wide.slack,?_⟩,wide.small_delta,wide.active,wide.tiny⟩
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_left he _)
    (zero_le_one.trans wide.slack)) _).trans wide.room

end Wide

def go (h g : ℝ → ℝ) (i : ℕ) := if i % 2 = 0 then g else h

def chain (h g f : ℝ → ℝ) (ε : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun x => 1-(1-ε)*f x
  | i+1 => turn (go h g i) (fitted (go h g i) (chain h g f ε i))

def budget (D : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => budget D i + Real.exp 1*6*D*(budget D i+1)

lemma budget_control (hd : 1 ≤ D) : (∀ n, 0 ≤ budget D n) ∧ Monotone (budget D) := by
  have hd' := zero_le_one.trans hd
  have hb (n) : 0 ≤ budget D n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [budget]; positivity
  refine ⟨hb,monotone_nat_of_le_succ fun n => ?_⟩
  rw [budget]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (add_nonneg (hb n) zero_le_one))

lemma chain_valid (wide : Wide h f A δ L D ε) (other : Wide g f A δ L D ε)
    (n : ℕ) (hn : budget D n * δ ≤ ε/2) :
    Valid (chain h g f ε n) ∧ Near f (chain h g f ε n) ε (budget D n * δ) := by
  have hd := wide.pos
  obtain ⟨hb,hm⟩ := budget_control wide.slack
  induction n with
  | zero =>
    have he : Near f (chain h g f ε 0) ε (budget D 0 * δ) := by
      intro x; simp [chain,budget]
    have hmeas : Measurable (chain h g f ε 0) :=
      measurable_const.sub (measurable_const.mul wide.box.meas)
    exact ⟨(wide.protect hmeas he hn).1,he⟩
  | succ n ih =>
    have h1 := (mul_le_mul_of_nonneg_right (hm (Nat.le_succ n)) hd.le).trans hn
    obtain ⟨hv,he⟩ := ih h1
    have hw : Wide (go h g n) f A δ L D ε := by
      unfold go; split; exact other; exact wide
    have ht := fitted_ok hw.curve hv
    have h2 := hw.turn_near ht.valid.box ht.box ht.eqn he
      ⟨wide.active.le,by linarith [wide.tiny]⟩
      ⟨mul_nonneg (hb n) hd.le,by linarith [wide.tiny]⟩
    rw [show budget D n*δ + Real.exp 1*6*D*(budget D n*δ+δ) =
      budget D (n+1)*δ by rw [budget]; ring] at h2
    exact ⟨(wide.protect (turn_meas ht) h2 hn).1,h2⟩

end Broad

namespace Broad

def cushion (h : ℝ → ℝ) := 2/(1-area h)

lemma cushion_ge (hh : IsCurve h) : 1 ≤ cushion h :=
  (one_le_div (sub_pos.mpr hh.subcrit)).mpr (by linarith [hh.area_nn])

variable {A δ L D ε η : ℝ} {f : ℝ → ℝ}

lemma choose_wide (hh : IsCurve h) (hε : 0 < ε) (ht : ε ≤ 1/4)
    (J : ℕ) (R : ℝ) :
    ∃ A δ L f, Wide h f A δ L (cushion h) ε ∧ R ≤ L ∧ budget (cushion h) J*δ ≤ ε/2 := by
  have h1 := cushion_ge hh
  have h2 := (budget_control h1).1 J
  have hp := sub_pos.mpr hh.subcrit
  let δ := min ((1-area h)/4) (ε/2/(budget (cushion h) J+1))
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ (1-area h)/4 := min_le_left _ _
  have hb : δ*(budget (cushion h) J+1) ≤ ε/2 := (le_div_iff₀
    (show 0 < budget (cushion h) J+1 by positivity)).mp (min_le_right _ _)
  have hs : δ ≤ ε/2 := by linarith [mul_nonneg hd.le h2]
  obtain ⟨A,L,f,hR,hc⟩ := cover_exists hh hd (show δ < 1 by linarith) R
  refine ⟨A,δ,L,f,⟨⟨hc,h1,?_⟩,hs,hε,ht⟩,hR,by linarith⟩
  unfold cushion
  field_simp
  linarith

structure Stage (h f z : ℝ → ℝ) (A δ L D ε : ℝ) : Prop where
  wide : Wide h f A δ L D ε
  valid : Valid z
  near : ∃ η ∈ Set.Icc (0:ℝ) (ε/2), Near f z ε η

namespace Stage
variable (st : Stage h f z A δ L D ε)
include st

lemma fit : Tilt h z (fitted h z) := fitted_ok st.wide.curve st.valid

lemma below (x : ℝ) : f x/2 ≤ fitted h z x := by
  obtain ⟨η,hη,he⟩ := st.near
  exact ((st.wide.protect st.valid.box.meas he hη.2).2.1 x).trans (st.fit.ge x)

lemma above (x : ℝ) : fitted h z x ≤ 2*D*f x := by
  obtain ⟨η,hη,he⟩ := st.near
  exact st.wide.bound st.valid.box st.fit.box st.fit.eqn he st.wide.active.le
    (by linarith [st.wide.tiny,hη.2]) x

lemma core (x : ℝ) (hx : |x| ≤ L) : 1-fitted h z x ≤ 2*ε := by
  obtain ⟨η,hη,he⟩ := st.near
  have hb := (st.wide.protect st.valid.box.meas he hη.2).2.2 x hx
  linarith [st.fit.ge x]

lemma flat (x : ℝ) (hx : |x| ≤ 3*L/4) :
    |future h (fitted h z) x - area h| ≤ 3*ε := by
  have hh := st.wide.curve
  have h1 := st.fit.box
  have hg := clip_curve hh A
  have hp := st.wide.active
  have hi := hh.int.restrict (s := Set.Ioi 0) |>.mul_const (2*ε)
  have hj := hg.int.restrict (s := Set.Ioi 0)
  have hle (r) : h r - h r*fitted h z (x+r) ≤ h r*(2*ε) + clipped h A r := by
    rw [← mul_one_sub]
    rcases le_or_gt r 0 with ha|ha
    · simp [hh.2.2.1 _ ha,hg.2.2.1 _ ha]
    rcases le_or_gt r A with hr|hr
    · have h2 : |x+r| ≤ L := by
        linarith [abs_add_le x r,abs_of_pos ha,st.wide.space]
      exact (mul_le_mul_of_nonneg_left (st.core _ h2) (hh.nn _)).trans
        (le_add_of_nonneg_right (hg.nn _))
    · rw [st.wide.clip_eq hr.le]
      exact (mul_le_of_le_one_right (hh.nn _) (sub_le_self _ (h1.nn _))).trans
        (le_add_of_nonneg_left (mul_nonneg (hh.nn _) (by positivity)))
  have h2 := integral_mono (hh.int.restrict.sub (future_int hh h1 x)) (hi.add hj) hle
  rw [integral_sub' hh.int.restrict (future_int hh h1 x),integral_add' hi hj,integral_mul_const] at h2
  change area h - future h (fitted h z) x ≤ area h*(2*ε)+area (clipped h A) at h2
  rw [abs_le]
  constructor
  · linarith [st.wide.area_le,st.wide.small_delta,
      mul_le_of_le_one_left st.wide.pos.le st.wide.small.le,
      mul_le_of_le_one_left hp.le hh.subcrit.le]
  · linarith [future_bound hh h1 x]

end Stage

structure Rounds (h g : ℝ → ℝ) (A δ L D ε : ℝ) (J : ℕ) (f : ℝ → ℝ)
    (tests : ℕ → ℝ → ℝ) : Prop where
  left : ∀ i, i ≤ J → Stage h f (tests i) A δ L D ε
  right : ∀ i, i ≤ J → Stage g f (tests i) A δ L D ε
  mirror : ∀ i, i < J →
    fitted (go h g i) (tests (i+1)) = flipTime (fitted (go h g i) (tests i))

lemma rounds_exist (hh : IsCurve h) (hg : IsCurve g) (hle : g ≤ h)
    (hε : 0 < ε) (ht : ε ≤ 1/4) (J : ℕ) (R : ℝ) :
    ∃ A δ L f tests, R ≤ L ∧ Rounds h g A δ L (cushion h) ε J f tests := by
  obtain ⟨A,δ,L,f,hw,hL,hb⟩ := choose_wide hh hε ht J R
  have hg' := hw.smaller hg hle
  obtain ⟨hn,hm⟩ := budget_control hw.slack
  have h1 (i : ℕ) (hi : i ≤ J) := (mul_le_mul_of_nonneg_right (hm hi) hw.pos.le).trans hb
  have h2 (i : ℕ) (hi : i ≤ J) := chain_valid hw hg' i (h1 i hi)
  have h3 {k} (hk : Wide k f A δ L (cushion h) ε) (i : ℕ) (hi : i ≤ J) :
      Stage k f (chain h g f ε i) A δ L (cushion h) ε :=
    ⟨hk,(h2 i hi).1,_,⟨mul_nonneg (hn i) hw.pos.le,h1 i hi⟩,(h2 i hi).2⟩
  refine ⟨A,δ,L,f,chain h g f ε,hL,h3 hw,h3 hg',?_⟩
  intro i hi
  have hk : IsCurve (go h g i) := by unfold go; split; exact hg; exact hh
  exact (fitted_ok hk (h2 i hi.le).1).turn (h2 (i+1) hi).1

end Broad

namespace Steps
variable {f : ℝ → ℝ}

def Approx (f : ℝ → ℝ) := ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∃ l r c : Fin k → ℝ,
  (∫ x, |f x - combination l r c x|) < ε

lemma single (l r c : ℝ) : Approx ((Set.Ioc l r).indicator (fun _ => c)) := by
  intro ε he
  refine ⟨1,fun _ => l,fun _ => r,fun _ => c,?_⟩
  have h (x : ℝ) : (Set.Ioc l r).indicator (fun _ => c) x =
      combination (fun _ : Fin 1 => l) (fun _ => r) (fun _ => c) x := by
    by_cases hx : x ∈ Set.Ioc l r <;> simp [combination,segment,hx]
  simp [h,he]

lemma abs_add_int (hf : Integrable f volume) (hg : Integrable g volume) :
    (∫ x, |f x+g x|) ≤ (∫ x, |f x|)+(∫ x, |g x|) := by
  rw [← integral_add hf.abs hg.abs]
  exact integral_mono (hf.add hg).abs (hf.abs.add hg.abs) (fun _ => abs_add_le _ _)

lemma Approx.add (hf : Approx f) (hg : Approx g) (hi : Integrable f volume)
    (hj : Integrable g volume) : Approx (f+g) := by
  intro ε he
  obtain ⟨k,l,r,c,h1⟩ := hf _ (half_pos he)
  obtain ⟨j,p,q,d,h2⟩ := hg _ (half_pos he)
  refine ⟨k+j,Fin.append l p,Fin.append r q,Fin.append c d,?_⟩
  have heq (x) : combination (Fin.append l p) (Fin.append r q) (Fin.append c d) x =
      combination l r c x + combination p q d x := by
    unfold combination
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]
  simp_rw [Pi.add_apply,heq,add_sub_add_comm]
  refine (abs_add_int (hi.sub (combination_int l r c)) (hj.sub (combination_int p q d))).trans_lt ?_
  simp only [Pi.sub_apply]
  linarith

lemma Approx.neg (hf : Approx f) : Approx (-f) := by
  intro ε he
  obtain ⟨k,l,r,c,h1⟩ := hf _ he
  refine ⟨k,l,r,-c,?_⟩
  simpa only [combination,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,neg_sub_neg,abs_sub_comm] using h1

lemma of_limit {a : ℕ → ℝ → ℝ} (hf : Integrable f volume)
    (hi : ∀ n, Integrable (a n) volume) (ha : ∀ n, Approx (a n))
    (ht : Tendsto (fun n => ∫ x, |a n x-f x|) atTop (𝓝 0)) : Approx f := by
  intro ε he
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (half_pos he))).exists
  obtain ⟨k,l,r,c,h1⟩ := ha n _ (half_pos he)
  refine ⟨k,l,r,c,?_⟩
  have h2 := abs_add_int (hf.sub (hi n)) ((hi n).sub (combination_int l r c))
  simp only [Pi.sub_apply,sub_add_sub_cancel,abs_sub_comm (f _) (a n _)] at h2
  exact h2.trans_lt (by linarith [show (∫ x, |a n x-f x|) < ε/2 from hn])

lemma grow {s : Set ℝ} {a : ℕ → Set ℝ} (c : ℝ)
    (hs : MeasurableSet s) (hfin : volume s < ⊤)
    (hm : ∀ n, MeasurableSet (a n)) (hsub : ∀ n, a n ⊆ s)
    (hu : ∀ x ∈ s, ∀ᶠ n in atTop, x ∈ a n)
    (ha : ∀ n, Approx ((a n).indicator (fun _ => c))) :
    Approx (s.indicator (fun _ => c)) := by
  have hj {t : Set ℝ} (ht : MeasurableSet t) (hle : t ⊆ s) :
      Integrable (t.indicator (fun _ => c)) volume :=
    (integrable_indicator_iff ht).mpr (integrableOn_const ((measure_mono hle).trans_lt hfin).ne)
  have hi := hj hs Set.Subset.rfl
  apply of_limit hi (fun n => hj (hm n) (hsub n)) ha
  rw [← integral_zero ℝ ℝ (μ := volume)]
  apply tendsto_integral_of_dominated_convergence _
    (fun n => ((hj (hm n) (hsub n)).sub hi).abs.aestronglyMeasurable) hi.abs
  · intro n
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ a n
    · simp [hx,hsub n hx]
    · simp [hx]
  · refine ae_of_all _ fun x => ?_
    apply tendsto_const_nhds.congr'
    by_cases hx : x ∈ s
    · filter_upwards [hu x hx] with n hn
      simp [hx,hn]
    · exact Eventually.of_forall fun n => by simp [hx,mt (@hsub n x) hx]

lemma on_box (c l r : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    Approx ((s ∩ Set.Ioc l r).indicator (fun _ => c)) := by
  let I := Set.Ioc l r
  let W (t : Set ℝ) := (t ∩ I).indicator (fun _ => c)
  have hi (t : Set ℝ) (ht : MeasurableSet t) : Integrable (W t) volume :=
    (integrable_indicator_iff (ht.inter measurableSet_Ioc)).mpr
      ((integrableOn_const measure_Ioc_lt_top.ne).mono_set Set.inter_subset_right)
  have hzero : Approx ((∅ : Set ℝ).indicator (fun _ => c)) := by
    simpa using single 0 0 c
  apply MeasurableSpace.induction_on_inter (C := fun t _ => Approx (W t))
    (borel_eq_generateFrom_Ioc ℝ) (isPiSystem_Ioc id id) _ _ _ _ s hs
  · simpa [W] using hzero
  · rintro _ ⟨a,b,_,rfl⟩
    unfold W I
    rw [Set.Ioc_inter_Ioc]
    exact single _ _ _
  · intro t ht ha
    have h1 := (single l r c).add ha.neg
      ((integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const measure_Ioc_lt_top.ne))
      (hi _ ht).neg
    rw [← sub_eq_add_neg] at h1
    have he : tᶜ ∩ I = I \ (t ∩ I) := by ext; simp; tauto
    unfold W
    rw [he,Set.indicator_sdiff Set.inter_subset_right]
    exact h1
  · intro t hdis hm ha
    let R (n : ℕ) := ⋃ i < n, t i
    have hr (n) : MeasurableSet (R n) := MeasurableSet.iUnion
      (fun i => MeasurableSet.iUnion fun _ => hm i)
    have h1 (n : ℕ) : Approx (W (R n)) := by
      induction n with
      | zero => simpa [R,W] using hzero
      | succ n ih =>
        have he : W (R (n+1)) = W (R n) + W (t n) := by
          have hr' : R (n+1) = R n ∪ t n := Set.biUnion_lt_succ t n
          rw [hr']
          unfold W
          rw [Set.union_inter_distrib_right, Set.indicator_union_of_disjoint]
          · rfl
          apply Disjoint.mono Set.inter_subset_left Set.inter_subset_left
          exact Set.disjoint_iUnion_left.mpr fun i => Set.disjoint_iUnion_left.mpr
            fun hi => hdis (ne_of_lt hi)
        rw [he]
        exact ih.add (ha n) (hi _ (hr _)) (hi _ (hm _))
    apply grow c ((MeasurableSet.iUnion hm).inter measurableSet_Ioc)
      ((measure_mono Set.inter_subset_right).trans_lt measure_Ioc_lt_top)
      (fun n => (hr n).inter measurableSet_Ioc) _ _ h1
    · intro n x hx
      obtain ⟨i,_,hi⟩ := Set.mem_iUnion₂.mp hx.1
      exact ⟨Set.mem_iUnion.mpr ⟨i,hi⟩,hx.2⟩
    · intro x hx
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx.1
      filter_upwards [eventually_gt_atTop i] with n hn
      exact ⟨Set.mem_iUnion₂.mpr ⟨i,hn,hi⟩,hx.2⟩

lemma approx (hf : Integrable f volume) : Approx f := by
  refine Integrable.induction Approx ?_ (fun _ _ _ i j ha hb => Approx.add ha hb i j) ?_ ?_ hf
  · intro c s hs hfin
    apply grow c hs hfin (fun n : ℕ => hs.inter (measurableSet_Ioc (a := -(n:ℝ)) (b := n)))
      (fun _ => Set.inter_subset_left) _ (fun n => on_box c _ _ hs)
    intro x hx
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop |x|)] with n hn
    exact ⟨hx,(abs_lt.mp hn).1,(abs_lt.mp hn).2.le⟩
  · apply IsSeqClosed.isClosed
    intro a u ha ht
    apply of_limit (L1.integrable_coeFn u) (fun n => L1.integrable_coeFn (a n)) ha
    simpa only [L1.dist_eq_integral_dist,Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp ht
  · intro u v he _ ha ε hε
    obtain ⟨k,l,r,c,h⟩ := ha _ hε
    refine ⟨k,l,r,c,?_⟩
    exact lt_of_eq_of_lt (integral_congr_ae (he.mono fun x hx => by rw [hx])) h

end Steps

def laplace (P : Measure Ω) (B : Ω → ℝ → ℝ) (f : ℝ → ℝ) :=
  ∫ ω, weight B f ω ∂P

namespace Steps
open PastMap

def capped (P : Measure Ω) (B : Ω → ℝ → ℝ) (f : ℝ → ℝ) :=
  ∫ ω, Real.exp (-max (pairing B f ω) 0) ∂P

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma cap_dist (hB : IsStationaryBackground P B) :
    ∃ β : ℝ, 0 < β ∧ ∀ f g : ℝ → ℝ, Measurable f → Integrable f volume →
      Measurable g → Integrable g volume →
      |capped P B f - capped P B g| ≤ β*∫ x, |f x-g x| := by
  obtain ⟨β,hp,hmean⟩ := mean_pair hB
  refine ⟨β,hp,fun f g hf hi hg hj => ?_⟩
  have hd : Source (fun x => |f x-g x|) :=
    ⟨(hf.sub hg).abs, fun _ => abs_nonneg _,(hi.sub hj).abs⟩
  have hc {a : ℝ → ℝ} (ha : Measurable a) :
      Integrable (fun ω => Real.exp (-max (pairing B a ω) 0)) P :=
    exp_int ((show Measurable (pairing B a) from pair_meas hB ha).max measurable_const)
      (fun _ => le_max_right _ _)
  unfold capped
  rw [← hmean _ hd.meas hd.int,← integral_sub (hc hf) (hc hg),← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hd.weighted hB)
  filter_upwards [pairing_sub hB hf hi hg hj] with ω hw
  rw [Real.norm_eq_abs]
  apply (exp_dist (le_max_right _ _) (le_max_right _ _)).trans
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [← hw,← Real.norm_eq_abs]
  have h1 := norm_integral_le_integral_norm (fun x => B ω x * (f x-g x)) (μ := volume)
  simp_rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hB.2.1 ω _)] at h1
  rwa [Real.norm_eq_abs]

lemma combination_caps (hB : IsStationaryBackground P B) {k : ℕ} (l r c : Fin k → ℝ) :
    capped P B (combination l r c) =
      ∫ v, Real.exp (-max (∑ i, c i*v i) 0) ∂intervalLaw P B l r := by
  have hm : Measurable (fun ω i => intervalMass B (l i) (r i) ω) :=
    Measurable.of_eval fun _ => mass_meas hB _ _
  have hms : Measurable (fun v : Fin k → ℝ => ∑ i, c i*v i) :=
    Finset.measurable_sum _ (fun i _ => measurable_const.mul (measurable_pi_apply i))
  rw [intervalLaw,integral_map (f := fun v : Fin k → ℝ => Real.exp (-max (∑ i, c i*v i) 0)) hm.aemeasurable
    (hms.max measurable_const).neg.exp.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [pairing_combination hB l r c] with ω hw
  rw [hw]

omit [IsProbabilityMeasure P] in
lemma cap_eq (hw : IsStationaryBackground P B) {f : ℝ → ℝ} (hf : Source f) :
    laplace P B f = capped P B f := by
  unfold laplace capped weight
  simp_rw [fun ω => max_eq_left (hf.pair_nn hw ω)]
  rfl

lemma same_cap (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (he : SameBackground P B P' B') {f : ℝ → ℝ} (hf : Source f) :
    laplace P B f = laplace P' B' f := by
  rw [cap_eq hB hf,cap_eq hB' hf]
  obtain ⟨β,hp,h1⟩ := cap_dist hB
  obtain ⟨γ,hq,h2⟩ := cap_dist hB'
  by_contra h
  let d := |capped P B f-capped P' B' f|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨k,l,r,c,hc⟩ := approx hf.int _ (div_pos hd (add_pos hp hq))
  have h3 := h1 _ _ hf.meas hf.int (combination_meas l r c) (combination_int _ _ _)
  have h4 := h2 _ _ (combination_meas l r c) (combination_int _ _ _) hf.meas hf.int
  have h5 := abs_sub_le (capped P B f) (capped P B (combination l r c)) (capped P' B' f)
  rw [combination_caps hB,he,← combination_caps hB'] at h5 h3
  simp_rw [abs_sub_comm (combination l r c _) (f _)] at h4
  rw [lt_div_iff₀ (add_pos hp hq)] at hc
  unfold d at hc
  linarith

end Steps

def reversed (B : Ω → ℝ → ℝ) (ω : Ω) := flipTime (B ω)

omit [MeasurableSpace Ω] in
lemma reversed_mass (B : Ω → ℝ → ℝ) (l r : ℝ) :
    intervalMass (reversed B) l r = intervalMass B (-r) (-l) := by
  ext ω
  unfold intervalMass
  rw [← integral_Ico_eq_integral_Ioc (x := -r),← integral_indicator measurableSet_Ico,
    ← integral_neg_eq_self ((Set.Ico (-r) (-l)).indicator (B ω)),← integral_indicator measurableSet_Ioc]
  simp [Set.indicator, reversed, flipTime, and_comm]

lemma IsBackground.mirror (hB : IsBackground P B) : SameBackground P (reversed B) P B := by
  intro k l r
  unfold intervalLaw
  simp_rw [reversed_mass]
  exact hB.2 k l r

lemma IsBackground.reversed (hB : IsBackground P B) :
    IsStationaryBackground P (QuakeTiming.reversed B) := by
  refine ⟨hB.1.1.comp (measurable_fst.prodMk measurable_snd.neg),
    fun ω x => hB.1.2.1 _ _,?_,fun k l r a => ?_⟩
  · obtain ⟨β,hp,hm⟩ := hB.1.2.2.1
    exact ⟨β,hp,(Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hm⟩
  · rw [hB.mirror,hB.mirror,hB.1.2.2.2 k l r a]

lemma IsBackground.laplace_flip [IsProbabilityMeasure P] (hB : IsBackground P B)
    {f : ℝ → ℝ} (hf : PastMap.Source f) :
    laplace P B (flipTime f) = laplace P B f := by
  apply Eq.trans _ (Steps.same_cap hB.reversed hB.1 hB.mirror hf)
  apply integral_congr_ae
  refine ae_of_all _ fun ω => ?_
  unfold weight
  rw [← integral_neg_eq_self (fun x => B ω x * flipTime f x)]
  simp [flipTime,QuakeTiming.reversed]

lemma IsStationaryBackground.laplace_shift [IsProbabilityMeasure P]
    (hB : IsStationaryBackground P B) {f : ℝ → ℝ} (hf : PastMap.Source f) (a : ℝ) :
    laplace P B (fun x => f (x-a)) = laplace P B f := by
  have he := Steps.same_cap (hB.translate_by a) hB (translate_law hB a) hf
  unfold laplace at *
  rwa [translate_weight] at he

namespace Inside
open Signed
variable {V W : ℝ → ℂ} {C : ℝ}

structure Base (c : ℝ → ℝ) : Prop extends Box 1 c where
  int : Integrable (complTest c) volume

lemma start {c : ℝ → ℝ} (hh : IsCurve h) (hc : Base c) :
    Box 1 (Broad.fitted h c) ∧ Integrable (Broad.fitted h c) volume ∧
    Broad.fitted h c = update h c (Broad.fitted h c) := by
  have H := solve hh hc.toBox hc.int
  rw [Broad.fitted, dite_eq_left H]
  exact H.choose_spec

variable {c : ℝ → ℝ} {l t : ℝ} {w : ℂ}

def wire (c : ℝ → ℝ) (l : ℝ) (w : ℂ) (x : ℝ) : ℂ :=
  if x ≤ 0 then c x else if x ≤ l then -w * c x else c x

lemma wire_meas (hc : Base c) (l : ℝ) (w : ℂ) : Measurable (wire c l w) :=
  (Complex.measurable_ofReal.comp hc.meas).piecewise measurableSet_Iic
    ((measurable_const.mul (Complex.measurable_ofReal.comp hc.meas)).piecewise measurableSet_Iic (Complex.measurable_ofReal.comp hc.meas))

lemma wire_bound (hc : Base c) (hw : ‖w‖ ≤ C) (hC : 1 ≤ C) (l x : ℝ) :
    ‖wire c l w x‖ ≤ if 0 < x then C else 1 := by
  rcases le_or_gt x 0 with hx | hx
  · simpa [wire, hx, hx.not_gt, Real.norm_eq_abs, abs_of_nonneg (hc.nn x)] using hc.ub x
  · simp only [wire, ite_eq_right hx.not_ge, ite_eq_left hx]
    split
    · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc.nn x)]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hc.ub x)).trans hw
    · simpa [Real.norm_eq_abs, abs_of_nonneg (hc.nn x)] using (hc.ub x).trans hC

lemma wire_pulse (hc : Base c) (l : ℝ) (w : ℂ)
    (x : ℝ) (hx : x ∉ Set.Ioc 0 l) : ‖wire c l w x‖ ≤ 1 := by
  rcases le_or_gt x 0 with h0 | h0
  · simpa [wire, h0, Real.norm_eq_abs, abs_of_nonneg (hc.nn x)] using hc.ub x
  · simpa [wire, Real.norm_eq_abs, abs_of_nonneg (hc.nn x), h0.not_ge, show ¬ x ≤ l from fun h => hx ⟨h0,h⟩] using hc.ub x

lemma step_upper (hh : IsCurve h) (hc : Base c) (hw : ‖w‖ ≤ C) (hC : 1 ≤ C)
    (hv : Good (1+C) V) (x : ℝ) :
    ‖step h (wire c l w) V x‖ ≤ 1+C := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_mul]
  exact add_le_add_right ((mul_le_of_le_one_right (norm_nonneg _) (hexp hh hv x)).trans
    ((wire_bound hc hw hC l x).trans (by split <;> simp [hC]))) _

lemma step_outside (hh : IsCurve h) (hc : Base c) (hv : Good C V)
    {x : ℝ} (hx : x ∉ Set.Ioc (0 : ℝ) l) : 0 ≤ (step h (wire c l w) V x).re := by
  rw [step, Complex.sub_re, Complex.one_re]
  apply sub_nonneg.mpr
  apply (Complex.re_le_norm _).trans
  rw [norm_mul]
  exact product_le_unit (wire_pulse hc l w x hx) (norm_nonneg _) (hexp hh hv x)

def iter (h c : ℝ → ℝ) (l : ℝ) (w : ℂ) (n : ℕ) :=
  (step h (wire c l w))^[n] (fun x => ↑(Broad.fitted h c x))

lemma iter_succ (h c : ℝ → ℝ) (l : ℝ) (w : ℂ) (n : ℕ) :
    iter h c l w (n+1) = step h (wire c l w) (iter h c l w n) :=
  Function.iterate_succ_apply' _ _ _

lemma iter_meas (hh : IsCurve h) (hc : Base c) (l : ℝ) (w : ℂ) (n : ℕ) :
    Measurable (iter h c l w n) := by
  induction n with
  | zero => exact Complex.measurable_ofReal.comp (start hh hc).1.meas
  | succ n ih => rw [iter_succ]; exact step_meas hh (wire_meas hc _ _) ih

def realWire (c : ℝ → ℝ) (l t : ℝ) (x : ℝ) :=
  if x ≤ 0 then c x else if x ≤ l then -t * c x else c x

lemma step_real (h c f : ℝ → ℝ) (l t x : ℝ) :
    step h (wire c l t) (fun y => f y) x = (update h (realWire c l t) f x : ℂ) := by
  have hz : wire c l t x = (realWire c l t x : ℂ) := by unfold wire realWire; split_ifs <;> simp
  simp [step, H_real, hz, update, Complex.ofReal_exp]

lemma iter_real (h c : ℝ → ℝ) (l t : ℝ) (n : ℕ) :
    ∃ f : ℝ → ℝ, iter h c l t n = fun x => (f x : ℂ) := by
  induction n with
  | zero => exact ⟨Broad.fitted h c, rfl⟩
  | succ n ih =>
    obtain ⟨f, hf⟩ := ih
    rw [iter_succ, hf]
    exact ⟨_, funext (step_real h c f l t)⟩


lemma first_good (hh : IsCurve h) (hc : Base c) (hC : 1 ≤ C) (l : ℝ) (w : ℂ) :
    Good (1+C) (iter h c l w 0) := by
  have hb := (start hh hc).1
  refine ⟨iter_meas hh hc l w 0,hb.nn,fun x => ?_⟩
  change ‖(Broad.fitted h c x : ℂ)‖ ≤ _
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb.nn x)]
  linarith [hb.ub x]

lemma real_good (hh : IsCurve h) (hc : Base c) (ht : -(1/2 : ℝ) < t)
    (hw : ‖(t : ℂ)‖ ≤ C) (hC : 1 ≤ C) (l : ℝ) (n : ℕ) :
    Good (1+C) (iter h c l t n) ∧
    ∀ x ∈ Set.Ioc (0 : ℝ) l, 1/2 ≤ (iter h c l t (n+1) x).re := by
  have base (m : ℕ) (hv : Good (1+C) (iter h c l t m)) :
      ∀ x ∈ Set.Ioc (0 : ℝ) l, 1/2 ≤ (iter h c l t (m+1) x).re := by
    intro x hx
    obtain ⟨f, hf⟩ := iter_real h c l t m
    rw [hf] at hv
    rw [iter_succ, hf, step_real, Complex.ofReal_re, update, realWire,
      ite_eq_right hx.1.not_ge, ite_eq_left hx.2]
    have hn : ∀ x, 0 ≤ f x := hv.nn
    have hub := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (future_nn hh hn x))
    have h1 := product_le_unit (hc.ub x) (Real.exp_pos _).le hub
    have h2 := mul_nonneg (hc.nn x) (Real.exp_pos (-future h f x)).le
    linarith [mul_le_mul_of_nonneg_right (by linarith : -t ≤ 1/2) h2]
  suffices hg : Good (1+C) (iter h c l t n) from ⟨hg, base n hg⟩
  induction n with
  | zero => exact first_good hh hc hC _ _
  | succ n ih =>
    refine ⟨iter_meas hh hc _ _ _, fun x => ?_, ?_⟩
    · by_cases hx : x ∈ Set.Ioc (0 : ℝ) l
      · exact (by norm_num : (0:ℝ) ≤ 1/2).trans (base n ih x hx)
      · rw [iter_succ]; exact step_outside hh hc ih hx
    · rw [iter_succ]; exact step_upper hh hc hw hC ih

lemma step_variation (hh : IsCurve h) (θ : Tilt h C l) (hc : Base c)
    (hv : Good (1+C) V) (hw : Good (1+C) W) (hw' : ‖w‖ ≤ C) (hC : 1 ≤ C)
    (he : ∀ x, ‖V x - W x‖ ≤ 1/2 * θ.w x)
    (hb : ‖w - t‖ ≤ (1 - θ.α)/2 * θ.δ) (x : ℝ) :
    ‖step h (wire c l w) V x - step h (wire c l t) W x‖ ≤ 1/2 * θ.w x := by
  have hdiff := step_dist hh θ hv hw (wire_bound hc hw' hC l) (by norm_num) he x
  apply (norm_sub_le_norm_sub_add_norm_sub _ (step h (wire c l w) W x) _).trans
  have hnext : ‖step h (wire c l w) W x - step h (wire c l t) W x‖ ≤
      (1 - θ.α)/2 * θ.w x := by
    have hn := half_pos (sub_pos.mpr θ.lt)
    rw [step, step, sub_sub_sub_cancel_left, ← sub_mul, norm_mul]
    apply (mul_le_of_le_one_right (norm_nonneg _) (hexp hh hw x)).trans
    by_cases hx : x ∈ Set.Ioc (0 : ℝ) l
    · rw [wire, wire, ite_eq_right hx.1.not_ge, ite_eq_right hx.1.not_ge,
        ite_eq_left hx.2, ite_eq_left hx.2, ← sub_mul, neg_sub_neg, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc.nn x)]
      apply (mul_le_of_le_one_right (norm_nonneg _) (hc.ub x)).trans
      exact hb.trans (mul_le_mul_of_nonneg_left (θ.lower x hx.2) hn.le)
    · have heq : wire c l t x = wire c l w x := by
        unfold wire
        split
        · rfl
        · rename_i h
          rw [ite_eq_right (show ¬ x ≤ l from fun h' => hx ⟨lt_of_not_ge h,h'⟩),
            ite_eq_right (show ¬ x ≤ l from fun h' => hx ⟨lt_of_not_ge h,h'⟩)]
      rw [heq, sub_self, norm_zero]
      exact mul_nonneg hn.le (θ.box.nn _)
  linarith

lemma disk_good (hh : IsCurve h) (θ : Tilt h C l) (hc : Base c) (ht : -(1/2 : ℝ) < t)
    (hC : 1 ≤ C) (ht' : ‖(t : ℂ)‖ ≤ C) (hw : ‖w‖ ≤ C)
    (hb : ‖w - t‖ ≤ (1 - θ.α)/2 * θ.δ) (n : ℕ) :
    Good (1+C) (iter h c l w n) ∧
      ∀ x, ‖iter h c l w n x - iter h c l t n x‖ ≤ 1/2 * θ.w x := by
  induction n with
  | zero =>
    refine ⟨first_good hh hc hC _ _, fun x => ?_⟩
    simpa [iter] using mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (θ.box.nn x)
  | succ n ih =>
    have hr := real_good hh hc ht ht' hC l n
    have hd (x) : ‖iter h c l w (n+1) x - iter h c l t (n+1) x‖ ≤ 1/2 * θ.w x := by
      rw [iter_succ, iter_succ]
      exact step_variation hh θ hc ih.1 hr.1 hw hC ih.2 hb x
    refine ⟨⟨iter_meas hh hc _ _ _, fun x => ?_, ?_⟩, hd⟩
    · by_cases hx : x ∈ Set.Ioc (0 : ℝ) l
      · have hn := (Complex.abs_re_le_norm _).trans (hd x)
        rw [Complex.sub_re, abs_le] at hn
        linarith [hr.2 x hx, θ.box.ub x]
      · rw [iter_succ]; exact step_outside hh hc ih.1 hx
    · rw [iter_succ]; exact step_upper hh hc hw hC ih.1

def limitV (h c : ℝ → ℝ) (l : ℝ) (w : ℂ) (x : ℝ) :=
  atTop.limUnder (fun n => iter h c l w n x)

structure Regular (h c : ℝ → ℝ) (l C : ℝ) (w : ℂ) : Prop where
  one : 1 ≤ C
  norm : ‖w‖ ≤ C
  good : ∀ n, Good (1+C) (iter h c l w n)

lemma regular_near (hh : IsCurve h) (hc : Base c) (l : ℝ) (ht : -(1/2 : ℝ) < t) :
    ∃ C : ℝ, ∃ S : Set ℂ, IsOpen S ∧ (t : ℂ) ∈ S ∧ ∀ w ∈ S, Regular h c l C w := by
  let C := 1 + ‖(t : ℂ)‖
  obtain ⟨θ⟩ := has_tilt hh C l
  let R := (1 - θ.α)/2 * θ.δ
  have hp : 0 < R := mul_pos (half_pos (sub_pos.mpr θ.lt)) θ.pos
  refine ⟨C, Metric.ball t (min 1 R), Metric.isOpen_ball,
    Metric.mem_ball_self (lt_min zero_lt_one hp), fun w hw => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, lt_min_iff] at hw
  have h1 : ‖w‖ ≤ C := (norm_le_norm_sub_add w t).trans (add_le_add_left hw.1.le _)
  have h2 : 1 ≤ C := le_add_of_nonneg_right (norm_nonneg _)
  exact ⟨h2, h1, fun n => (disk_good hh θ hc ht h2 (le_add_of_nonneg_left zero_le_one)
    h1 hw.2.le n).1⟩


lemma iter_tail (hh : IsCurve h) (hc : Base c) (w : ℂ) (hl : 0 < l) (n : ℕ)
    {x : ℝ} (hx : l < x) : iter h c l w n x = (Broad.fitted h c x : ℂ) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have eq : H h (iter h c l w n) x = (future h (Broad.fitted h c) x : ℂ) := by
      rw [← H_real]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      rw [ih (hx.trans (lt_add_of_pos_right _ hr))]
    rw [iter_succ, step, eq,congrFun (start hh hc).2.2 x]
    simp [wire, hx.not_ge, (hl.trans hx).not_ge, update,Complex.ofReal_exp]

lemma iter_dist (hh : IsCurve h) (hc : Base c) (hl : 0 < l)
    (θ : Tilt h C l) (hr : Regular h c l C w) (n m : ℕ) (x : ℝ) :
    ‖iter h c l w (n+m) x - iter h c l w n x‖ ≤
      ((2+C)/θ.δ * θ.α^n) * θ.w x := by
  have h1 := hr.one
  have hp := θ.pos
  induction n generalizing x with
  | zero =>
    rw [zero_add, pow_zero, mul_one]
    rcases le_or_gt x l with hx | hx
    · apply (norm_sub_le _ _).trans
      have h2 : ‖iter h c l w 0 x‖ ≤ 1 := by
        have hb := (start hh hc).1
        change ‖(Broad.fitted h c x : ℂ)‖ ≤ _
        simpa [Real.norm_eq_abs,abs_of_nonneg (hb.nn x)] using hb.ub x
      apply (show ‖iter h c l w m x‖ + ‖iter h c l w 0 x‖ ≤ 2+C by
        linarith [(hr.good m).ub x]).trans
      rw [div_mul_eq_mul_div, le_div_iff₀ hp]
      exact mul_le_mul_of_nonneg_left (θ.lower x hx) (by linarith)
    · rw [iter_tail hh hc _ hl m hx, iter_tail hh hc _ hl 0 hx, sub_self,norm_zero]
      exact mul_nonneg (div_nonneg (by linarith) hp.le) (θ.box.nn x)
  | succ n ih =>
    rw [Nat.succ_add, iter_succ, iter_succ, pow_succ, ← mul_assoc]
    exact step_dist hh θ (hr.good _) (hr.good _) (wire_bound hc hr.norm hr.one _)
      (mul_nonneg (div_nonneg (by linarith) hp.le) (pow_nonneg θ.nn _)) ih x

lemma iter_tendsto (hh : IsCurve h) (hc : Base c) (hl : 0 < l)
    (hr : Regular h c l C w) (x : ℝ) :
    Tendsto (fun n => iter h c l w n x) atTop (𝓝 (limitV h c l w x)) := by
  obtain ⟨θ⟩ := has_tilt hh C l
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε he
  have ht : Tendsto (fun n : ℕ => ((2+C)/θ.δ * θ.α^n) * θ.w x) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one θ.nn θ.lt).const_mul
      ((2+C)/θ.δ)).mul_const (θ.w x)
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds he)).exists
  refine ⟨n, fun k hk => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [dist_eq_norm]
  exact (iter_dist hh hc hl θ hr n m x).trans_lt hn

lemma limit_good (hh : IsCurve h) (hc : Base c) (hl : 0 < l)
    (hr : Regular h c l C w) : Good (1+C) (limitV h c l w) := by
  have ht := iter_tendsto hh hc hl hr
  exact ⟨measurable_of_tendsto_metrizable (fun n => (hr.good n).meas)
    (tendsto_pi_nhds.mpr ht), fun x => ge_of_tendsto
      ((Complex.continuous_re.tendsto _).comp (ht x)) (Eventually.of_forall fun n =>
        (hr.good n).nn x), fun x => le_of_tendsto (ht x).norm
      (Eventually.of_forall fun n => (hr.good n).ub x)⟩

lemma limit_eq (hh : IsCurve h) (hc : Base c) (hl : 0 < l)
    (hr : Regular h c l C w) :
    limitV h c l w = step h (wire c l w) (limitV h c l w) := by
  have ht := iter_tendsto hh hc hl hr
  funext x
  have ht' : Tendsto (fun n => step h (wire c l w) (iter h c l w n) x)
      atTop (𝓝 (limitV h c l w x)) := by
    simp_rw [← iter_succ]
    exact (ht x).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique ht' (tendsto_const_nhds.sub
    (tendsto_const_nhds.mul (hlim hh hr.good ht x).neg.cexp))

lemma limit_hol (hh : IsCurve h) (hc : Base c) (hl : 0 < l)
    {S : Set ℂ} (hs : IsOpen S) (hr : ∀ w ∈ S, Regular h c l C w) (x : ℝ) :
    DifferentiableOn ℂ (fun w => limitV h c l w x) S := by
  have hd (n : ℕ) (x : ℝ) : DifferentiableOn ℂ (fun w => iter h c l w n x) S := by
    induction n generalizing x with
    | zero => exact differentiableOn_const _
    | succ n ih =>
      have hz : DifferentiableOn ℂ (fun w => wire c l w x) S := by
        unfold wire
        by_cases hx : x ≤ 0
        · simp only [ite_eq_left hx]; exact differentiableOn_const _
        simp only [ite_eq_right hx]
        by_cases hx' : x ≤ l
        · simp only [ite_eq_left hx']; exact differentiableOn_id.neg.mul_const _
        · simp only [ite_eq_right hx']; exact differentiableOn_const _
      simp_rw [iter_succ, step]
      exact (differentiableOn_const _).sub
        (hz.mul (hhol hs hh (fun w hw => (hr w hw).good n) ih x).neg.cexp)
  obtain ⟨θ⟩ := has_tilt hh C l
  have ht : TendstoUniformlyOn (fun n w => iter h c l w n x)
      (fun w => limitV h c l w x) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε he
    have hlim : Tendsto (fun n : ℕ => ((2+C)/θ.δ * θ.α^n) * θ.w x) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one θ.nn θ.lt).const_mul
        ((2+C)/θ.δ)).mul_const (θ.w x)
    filter_upwards [hlim.eventually (gt_mem_nhds he)] with n hn
    intro w hw
    have htn : Tendsto (fun m => iter h c l w (n+m) x) atTop (𝓝 (limitV h c l w x)) := by
      simp_rw [Nat.add_comm n]
      exact (iter_tendsto hh hc hl (hr w hw) x).comp (tendsto_add_atTop_nat n)
    rw [dist_eq_norm]
    exact (le_of_tendsto (htn.sub_const (iter h c l w n x)).norm
      (Eventually.of_forall fun m => iter_dist hh hc hl θ (hr w hw) n m x)).trans_lt hn
  exact ht.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n => hd n x) hs


lemma limit_envelope (hh : IsCurve h) (hc : Base c) (hl : 0 < l) (C : ℝ) (hC : 1 ≤ C) :
    ∃ v : ℝ → ℝ, Measurable v ∧ Integrable v volume ∧
      ∀ w, Regular h c l C w → ∀ x, ‖limitV h c l w x‖ ≤ v x := by
  let q := fun x => Broad.fitted h c x + complTest c x + (1+C)*segment 0 l x
  obtain ⟨hb,hi,_⟩ := start hh hc
  have hd := hc.toBox.compl
  have hs := segment_box 0 l
  have hn : 0 ≤ 1+C := by linarith
  have hp (x) := mul_nonneg hn (hs.nn x)
  have hq : Box (3+C) q := by
    refine ⟨(hb.meas.add hd.meas).add (measurable_const.mul hs.meas),
      fun x => add_nonneg (add_nonneg (hb.nn _) (hd.nn _)) (hp _),fun x => ?_⟩
    unfold q
    linarith [hb.ub x,hd.ub x,mul_le_of_le_one_right hn (hs.ub x)]
  obtain ⟨v, hv, hj, he⟩ := resolvent hh hq
    ((hi.add hc.int).add ((segment_int 0 l).const_mul _))
  refine ⟨v, hv.meas, hj, fun w hw => ?_⟩
  have h1 (x : ℝ) : ‖1-wire c l w x‖ ≤ q x := by
    by_cases hx : x ∈ Set.Ioc (0:ℝ) l
    · apply (norm_sub_le _ _).trans
      rw [norm_one]
      simp only [q,segment, Set.indicator_of_mem hx,mul_one]
      have hu := wire_bound hc hw.norm hC l x
      rw [ite_eq_left hx.1] at hu
      linarith [hb.nn x,hd.nn x]
    · have hz : wire c l w x = c x := by
        unfold wire; split
        · rfl
        · rename_i h
          exact ite_eq_right fun h' => hx ⟨lt_of_not_ge h,h'⟩
      rw [hz,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hc.ub _))]
      exact (le_add_of_nonneg_left (hb.nn x)).trans (le_add_of_nonneg_right (hp x))
  have h2 (n : ℕ) (x : ℝ) : ‖iter h c l w n x‖ ≤ v x := by
    induction n generalizing x with
    | zero =>
      change ‖(Broad.fitted h c x : ℂ)‖ ≤ _
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb.nn _),he x]
      exact ((le_add_of_nonneg_right (hd.nn x)).trans
        (le_add_of_nonneg_right (hp x))).trans (le_add_of_nonneg_right (future_nn hh hv.nn _))
    | succ n ih =>
      rw [iter_succ]
      exact (step_bound hh (hw.good n) hv ih x).trans
        ((add_le_add_left (h1 x) _).trans_eq (he x).symm)
  exact fun x => le_of_tendsto (iter_tendsto hh hc hl hw x).norm
    (Eventually.of_forall fun n => h2 n x)

def transform (P : Measure Ω) (B : Ω → ℝ → ℝ) (h c : ℝ → ℝ) (l : ℝ) (w : ℂ) : ℂ :=
  ∫ ω, Complex.exp (-(∫ x, (B ω x : ℂ) * limitV h c l w x)) ∂P

lemma transform_analytic [IsProbabilityMeasure P] (hB : IsStationaryBackground P B)
    (hh : IsCurve h) (hc : Base c) (hl : 0 < l)
    (ht : -(1/2 : ℝ) < t) :
    AnalyticAt ℂ (transform P B h c l) (t : ℂ) := by
  obtain ⟨C, S, hs, htS, hr⟩ := regular_near hh hc l ht
  have hg := fun w hw => limit_good hh hc hl (hr w hw)
  obtain ⟨v, hv, hi, hb⟩ := limit_envelope hh hc hl C (hr t htS).one
  have hm (w) (hw : w ∈ S) :
      Measurable (fun ω => ∫ x, (B ω x : ℂ) * limitV h c l w x) :=
    (show Measurable (fun p : Ω × ℝ => (B p.1 p.2 : ℂ) * limitV h c l w p.2)
      from (Complex.measurable_ofReal.comp hB.1).mul
        ((hg w hw).meas.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  suffices hd : DifferentiableOn ℂ (transform P B h c l) S from hd.analyticOnNhd hs _ htS
  unfold transform
  apply hol_integral hs (fun w hw => Complex.continuous_exp.measurable.comp (hm w hw).neg)
    (integrable_const (1 : ℝ))
  filter_upwards [pair_ae hB hv hi] with ω hw
  have hf (w) (hw : w ∈ S) : Measurable (fun x => (B ω x : ℂ) * limitV h c l w x) :=
    (Complex.measurable_ofReal.comp (show Measurable (B ω) from
      hB.1.comp (measurable_const.prodMk measurable_id))).mul (hg w hw).meas
  have h1 (x : ℝ) (w : ℂ) (hw : w ∈ S) :
      ‖(B ω x : ℂ) * limitV h c l w x‖ ≤ B ω x * v x := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hB.2.1 _ _)]
    exact mul_le_mul_of_nonneg_left (hb _ (hr w hw) x) (hB.2.1 _ _)
  constructor
  · intro w hsw
    have hint := hw.mono' (hf w hsw).aestronglyMeasurable (ae_of_all _ fun x => h1 x w hsw)
    rw [Function.comp_apply, Pi.neg_apply, Complex.norm_exp, Real.exp_le_one_iff, Complex.neg_re, neg_nonpos]
    rw [← show Complex.reCLM (∫ x, (B ω x : ℂ) * limitV h c l w x) =
      (∫ x, (B ω x : ℂ) * limitV h c l w x).re from rfl,
      ← Complex.reCLM.integral_comp_comm hint]
    apply integral_nonneg
    intro x
    simpa using mul_nonneg (hB.2.1 ω x) ((hg w hsw).nn x)
  · exact (hol_integral hs hf hw (ae_of_all _ fun x =>
      ⟨h1 x, (limit_hol hh hc hl hs hr x).const_mul _⟩)).neg.cexp

def realV (h c : ℝ → ℝ) (l t x : ℝ) := (limitV h c l t x).re

lemma limit_real (hh : IsCurve h) (hc : Base c) (hl : 0 < l) (ht : -(1/2 : ℝ) < t) :
    limitV h c l t = fun x => (realV h c l t x : ℂ) := by
  obtain ⟨_, _, _, hS, hr⟩ := regular_near hh hc l ht
  funext x
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]
    have ht' := (Complex.continuous_im.tendsto _).comp (iter_tendsto hh hc hl (hr _ hS) x)
    apply tendsto_nhds_unique ht'
    apply tendsto_const_nhds.congr
    intro n
    obtain ⟨f, hf⟩ := iter_real h c l t n
    simp [hf]

lemma real_eq (hh : IsCurve h) (hc : Base c) (hl : 0 < l) (ht : -(1/2 : ℝ) < t) :
    realV h c l t = update h (realWire c l t) (realV h c l t) := by
  obtain ⟨_, _, _, hS, hr⟩ := regular_near hh hc l ht
  have he := limit_eq hh hc hl (hr _ hS)
  rw [limit_real hh hc hl ht] at he
  funext x
  exact Complex.ofReal_injective ((congrFun he x).trans (step_real _ _ _ _ _ _))

lemma transform_real (P : Measure Ω) (B : Ω → ℝ → ℝ) (hh : IsCurve h)
    (hc : Base c) (hl : 0 < l) (ht : -(1/2 : ℝ) < t) :
    transform P B h c l t = Complex.ofReal (∫ ω, weight B (realV h c l t) ω ∂P) := by
  unfold transform
  rw [limit_real hh hc hl ht]
  simp only [transform_real_aux, integral_complex_ofReal]

lemma real_box (hh : IsCurve h) (hc : Base c) (hl : 0 < l) (ht : -(1/2 : ℝ) < t) :
    ∃ K : ℝ, 1 ≤ K ∧ Box K (realV h c l t) := by
  obtain ⟨C, _, _, hS, hr⟩ := regular_near hh hc l ht
  have hg := limit_good hh hc hl (hr _ hS)
  refine ⟨1+C, le_add_of_nonneg_right (zero_le_one.trans (hr _ hS).one),
    Complex.continuous_re.measurable.comp hg.meas, hg.nn, fun x => ?_⟩
  exact (Complex.re_le_norm _).trans (hg.ub x)

lemma solution_int (hh : IsCurve h) (hc : Base c) (hl : 0 < l)
    (ht : -(1/2 : ℝ) < t) : Integrable (realV h c l t) volume := by
  obtain ⟨C, _, _, hS, hr⟩ := regular_near hh hc l ht
  obtain ⟨v,_,hi,hb⟩ := limit_envelope hh hc hl C (hr t hS).one
  obtain ⟨_, _, hv⟩ := real_box hh hc hl ht
  apply hi.mono' hv.meas.aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (hb t (hr t hS) x)

lemma real_test (hc : Base c) (l : ℝ) (ht : -(1/2 : ℝ) < t) (ht0 : t ≤ 0) :
    Box 1 (realWire c l t) := by
  refine ⟨hc.meas.piecewise measurableSet_Iic ((measurable_const.mul hc.meas).piecewise
    measurableSet_Iic hc.meas), fun x => ?_,fun x => ?_⟩
  · unfold realWire
    split_ifs <;> first | exact hc.nn _ | exact mul_nonneg (neg_nonneg.mpr ht0) (hc.nn x)
  · unfold realWire
    split_ifs <;> first | exact hc.ub _ | exact product_le_unit (by linarith) (hc.nn x) (hc.ub x)

lemma unit_box (hh : IsCurve h) (hc : Base c) (hl : 0 < l)
    (ht : -(1/2 : ℝ) < t) (ht0 : t ≤ 0) : Box 1 (realV h c l t) := by
  obtain ⟨_,_,hv⟩ := real_box hh hc hl ht
  refine ⟨hv.meas,hv.nn,fun x => ?_⟩
  rw [congrFun (real_eq hh hc hl ht) x, update]
  exact sub_le_self _ (mul_nonneg ((real_test hc l ht ht0).nn x) (Real.exp_pos _).le)

lemma equality [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g) (hlaw : SameTiming P B h P' B' g)
    (hc : Base c) (hl : 0 < l) (ht : -(1/2 : ℝ) < t) :
    laplace P B (realV h c l t) = laplace P' B' (realV g c l t) := by
  unfold laplace
  apply Complex.ofReal_injective
  rw [← transform_real P B hh hc hl ht, ← transform_real P' B' hg hc hl ht]
  refine continue_real (fun s hs => transform_analytic hB hh hc hl hs)
    (fun s hs => transform_analytic hB' hg hc hl hs) ?_ ht
  intro s hs hs0
  rw [transform_real P B hh hc hl hs, transform_real P' B' hg hc hl hs]
  exact congrArg Complex.ofReal (hlaw.extend hB hB' hh hg (real_test hc l hs hs0)
    (unit_box hh hc hl hs hs0) (solution_int hh hc hl hs) (real_eq hh hc hl hs)
    (unit_box hg hc hl hs hs0) (solution_int hg hc hl hs) (real_eq hg hc hl hs))

end Inside

namespace Broad
open PastMap

def biased (P : Measure Ω) (B : Ω → ℝ → ℝ) (u : ℝ → ℝ) (Y : Ω → ℝ) :=
  (∫ ω, weight B u ω * Y ω ∂P) / laplace P B u

def ratio (P : Measure Ω) (B : Ω → ℝ → ℝ) (u f : ℝ → ℝ) :=
  laplace P B (fun x => u x+f x) / laplace P B u

variable [IsProbabilityMeasure P] {u f : ℝ → ℝ}

lemma weight_int (hB : IsStationaryBackground P B) (hu : Source u) :
    Integrable (weight B u) P :=
  exp_int (pair_meas hB hu.meas) (hu.pair_nn hB)

lemma laplace_pos (hB : IsStationaryBackground P B) (hu : Source u) :
    0 < laplace P B u := by
  have hp (ω) : 0 < weight B u ω := Real.exp_pos _
  apply (integral_pos_iff_support_of_nonneg (fun ω => (hp ω).le) (weight_int hB hu)).mpr
  rw [show Function.support (weight B u) = Set.univ from
    Set.eq_univ_of_forall (fun ω => (hp ω).ne'), measure_univ]
  exact zero_lt_one

lemma ratio_eq (hB : IsStationaryBackground P B) (hu : Source u) (hf : Source f) :
    ratio P B u f = biased P B u (weight B f) := by
  unfold ratio biased laplace
  congr 1
  apply integral_congr_ae
  filter_upwards [hu.pair_add hB hf] with ω hw
  change Real.exp (-pairing B (fun x => u x+f x) ω) = _
  rw [hw, neg_add,Real.exp_add]
  rfl

omit [IsProbabilityMeasure P] in
lemma bias_int (hB : IsStationaryBackground P B) (hu : Source u)
    {Y : Ω → ℝ} (hi : Integrable Y P) :
    Integrable (fun ω => weight B u ω * Y ω) P :=
  hi.bdd_mul (weight_meas hB hu.meas).aestronglyMeasurable
    (ae_of_all _ (weight_bound hB hu.nn))

lemma bias_mono (hB : IsStationaryBackground P B) (hu : Source u)
    {Y Z : Ω → ℝ} (hi : Integrable Y P) (hj : Integrable Z P) (he : Y ≤ᵐ[P] Z) :
    biased P B u Y ≤ biased P B u Z := by
  apply div_le_div_of_nonneg_right _ (laplace_pos hB hu).le
  apply integral_mono_ae (bias_int hB hu hi) (bias_int hB hu hj)
  exact he.mono fun _ h => mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

lemma bias_scale (P : Measure Ω) (B : Ω → ℝ → ℝ) (u : ℝ → ℝ) (c : ℝ) (Y : Ω → ℝ) :
    biased P B u (fun ω => c * Y ω) = c * biased P B u Y := by
  unfold biased
  simp_rw [mul_left_comm (weight B u _) c, integral_const_mul,mul_div_assoc]

lemma bias_drop (hB : IsStationaryBackground P B) (hu : Source u) :
    biased P B u (pairing B u) ≤ ∫ ω, pairing B u ω ∂P := by
  let m := ∫ ω, pairing B u ω ∂P
  have hi := hu.weighted hB
  let c := Real.exp (-m)
  have hj := weight_int hB hu
  have hl (ω) : weight B u ω * pairing B u ω ≤
      weight B u ω * m + c*pairing B u ω - c*m := by
    change Real.exp (-pairing B u ω) * pairing B u ω ≤ Real.exp (-pairing B u ω) * m +
      c*pairing B u ω - c*m
    rcases le_total (pairing B u ω) m with h|h
    · have h1 : c ≤ Real.exp (-pairing B u ω) := Real.exp_le_exp.mpr (neg_le_neg h)
      linarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h)]
    · have h1 : Real.exp (-pairing B u ω) ≤ c := Real.exp_le_exp.mpr (neg_le_neg h)
      linarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h)]
  have h1 := integral_mono (bias_int hB hu hi)
    (((hj.mul_const m).add (hi.const_mul c)).sub (integrable_const (c*m))) hl
  rw [integral_sub' ((hj.mul_const m).add (hi.const_mul c)) (integrable_const (c*m)),
    integral_add' (hj.mul_const m) (hi.const_mul c),integral_mul_const, integral_const_mul,
    integral_const,probReal_univ,one_smul] at h1
  apply (div_le_iff₀ (laplace_pos hB hu)).mpr
  unfold laplace
  unfold m at *
  linarith

lemma Tilt.src (ht : Tilt h z u) : Source u := ⟨ht.box.meas,ht.box.nn,ht.int⟩

lemma stage_mean (hB : IsStationaryBackground P B) (D : ℝ) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f z h : ℝ → ℝ} {A δ L ε : ℝ}, Stage h f z A δ L D ε →
      biased P B (fitted h z) (pairing B f) ≤ C * L := by
  obtain ⟨β,hp,hm⟩ := mean_pair hB
  have hd := zero_lt_one.trans_le hD
  refine ⟨8*β*D*Real.exp 1,by positivity,?_⟩
  intro f z k A δ L ε st
  let v := fitted k z
  have hv := st.fit.src
  have hf : Source f := Source.bound st.wide.box st.wide.int
  have hle : f ≤ fun x => 2*v x := fun x => by
    have : f x/2 ≤ v x := st.below x
    linarith
  have hj := hv.scale (show (0:ℝ) ≤ 2 by norm_num)
  have h1 := bias_mono hB hv (hf.weighted hB) (hj.weighted hB)
    (pair_mono_ae hB hf.meas hf.int hj.meas hj.int hle)
  have he : pairing B (fun x => 2*v x) = fun ω => 2*pairing B v ω := by
    ext ω
    unfold pairing
    simp_rw [mul_left_comm (B ω _) (2:ℝ),integral_const_mul]
  rw [he,bias_scale] at h1
  apply h1.trans
  have h2 := bias_drop hB hv
  rw [hm _ hv.meas hv.int] at h2
  have h3 := integral_mono hv.int (hf.int.const_mul (2*D)) st.above
  rw [integral_const_mul] at h3
  have h4 := h3.trans (mul_le_mul_of_nonneg_left st.wide.mass (by positivity))
  unfold v at *
  linarith [mul_le_mul_of_nonneg_left h4 hp.le]

end Broad

namespace Broad
open PastMap

def slide (f : ℝ → ℝ) (t x : ℝ) := f (x-t)

lemma slide_source {f : ℝ → ℝ} (hf : Source f) (t : ℝ) : Source (slide f t) :=
  ⟨hf.meas.comp (measurable_id.sub measurable_const), fun _ => hf.nn _,
    by unfold slide; simp only [sub_eq_add_neg]; exact hf.int.comp_add_right (-t)⟩

variable [IsProbabilityMeasure P] {u f : ℝ → ℝ}

lemma ratio_shift (hB : IsStationaryBackground P B) (hu : Source u)
    (hf : Source f) (t : ℝ) :
    ratio P B u (slide f t) = ratio P B (slide u (-t)) f := by
  have h1 := hB.laplace_shift (hu.add (slide_source hf t)) (-t)
  have h2 := hB.laplace_shift hu (-t)
  simp only [slide,sub_neg_eq_add,add_sub_cancel_right] at h1 h2
  unfold ratio slide
  simp only [sub_neg_eq_add]
  rw [h1,h2]

lemma persist_ratio (hB : IsStationaryBackground P B) (hp : Persistent P B)
    {c : ℝ} (hc : 0 < c) :
    ∃ D q : ℝ, 0 < D ∧ q < 1 ∧ ∀ u : ℝ → ℝ, Source u → (∀ x, u x < 1) →
      ∀ t, ratio P B u (slide (fun x => c*segment 0 D x) t) ≤ q := by
  obtain ⟨D,b,d,hD,hb,hd,hp⟩ := hp
  let a := 1-Real.exp (-(c*b))
  have ha : 0 < a := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hc hb)))
  let f := fun x => c*segment 0 D x
  have hf : Source f := (Source.seg 0 D).scale hc.le
  refine ⟨D,1-a*d,hD,sub_lt_self _ (mul_pos ha hd),fun u hu hv t => ?_⟩
  rw [ratio_shift hB hu hf t]
  let w := slide u (-t)
  have hw := slide_source hu (-t)
  have h1 := hp w hw.meas hw.int (fun x => ⟨hw.nn _,hv _⟩)
  let S := {ω | b ≤ intervalMass B 0 D ω}
  have hm : MeasurableSet S := measurableSet_le measurable_const (mass_meas hB 0 D)
  have hj := weight_int hB hw
  have h2 (ω) : weight B w ω * weight B f ω ≤
      weight B w ω - a * S.indicator (weight B w) ω := by
    have h3 : 0 ≤ weight B w ω := (Real.exp_pos _).le
    by_cases hx : ω ∈ S
    · rw [Set.indicator_of_mem hx]
      have he : pairing B f ω = c*intervalMass B 0 D ω := by
        rw [← pairing_segment]
        unfold f pairing
        simp_rw [mul_left_comm (B ω _) c, integral_const_mul]
      have h4 : weight B f ω ≤ Real.exp (-(c*b)) := by
        change Real.exp (-pairing B f ω) ≤ _
        rw [he]
        exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hx hc.le))
      unfold a
      linarith [mul_le_mul_of_nonneg_left h4 h3]
    · rw [Set.indicator_of_notMem hx,mul_zero,sub_zero]
      exact mul_le_of_le_one_right h3
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf.pair_nn hB _)))
  have h3 := integral_mono (bias_int hB hw (weight_int hB hf))
    (hj.sub ((hj.indicator hm).const_mul a)) h2
  rw [integral_sub' hj ((hj.indicator hm).const_mul a),integral_const_mul] at h3
  rw [ratio_eq hB hw hf]
  apply (div_le_iff₀ (laplace_pos hB hw)).mpr
  unfold laplace
  change d * _ ≤ ∫ ω, S.indicator (weight B w) ω ∂P at h1
  linarith [mul_le_mul_of_nonneg_left h1 ha.le]

end Broad

namespace Broad
open PastMap

variable {K t l : ℝ} {f z u v w : ℝ → ℝ}

lemma Box_slide (hf : Box K f) (t : ℝ) : Box K (slide f t) :=
  ⟨hf.meas.comp (measurable_id.sub measurable_const),fun _ => hf.nn _,fun _ => hf.ub _⟩

lemma slide_future (h f : ℝ → ℝ) (t x : ℝ) :
    future h (slide f t) x = future h f (x-t) := by
  unfold future slide
  simp_rw [show ∀ r : ℝ, x+r-t = x-t+r by intro r; ring]

def patch (z f : ℝ → ℝ) (t l x : ℝ) :=
  if x ∈ Set.Ioc t (t+l) then -f (x-t) else z x

structure Extended (h w v : ℝ → ℝ) : Prop extends Source v where
  box : ∃ K, 1 ≤ K ∧ Box K v
  eqn : v = update h w v

lemma window_timing [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g) (hlaw : SameTiming P B h P' B' g)
    (hz : Valid z) (hf : Box K f) (hk : 0 < K) (hl : 0 < l) (t : ℝ) :
    ∃ v w, Extended h (patch z f t l) v ∧ Extended g (patch z f t l) w ∧
      laplace P B v = laplace P' B' w := by
  let I := Set.Ioc (0:ℝ) l
  let c := I.piecewise (fun x => f x / K) (fun x => z (t+x))
  have hbox : Box 1 c := by
    refine ⟨(hf.meas.div_const _).piecewise measurableSet_Ioc
      (hz.box.meas.comp (measurable_const.add measurable_id)),fun x => ?_,fun x => ?_⟩
    · by_cases hx : x ∈ I
      · simpa [c,hx] using div_nonneg (hf.nn x) hk.le
      · simpa [c,hx] using hz.box.nn (t+x)
    · by_cases hx : x ∈ I
      · simpa [c,hx] using (div_le_one hk).mpr (hf.ub x)
      · simpa [c,hx] using hz.box.ub (t+x)
  have hc : Inside.Base c := by
    refine ⟨hbox, ((hz.int.comp_add_left t).add (segment_int 0 l)).mono_nonneg
      hbox.compl.meas.aestronglyMeasurable (ae_of_all _ hbox.compl.nn) (ae_of_all _ fun x => ?_)⟩
    by_cases hx : x ∈ I
    · have h1 : segment 0 l x = 1 := Set.indicator_of_mem hx _
      simp only [Pi.add_apply,h1]
      exact (hbox.compl.ub x).trans (le_add_of_nonneg_left (hz.box.compl.nn _))
    · simpa [complTest,c,hx] using (segment_box 0 l).nn x
  have ht : -(1/2:ℝ) < K := by linarith
  let V := fun k => Inside.realV k c l K
  have extd {k} (hk' : IsCurve k) : Extended k (Inside.realWire c l K) (V k) := by
    obtain ⟨M,hM,h⟩ := Inside.real_box hk' hc hl ht
    exact ⟨Source.bound h (Inside.solution_int hk' hc hl ht),⟨M,hM,h⟩,Inside.real_eq hk' hc hl ht⟩
  have eq : patch z f t l = slide (Inside.realWire c l K) t := by
    ext x
    have h1 : x-t ∈ I ↔ x ∈ Set.Ioc t (t+l) := by
      simp only [I,Set.mem_Ioc]
      constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
    rw [patch,slide,Inside.realWire]
    by_cases hx : x ∈ Set.Ioc t (t+l)
    · have hy := h1.mpr hx
      rw [ite_eq_left hx,ite_eq_right hy.1.not_ge,ite_eq_left hy.2,
        show c (x-t) = f (x-t)/K from Set.piecewise_eq_of_mem _ _ _ hy,
        neg_mul,mul_div_cancel₀ _ hk.ne']
    · have hy := mt h1.mp hx
      have he : c (x-t) = z x := by simp [c,hy]
      rw [ite_eq_right hx,he]
      split
      · rfl
      · rename_i h2
        exact (ite_eq_right (show ¬ x-t ≤ l from fun h => hy ⟨lt_of_not_ge h2,h⟩)).symm
  have extd' {k} (hk' : IsCurve k) : Extended k (patch z f t l) (slide (V k) t) := by
    have H := extd hk'
    obtain ⟨M,hM,h⟩ := H.box
    refine ⟨slide_source H.toSource t,⟨M,hM,Box_slide h t⟩,?_⟩
    ext x
    rw [eq,update,slide_future]
    exact congrFun H.eqn (x-t)
  refine ⟨_,_,extd' hh,extd' hg,?_⟩
  exact (hB.laplace_shift (extd hh).toSource t).trans
    ((Inside.equality hB hB' hh hg hlaw hc hl ht).trans
      (hB'.laplace_shift (extd hg).toSource t).symm)

lemma Tilt.smaller (hu : Tilt h z u) (hv : Extended h w v) (hle : w ≤ z) : u ≤ v := by
  obtain ⟨M,hM,hb⟩ := hv.box
  have hc : Box M u := ⟨hu.box.meas,hu.box.nn,fun x => (hu.box.ub x).trans hM⟩
  have hd (n : ℕ) : ∀ x, u x ≤ v x + area h ^ n := by
    induction n with
    | zero => intro x; rw [pow_zero]; linarith [hu.box.ub x,hb.nn x]
    | succ n ih =>
      intro x
      rw [pow_succ']
      have h1 : update h z v x ≤ v x := by
        rw [congrFun hv.eqn x]
        exact sub_le_sub_left (mul_le_mul_of_nonneg_right (hle x) (Real.exp_pos _).le) _
      rw [congrFun hu.eqn x]
      exact (update_le hu.curve hu.valid.box hc hb (pow_nonneg hu.curve.area_nn n) ih x).trans
        (add_le_add_left h1 _)
  intro x
  have ht := (tendsto_const_nhds (x := v x)).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one hu.curve.area_nn hu.curve.subcrit)
  simpa using ge_of_tendsto' ht (fun n => hd n x)

def changeAt (u v : ℝ → ℝ) (x : ℝ) := v x - u x

structure Change (h u f d : ℝ → ℝ) (t l : ℝ) : Prop extends Source d where
  box : ∃ K, Box K d
  after : ∀ x, t+l < x → d x = 0
  before : ∀ x, x ≤ t → d x ≤ (1-u x)*future h d x
  inside : ∀ x ∈ Set.Ioc t (t+l), d x =
    1-u x + f (x-t)*Real.exp (-future h u x)*Real.exp (-future h d x)

lemma Tilt.delta (hu : Tilt h z u) (hv : Extended h (patch z f t l) v)
    (hf : ∀ x, 0 ≤ f x) : Change h u f (changeAt u v) t l := by
  have hle : patch z f t l ≤ z := by
    intro x; unfold patch
    split; exact (neg_nonpos.mpr (hf _)).trans (hu.valid.box.nn _); exact le_rfl
  obtain ⟨M,hM,hb⟩ := hv.box
  let d := changeAt u v
  have hd : Box M d :=
    ⟨hv.meas.sub hu.box.meas,fun x => sub_nonneg.mpr (hu.smaller hv hle x),
      fun x => (sub_le_self _ (hu.box.nn x)).trans (hb.ub x)⟩
  have he (x) : future h v x = future h u x + future h d x := by
    have h1 := future_sub hu.curve hb hu.box x
    change future h d x = _ at h1
    linarith
  have hx (x) (hoff : x ∉ Set.Ioc t (t+l)) : d x ≤ (1-u x)*future h d x := by
    have h1 := congrFun hv.eqn x
    rw [update,patch,ite_eq_right hoff,he,neg_add,Real.exp_add] at h1
    have h2 := congrFun hu.eqn x
    rw [update] at h2
    have h3 := mul_le_mul_of_nonneg_left (PastMap.loss_upper (future h d x))
      (sub_nonneg.mpr (hu.box.ub x))
    unfold PastMap.loss at h3
    change v x-u x ≤ (1-u x)*future h d x
    linarith [congrArg (fun y => y*Real.exp (-future h d x)) h2]
  refine ⟨Source.bound hd (hv.int.sub hu.int),⟨M,hd⟩,?_,
    fun x h => hx x (fun h1 => h.not_gt h1.1),?_⟩
  · have hh := hu.curve
    have hr (n : ℕ) : ∀ x, t+l < x → d x ≤ area h ^ n := by
      induction n with
      | zero =>
        intro x hx0
        have h1 := congrFun hv.eqn x
        rw [update,patch,ite_eq_right (show x ∉ Set.Ioc t (t+l) from fun h' => hx0.not_ge h'.2)] at h1
        rw [pow_zero]
        unfold d changeAt
        linarith [hu.box.nn x,mul_nonneg (hu.valid.box.nn x) (Real.exp_pos (-future h v x)).le]
      | succ n ih =>
        intro x h1
        apply (hx x (fun h' => h1.not_ge h'.2)).trans
        apply (mul_le_of_le_one_left (future_nn hh hd.nn _) (sub_le_self _ (hu.box.nn x))).trans
        rw [pow_succ',area,← integral_mul_const]
        exact setIntegral_mono_on (future_int hh hd x) (hh.int.restrict.mul_const _)
          measurableSet_Ioi fun r hr => mul_le_mul_of_nonneg_left
            (ih _ (h1.trans (lt_add_of_pos_right _ hr))) (hh.nn r)
    intro x h1
    exact le_antisymm (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one
      hh.area_nn hh.subcrit) (fun n => hr n x h1)) (hd.nn x)
  · intro x h1
    rw [changeAt,congrFun hv.eqn x,update,patch,ite_eq_left h1,he,neg_add,Real.exp_add]
    ring

end Broad

namespace Broad
variable [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {K l : ℝ} {f z u v : ℝ → ℝ}

lemma changed_ratio (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (hlaw : SameTiming P B h P' B' g)
    (hu : Tilt h z u) (hv : Tilt g z v)
    (hf : Box K f) (hk : 0 < K) (hl : 0 < l) (t : ℝ) :
    ∃ a b, Change h u f a t l ∧ Change g v f b t l ∧
      ratio P B u a = ratio P' B' v b := by
  obtain ⟨a,b,ha,hb,he⟩ := window_timing hB hB' hu.curve hv.curve hlaw hu.valid hf hk hl t
  refine ⟨_,_,hu.delta ha hf.nn,hv.delta hb hf.nn,?_⟩
  have he' : laplace P B u = laplace P' B' v := hlaw.extend hB hB' hu.curve hv.curve
    hu.valid.box hu.box hu.int hu.eqn hv.box hv.int hv.eqn
  simp only [ratio,changeAt,add_sub_cancel,he,he']

end Broad

namespace Broad
open PastMap
variable {p q w f : ℝ → ℝ} {M K C : ℝ}

def factor (h : ℝ → ℝ) := Real.exp (-area h)

lemma factor_pos (h : ℝ → ℝ) : 0 < factor h := Real.exp_pos _
lemma factor_le (hh : IsCurve h) : factor h ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh.area_nn)

def action (h f p : ℝ → ℝ) (x : ℝ) := f x*Real.exp (-(factor h * future h p x))

structure Probe (h f w : ℝ → ℝ) : Prop extends Source w where
  le : w ≤ f
  eqn : w = action h f w

def diff (p q : ℝ → ℝ) (x : ℝ) := |p x - q x|

lemma source_diff (hp : Source p) (hq : Source q) : Source (diff p q) :=
  ⟨(hp.meas.sub hq.meas).abs,fun _ => abs_nonneg _,(hp.int.sub hq.int).abs⟩

lemma future_lip (hh : IsCurve h) (hM : ∀ r, h r ≤ M)
    (hp : Box K p) (hq : Box C q) (hi : Integrable p volume) (hj : Integrable q volume)
    (x : ℝ) : |future h p x - future h q x| ≤ M * ∫ y, diff p q y := by
  have hd := source_diff (Source.bound hp hi) (Source.bound hq hj)
  have hb : Box (K+C) (diff p q) := by
    refine ⟨hd.meas,hd.nn,fun y => ?_⟩
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (hp.nn _),abs_of_nonneg (hq.nn _)]
    exact add_le_add (hp.ub _) (hq.ub _)
  apply le_trans _ (pulse_integral_bounds hh hb hd.int (x := x) (L := 0)
    (fun _ _ => ⟨hh.nn _,hM _⟩)).2
  unfold future
  rw [← integral_sub (future_int hh hp _) (future_int hh hq _),← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (future_int hh hb x)
  refine ae_of_all _ fun r => ?_
  rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hh.nn _)]
  exact le_rfl

lemma action_range (hh : IsCurve h) (hf : Box K f) (hp : Box K p) :
    Box K (action h f p) ∧ action h f p ≤ f := by
  have hle (x) : action h f p x ≤ f x :=
    mul_le_of_le_one_right (hf.nn _) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (factor_pos h).le (future_nn hh hp.nn x))))
  exact ⟨⟨hf.meas.mul (measurable_const.mul (future_meas hh hp.meas)).neg.exp,
    fun _ => mul_nonneg (hf.nn _) (Real.exp_pos _).le,fun x => (hle x).trans (hf.ub _)⟩,hle⟩

lemma action_lip (hh : IsCurve h) (hM : ∀ r, h r ≤ M) (hf : Box K f)
    (hp : Box K p) (hq : Box K q) (hi : Integrable p volume) (hj : Integrable q volume)
    (x : ℝ) :
    |action h f p x - action h f q x| ≤ f x*(M*∫ y, diff p q y) := by
  unfold action
  rw [← mul_sub,abs_mul,abs_of_nonneg (hf.nn _)]
  apply mul_le_mul_of_nonneg_left _ (hf.nn _)
  apply (exp_dist (mul_nonneg (factor_pos h).le (future_nn hh hp.nn _))
    (mul_nonneg (factor_pos h).le (future_nn hh hq.nn _))).trans
  rw [← mul_sub,abs_mul,abs_of_pos (factor_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (factor_le hh)).trans
    (future_lip hh hM hp hq hi hj x)

lemma probe_exists (hh : IsCurve h) (hM : ∀ r, h r ≤ M) (hf : Box K f)
    (hi : Integrable f volume) (hsmall : M*(∫ x, f x) < 1) : ∃ w, Probe h f w := by
  let a := fun n : ℕ => (action h f)^[n] f
  have eq (n : ℕ) : a (n+1) = action h f (a n) := Function.iterate_succ_apply' _ _ _
  have ha (n) : Box K (a n) ∧ a n ≤ f := by
    induction n with
    | zero => exact ⟨hf,le_rfl⟩
    | succ n ih => rw [eq]; exact action_range hh hf ih.1
  have hj (n) := hi.mono_nonneg (ha n).1.meas.aestronglyMeasurable
    (ae_of_all _ (ha n).1.nn) (ae_of_all _ (ha n).2)
  let R := M*(∫ x, f x)
  have hm : 0 ≤ M := (hh.nn _).trans (hM 0)
  have hr : 0 ≤ R := mul_nonneg hm (integral_nonneg hf.nn)
  have hb (n m : ℕ) (x : ℝ) : |a (n+m) x-a n x| ≤ f x*R^n := by
    induction n generalizing x with
    | zero =>
      rw [pow_zero,mul_one,zero_add,abs_le]
      constructor <;> linarith [(ha m).1.nn x,(ha 0).1.nn x,(ha m).2 x,(ha 0).2 x]
    | succ n ih =>
      rw [Nat.succ_add,eq (n+m)]
      have h1 := action_lip hh hM hf (ha (n+m)).1 (ha n).1 (hj _) (hj _) x
      rw [← eq n] at h1
      apply h1.trans
      apply mul_le_mul_of_nonneg_left _ (hf.nn _)
      have h2 := integral_mono ((hj (n+m)).sub (hj n)).abs (hi.mul_const (R^n)) ih
      rw [integral_mul_const] at h2
      exact (mul_le_mul_of_nonneg_left h2 hm).trans_eq (by rw [pow_succ',← mul_assoc])
  have hl (x : ℝ) : ∃ y, Tendsto (fun n => a n x) atTop (𝓝 y) := by
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff']
    intro ε he
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hsmall).const_mul (f x)
    rw [mul_zero] at ht
    obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds he)).exists
    refine ⟨n,fun j hj => ?_⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Real.dist_eq]
    exact (hb n m x).trans_lt hn
  choose w hw using hl
  have hw' : Box K w :=
    ⟨measurable_of_tendsto_metrizable (fun n => (ha n).1.meas) (tendsto_pi_nhds.mpr hw),
      fun x => ge_of_tendsto' (hw x) (fun n => (ha n).1.nn x),
      fun x => le_of_tendsto' (hw x) (fun n => (ha n).1.ub x)⟩
  have hle : w ≤ f := fun x => le_of_tendsto' (hw x) (fun n => (ha n).2 x)
  refine ⟨w,Source.bound hw' (hi.mono_nonneg hw'.meas.aestronglyMeasurable
    (ae_of_all _ hw'.nn) (ae_of_all _ hle)),hle,?_⟩
  ext x
  apply tendsto_nhds_unique ((hw x).comp (tendsto_add_atTop_nat 1))
  exact (((future_lim hh (fun n => (ha n).1) hw x).const_mul (factor h)).neg.rexp.const_mul
    (f x)).congr fun n => (congrFun (eq n) x).symm

end Broad

namespace Broad
open PastMap
variable {t l K M A δ L D ε : ℝ} {f z w χ a : ℝ → ℝ}

structure Window (f : ℝ → ℝ) (K l : ℝ) : Prop where
  box : Box K f
  bound : 0 < K
  len : 0 < l
  off : ∀ x, x ∉ Set.Ioc 0 l → f x = 0

lemma Window.int (hf : Window f K l) : Integrable f volume :=
  (box_supported hf.box hf.len (s := 0) (by simpa using hf.off)).1

lemma Window.src (hf : Window f K l) : Source f := Source.bound hf.box hf.int

lemma Window.on_shift (hf : Window f K l) (t x : ℝ) (hx : x ∉ Set.Ioc t (t+l)) :
    slide f t x = 0 := by
  apply hf.off
  rintro ⟨h1,h2⟩
  exact hx ⟨by linarith,by linarith⟩

lemma Probe.window (hw : Probe h f w) (hf : Window f K l) : Window w K l := by
  refine ⟨⟨hw.meas,hw.nn,fun x => (hw.le x).trans (hf.box.ub x)⟩,hf.bound,hf.len,fun x hx => ?_⟩
  exact le_antisymm ((hw.le x).trans_eq (hf.off x hx)) (hw.nn _)

def predicted (h w : ℝ → ℝ) (t x : ℝ) := factor h * slide w t x

lemma predict_future (h w : ℝ → ℝ) (t x : ℝ) :
    future h (predicted h w t) x = factor h * future h w (x-t) := by
  rw [← slide_future]
  unfold predicted future
  simp_rw [mul_left_comm (h _) (factor h),integral_const_mul]

lemma Probe.predict (hw : Probe h f w) (hh : IsCurve h) (hf : Window f K l) (t : ℝ) :
    Box K (predicted h w t) ∧ Source (predicted h w t) := by
  have hs := (slide_source hw.toSource t).scale (factor_pos h).le
  exact ⟨⟨hs.meas,hs.nn,fun x => (mul_le_of_le_one_left (hw.nn _) (factor_le hh)).trans
    ((hw.window hf).box.ub _)⟩,hs⟩

lemma slide_total (f : ℝ → ℝ) (t : ℝ) : (∫ x, slide f t x) = ∫ x, f x := by
  simp [slide,sub_eq_add_neg,integral_add_right_eq_self f]

def allowance (l K M : ℝ) := 2+K*(3+M*(4*l+6*K*l))

lemma inner_approx (st : Stage h χ z A δ L D ε)
    (hf : Window f K l) (hw : Probe h f w)
    (hM : ∀ r, h r ≤ M) (hsmall : M*(∫ x, f x) ≤ 1/2)
    (hc : Change h (fitted h z) f a t l)
    (ht : |t| ≤ L/2) (hl : l ≤ L/4) (x : ℝ) (hx : x ∈ Set.Ioc t (t+l)) :
    |a x - predicted h w t x| ≤ allowance l K M*ε := by
  let I := Set.Ioc t (t+l)
  let b := I.indicator a
  have hh := st.wide.curve
  have hp := st.wide.active
  have hk := hf.bound
  have hm := (hh.nn 0).trans (hM _)
  obtain ⟨J,hJ⟩ := hc.box
  have hJ' := (hc.nn 0).trans (hJ.ub 0)
  have hb : Box J b := by
    refine ⟨hc.meas.indicator measurableSet_Ioc,Set.indicator_nonneg (fun y _ => hc.nn y),?_⟩
    intro y
    by_cases hy : y ∈ I
    · simpa only [b,Set.indicator_of_mem hy] using hJ.ub y
    · simpa [b,hy] using hJ'
  have hi : Integrable b volume := hc.int.indicator measurableSet_Ioc
  obtain ⟨h1,h2⟩ := hw.predict hh hf t
  let R := ∫ y, diff b (predicted h w t) y
  have hR : 0 ≤ R := integral_nonneg fun _ => abs_nonneg _
  have h3 (y) (hy : y ∈ I) :
      |a y - predicted h w t y| ≤ 2*ε + f (y-t)*(3*ε+M*R) := by
    have hy' : |y| ≤ 3*L/4 := by
      obtain ⟨h4,h5⟩ := hy
      rw [abs_le]; constructor <;> linarith [abs_le.mp ht]
    have h4 : |Real.exp (-future h (fitted h z) y) - factor h| ≤ 3*ε :=
      (exp_dist (future_nn hh st.fit.box.nn _) hh.area_nn).trans (st.flat y hy')
    have h5 : future h a y = future h b y := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      have h6 := hy.1.trans (lt_add_of_pos_right y hr)
      by_cases h7 : y+r ≤ t+l
      · have h8 : y+r ∈ I := ⟨h6,h7⟩
        simp [b,h8]
      · simp [b,I,h7,hc.after _ (lt_of_not_ge h7)]
    have h6 : |Real.exp (-future h a y) - Real.exp (-future h (predicted h w t) y)| ≤ M*R := by
      rw [h5]
      exact (exp_dist (future_nn hh hb.nn _) (future_nn hh h1.nn _)).trans
        (future_lip hh hM hb h1 hi h2.int y)
    have h7 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (future_nn hh hc.nn y))
    have h8 : |Real.exp (-future h (fitted h z) y)*Real.exp (-future h a y) -
        factor h * Real.exp (-future h (predicted h w t) y)| ≤ 3*ε+M*R := by
      rw [show ∀ x y z w : ℝ, x*y-z*w = (x-z)*y+z*(y-w) by intros;ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_pos (Real.exp_pos _),abs_mul,abs_of_pos (factor_pos h)]
      exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) h7).trans h4)
        ((mul_le_of_le_one_left (abs_nonneg _) (factor_le hh)).trans h6)
    have h9 : predicted h w t y = f (y-t)*(factor h*Real.exp (-future h (predicted h w t) y)) := by
      rw [predict_future,predicted,slide,congrFun hw.eqn (y-t),action]
      ring
    rw [hc.inside _ hy,h9,add_sub_assoc,mul_assoc,← mul_sub]
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (sub_nonneg.mpr (st.fit.box.ub y)),abs_mul,abs_of_nonneg (hf.box.nn _)]
    exact add_le_add (st.core _ (by linarith [st.wide.len]))
      (mul_le_mul_of_nonneg_left h8 (hf.box.nn _))
  have h4 : R ≤ 2*ε*l+(∫ y, f y)*(3*ε+M*R) := by
    have hj := (segment_int t (t+l)).const_mul (2*ε)
    have hq := (slide_source hf.src t).int.mul_const (3*ε+M*R)
    have hd := source_diff (Source.bound hb hi) h2
    apply (integral_mono hd.int (hj.add hq) _).trans_eq
    · rw [integral_add' hj hq,integral_const_mul,integral_mul_const,slide_total]
      simp [segment,integral_indicator measurableSet_Ioc,Real.volume_real_Ioc,max_eq_left hf.len.le]
    · intro y
      by_cases hy : y ∈ I
      · change |b y - predicted h w t y| ≤ 2*ε*segment t (t+l) y+f (y-t)*(3*ε+M*R)
        rw [show b y = a y from Set.indicator_of_mem hy _,
          show segment t (t+l) y = 1 from Set.indicator_of_mem hy _,mul_one]
        exact h3 y hy
      · have h5 := (hw.window hf).on_shift t y hy
        simp only [Pi.add_apply,diff,b,Set.indicator_of_notMem hy,predicted,h5,
          segment,hf.on_shift t y hy]
        simp [show y ∉ Set.Ioc t (t+l) from hy]
  have h5 := (box_supported hf.box hf.len (s := 0) (by simpa using hf.off)).2
  have h6 : R ≤ (4*l+6*K*l)*ε := by
    linarith [mul_le_mul_of_nonneg_right hsmall hR,mul_le_mul_of_nonneg_right h5 hp.le]
  apply (h3 x hx).trans
  unfold allowance
  have h7 := mul_le_mul_of_nonneg_left h6 hm
  linarith [mul_le_mul_of_nonneg_left h7 hk.le, mul_le_mul_of_nonneg_right
    (hf.box.ub (x-t)) (show 0 ≤ 3*ε+M*R by positivity)]

end Broad

namespace Broad
open PastMap
variable {u v f a z χ : ℝ → ℝ} {t l K A δ L D ε : ℝ}

def echoSource (h u : ℝ → ℝ) (l t x : ℝ) :=
  (1-u x)*future h (segment t (t+l)) x

structure Echo (h u : ℝ → ℝ) (l : ℝ) (E : ℝ → ℝ → ℝ) : Prop where
  meas : Measurable (Function.uncurry E)
  box : ∀ t, Box (1/(1-area h)) (E t)
  int : ∀ t, Integrable (E t) volume
  eqn : ∀ t x, E t x = echoSource h u l t x + future h (E t) x

lemma param_future (hh : IsCurve h) {b : ℝ → ℝ → ℝ} (hb : Measurable (Function.uncurry b)) :
    Measurable (fun p : ℝ × ℝ => future h (b p.1) p.2) :=
  (show Measurable (fun q : (ℝ × ℝ) × ℝ => h q.2 * b q.1.1 (q.1.2+q.2)) from
    (hh.1.comp measurable_snd).mul
      (hb.comp (measurable_fst.fst.prodMk (measurable_fst.snd.add measurable_snd)))
    ).stronglyMeasurable.integral_prod_right'.measurable

lemma param_seg (l : ℝ) : Measurable (fun p : ℝ × ℝ => segment p.1 (p.1+l) p.2) := by
  have he : (fun p : ℝ × ℝ => segment p.1 (p.1+l) p.2) =
      (fun p => segment 0 l (p.2-p.1)) := by
    ext p
    simp [segment,Set.indicator,sub_pos,add_comm]
  rw [he]
  exact (segment_box 0 l).meas.comp (measurable_snd.sub measurable_fst)

lemma echo_exists (hh : IsCurve h) (hu : Box 1 u) (l : ℝ) : ∃ E, Echo h u l E := by
  let b := echoSource h u l
  have hm : Measurable (Function.uncurry b) :=
    (measurable_const.sub (hu.meas.comp measurable_snd)).mul
      (param_future hh (b := fun t => segment t (t+l)) (param_seg l))
  have hb (t) : Box 1 (b t) := by
    have hs := segment_box t (t+l)
    refine ⟨hm.comp (measurable_const.prodMk measurable_id),fun x =>
      mul_nonneg (hu.compl.nn _) (future_nn hh hs.nn _),fun x => ?_⟩
    exact product_le_unit (hu.compl.ub x) (future_nn hh hs.nn _)
      ((future_bound hh hs x).trans (by simpa using hh.subcrit.le))
  have hi (t) : Integrable (b t) volume :=
    (future_mass hh (segment_box t (t+l)).meas (segment_int _ _)).1.bdd_mul (c := 1)
      hu.compl.meas.aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hu.ub x))]; exact hu.compl.ub x)
  choose E he hj heq using fun t => resolvent hh (hb t) (hi t)
  refine ⟨E,?_,he,hj,heq⟩
  let C := 1/(1-area h)
  have hp : 0 < C := div_pos zero_lt_one (sub_pos.mpr hh.subcrit)
  let T := fun g : ℝ → ℝ → ℝ => fun t x => b t x + future h (g t) x
  let a := fun n : ℕ => T^[n] (fun _ _ => 0)
  have ha (n : ℕ) : a (n+1) = T (a n) := Function.iterate_succ_apply' _ _ _
  have hf (n) : Measurable (Function.uncurry (a n)) ∧ ∀ t, Box C (a n t) := by
    induction n with
    | zero => exact ⟨measurable_const,fun _ => ⟨measurable_const,fun _ => le_rfl,fun _ => hp.le⟩⟩
    | succ n ih =>
      rw [ha]
      have h1 : Measurable (Function.uncurry (T (a n))) := hm.add (param_future hh ih.1)
      refine ⟨h1,fun t => ⟨h1.comp (measurable_const.prodMk measurable_id),
        fun x => add_nonneg ((hb t).nn _) (future_nn hh (ih.2 t).nn _),fun x => ?_⟩⟩
      have h2 : C*(1-area h) = 1 := div_mul_cancel₀ _ (sub_pos.mpr hh.subcrit).ne'
      exact (add_le_add ((hb t).ub x) (future_bound hh (ih.2 t) x)).trans (by linarith)
  have hl (n : ℕ) (t x) : |a n t x-E t x| ≤ C*area h^n := by
    induction n generalizing x with
    | zero => simpa [a,C,abs_of_nonneg ((he t).nn x)] using (he t).ub x
    | succ n ih =>
      rw [ha,heq t x]
      unfold T
      rw [add_sub_add_left_eq_sub,pow_succ',← mul_assoc,mul_right_comm C]
      have h3 : |future h (a n t) x - future h (E t) x| ≤ area h*(C*area h^n) := by
        unfold future
        rw [← integral_sub (future_int hh ((hf n).2 t) _) (future_int hh (he t) _),
          ← Real.norm_eq_abs, area,← integral_mul_const]
        apply norm_integral_le_of_norm_le (hh.int.restrict.mul_const _)
        refine ae_of_all _ fun r => ?_
        rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hh.nn _)]
        exact mul_le_mul_of_nonneg_left (ih _) (hh.nn _)
      exact h3.trans_eq (by ring)
  refine measurable_of_tendsto_metrizable (fun n => (hf n).1) (tendsto_pi_nhds.mpr ?_)
  intro p
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n : ℕ => C*area h^n) atTop (𝓝 0) by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hh.area_nn hh.subcrit).const_mul C)
    (fun _ => dist_nonneg)
  intro n
  dsimp only
  rw [Real.dist_eq]
  exact hl n p.1 p.2

end Broad

namespace Broad
open PastMap

def centers (L : ℝ) : Measure ℝ := volume.restrict (Set.Ioc (-L/2) (L/2))

instance centers_finite (L : ℝ) : IsFiniteMeasure (centers L) :=
  ⟨by rw [centers,Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩

lemma centers_mass {L : ℝ} (hL : 0 < L) : (centers L).real Set.univ = L := by
  rw [centers,Measure.real,Measure.restrict_apply_univ,← Measure.real,Real.volume_real_Ioc]
  rw [show L/2- -L/2 = L by ring,max_eq_left hL.le]

def total (L : ℝ) (E : ℝ → ℝ → ℝ) (x : ℝ) := ∫ t, E t x ∂centers L

variable {E : ℝ → ℝ → ℝ} {u χ z : ℝ → ℝ} {L l K A D δ ε : ℝ}

lemma total_int (he : ∀ t, Box K (E t)) (hm : Measurable (Function.uncurry E))
    (L x : ℝ) : Integrable (fun t => E t x) (centers L) := by
  have h1 : Measurable (fun t => E t x) := hm.comp (measurable_id.prodMk measurable_const)
  exact Integrable.of_bound h1.aestronglyMeasurable K (ae_of_all _ fun t => by
    rw [Real.norm_eq_abs,abs_of_nonneg ((he t).nn x)]; exact (he t).ub _)

lemma total_box (he : ∀ t, Box K (E t)) (hm : Measurable (Function.uncurry E))
    (L : ℝ) : Box ((centers L).real Set.univ*K) (total L E) := by
  have h1 : Measurable (total L E) :=
    hm.stronglyMeasurable.integral_prod_left'.measurable
  refine ⟨h1, fun x => integral_nonneg fun t => (he t).nn _,fun x => ?_⟩
  exact (integral_mono (total_int he hm L x) (integrable_const K)
    (fun t => (he t).ub x)).trans_eq (by rw [integral_const,smul_eq_mul])

lemma center_future (hh : IsCurve h) (he : ∀ t, Box K (E t))
    (hm : Measurable (Function.uncurry E)) (L x : ℝ) :
    (∫ t, future h (E t) x ∂centers L) = future h (total L E) x := by
  let μ := volume.restrict (Set.Ioi (0:ℝ))
  have h1 : Integrable (fun p : ℝ × ℝ => h p.2 * E p.1 (x+p.2)) ((centers L).prod μ) := by
    have h2 : Measurable (fun p : ℝ × ℝ => E p.1 (x+p.2)) :=
      hm.comp (measurable_fst.prodMk (measurable_const.add measurable_snd))
    exact ((hh.int.restrict (s := Set.Ioi 0)).comp_snd (centers L)).mul_bdd (c := K) h2.aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs,abs_of_nonneg ((he _).nn _)]; exact (he _).ub _)
  unfold future total
  rw [integral_integral_swap (f := fun t r => h r * E t (x+r)) h1]
  simp_rw [integral_const_mul]
  rfl

def targets (l t : ℝ) := segment t (t+l)

lemma total_targets (hl : 0 < l) (L x : ℝ) : total L (targets l) x ≤ l := by
  have hi : Integrable (fun t : ℝ => targets l t x) volume := by
    have he : (fun t : ℝ => targets l t x) = fun t => segment 0 l (x+ -t) := by
      ext t
      simp [targets,segment,Set.indicator,← sub_eq_add_neg,sub_pos,add_comm]
    rw [he]
    exact ((segment_int 0 l).comp_add_left x).comp_neg
  refine (setIntegral_le_integral hi (ae_of_all _ fun t => (segment_box _ _).nn _)).trans_eq ?_
  have he : (fun t : ℝ => targets l t x) = fun t => segment 0 l (x+ -t) := by
    ext t
    simp [targets,segment,Set.indicator,← sub_eq_add_neg,sub_pos,add_comm]
  rw [he,integral_neg_eq_self (fun y => segment 0 l (x+y)),integral_add_left_eq_self,
    segment_total hl.le]

lemma total_off (hl : l ≤ L/4) (hL : 0 < L) {x : ℝ} (hx : 3*L/4 < |x|) :
    total L (targets l) x = 0 := by
  unfold total centers
  rw [← integral_zero ℝ ℝ (μ := volume.restrict _)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  unfold targets segment
  apply Set.indicator_of_notMem
  exact fun h : x ∈ Set.Ioc t (t+l) =>
    hx.not_ge (abs_le.mpr (by constructor <;> linarith [ht.1,ht.2,h.1,h.2]))

end Broad

namespace Broad

variable {E : ℝ → ℝ → ℝ} {u χ z : ℝ → ℝ} {L l K A D δ ε : ℝ}

lemma total_le (st : Stage h χ z A δ L D ε)
    (hp : 0 < l) (hl : l ≤ L/4) (x : ℝ) : total L (targets l) x ≤ 2*l*χ x := by
  have hn := st.wide.box.nn x
  rcases lt_or_ge (3*L/4) |x| with ha|hx
  · rw [total_off hl st.wide.len ha]; positivity
  · have h1 := st.wide.core x (by linarith [st.wide.len])
    exact (total_targets hp L x).trans (by
      linarith [mul_le_mul_of_nonneg_left
        (show 1/2 ≤ χ x by linarith [st.wide.small_delta, st.wide.tiny]) hp.le])

lemma average_source (st : Stage h χ z A δ L D ε)
    (hp : 0 < l) (hl : l ≤ L/4) (x : ℝ) :
    (1-fitted h z x)*future h (total L (targets l)) x ≤ (4*ε*l)*χ x := by
  have hh := st.wide.curve
  have hs (t) : Box 1 (targets l t) := segment_box t (t+l)
  have hm : Measurable (Function.uncurry (targets l)) := param_seg l
  have hb : Box l (total L (targets l)) :=
    ⟨(total_box hs hm L).meas,(total_box hs hm L).nn,total_targets hp L⟩
  have he := st.wide.active
  have hn := st.wide.box.nn x
  rcases le_or_gt |x| L with hx|hx
  · have h1 := st.wide.core x hx
    have h2 : 1/2 ≤ χ x := by linarith [st.wide.small_delta,st.wide.tiny]
    have h3 := (future_bound hh hb x).trans (mul_le_of_le_one_left hp.le hh.subcrit.le)
    exact (mul_le_mul (st.core _ hx) h3 (future_nn hh hb.nn _) (by positivity)).trans (by
      linarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg he.le hp.le)])
  · apply (mul_le_of_le_one_left (future_nn hh hb.nn _) (sub_le_self _ (st.fit.box.nn x))).trans
    have hc := clip_curve hh A
    have h1 : future h (total L (targets l)) x ≤ 2*l*future (clipped h A) χ x := by
      unfold future
      rw [← integral_const_mul]
      apply setIntegral_mono_on (future_int hh hb x)
        ((future_int hc st.wide.box x).const_mul _) measurableSet_Ioi
      intro r hr
      by_cases hy : 3*L/4 < |x+r|
      · rw [total_off hl st.wide.len hy,mul_zero]
        exact mul_nonneg (by positivity) (mul_nonneg (hc.nn _) (st.wide.box.nn _))
      · have hra : A ≤ r := by
          have h2 := abs_le.mp (le_of_not_gt hy)
          rcases lt_abs.mp hx with h3|h3 <;>
            linarith [st.wide.space,st.wide.len,show 0 < r from hr]
        rw [st.wide.clip_eq hra,mul_left_comm (2*l)]
        exact mul_le_mul_of_nonneg_left (total_le st hp hl _) (hh.nn r)
    apply (h1.trans (mul_le_mul_of_nonneg_left (st.wide.tail x) (by positivity))).trans
    linarith [mul_le_mul_of_nonneg_right st.wide.small_delta (mul_nonneg hp.le hn),
      mul_nonneg he.le (mul_nonneg hp.le hn)]

lemma echo_total (st : Stage h χ z A δ L D ε) (hp : 0 < l) (hl : l ≤ L/4)
    (he : Echo h (fitted h z) l E) :
    ∀ x, total L E x ≤ 4*ε*l*D*χ x := by
  have hh := st.wide.curve
  have heps := st.wide.active
  apply st.wide.barrier (total_box he.box he.meas L) (by positivity)
  intro x
  have hs (t) : Box 1 (targets l t) := segment_box t (t+l)
  have hm : Measurable (Function.uncurry (targets l)) := param_seg l
  have hi {F : ℝ → ℝ → ℝ} {M : ℝ} (hb : ∀ t, Box M (F t))
      (hf : Measurable (Function.uncurry F)) :
      Integrable (fun t => future h (F t) x) (centers L) :=
    total_int (E := fun t => future h (F t)) (fun t =>
      ⟨future_meas hh (hb t).meas,future_nn hh (hb t).nn,future_bound hh (hb t)⟩)
      (param_future hh hf) L x
  have h1 : total L E x = (1-fitted h z x) * future h (total L (targets l)) x +
      future h (total L E) x := by
    rw [← center_future hh hs hm,← center_future hh he.box he.meas,
      ← integral_const_mul,← integral_add ((hi hs hm).const_mul _) (hi he.box he.meas)]
    exact integral_congr_ae (ae_of_all _ fun t => he.eqn t x)
  exact h1.trans_le (add_le_add_left (average_source st hp hl _) _)

end Broad

namespace Broad
open PastMap

variable {t l K : ℝ} {u z f a : ℝ → ℝ} {E : ℝ → ℝ → ℝ}

lemma Change.past (ha : Change h u f a t l) (hu : Tilt h z u) (hf : Window f K l)
    (he : Echo h u l E) {x : ℝ} (hx : x ≤ t) : a x ≤ (1+K)*E t x := by
  have hh := hu.curve
  have hp := hf.bound
  obtain ⟨M,hM⟩ := ha.box
  have hm := (hM.nn 0).trans (hM.ub 0)
  have hn (j : ℕ) : 0 ≤ M*area h^j := mul_nonneg hm (pow_nonneg hh.area_nn _)
  have hb (j : ℕ) : ∀ y, a y ≤
      (1+K)*(segment t (t+l) y+E t y)+M*area h^j := by
    induction j with
    | zero =>
      intro y
      rw [pow_zero,mul_one]
      exact (hM.ub _).trans (le_add_of_nonneg_left (mul_nonneg (by positivity)
        (add_nonneg ((segment_box _ _).nn _) ((he.box _).nn _))))
    | succ j ih =>
      intro y
      have hs := segment_box t (t+l)
      have hE := he.box t
      by_cases hy : y ≤ t
      · have h1 : future h a y ≤ (1+K)*(future h (segment t (t+l)) y +
            future h (E t) y) + M*area h^(j+1) := by
          have hi := future_int hh hs y
          have hj := future_int hh hE y
          rw [pow_succ',mul_left_comm M (area h), future,future,future,
            ← integral_add' hi hj, ← integral_const_mul,area,← integral_mul_const,
            ← integral_add ((hi.add hj).const_mul _) (hh.int.restrict.mul_const _)]
          apply integral_mono (future_int hh hM y)
            ((((hi.add hj).const_mul _)).add (hh.int.restrict.mul_const _))
          intro r
          simp only [Pi.add_apply]
          exact (mul_le_mul_of_nonneg_left (ih (y+r)) (hh.nn _)).trans_eq (by
            unfold area; ring)
        have h2 := mul_le_mul_of_nonneg_left h1 (hu.box.compl.nn y)
        have h3 := mul_le_of_le_one_left (future_nn hh hE.nn y) (hu.box.compl.ub y)
        have h4 := mul_le_of_le_one_left (hn (j+1)) (hu.box.compl.ub y)
        have h5 := he.eqn t y
        unfold echoSource at h5
        apply (ha.before _ hy).trans
        rw [h5, show segment t (t+l) y = 0 by simp [segment,hy.not_gt]]
        have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1+K by positivity)
        unfold complTest at *
        linarith
      · rcases le_or_gt y (t+l) with hy'|hy'
        · have h1 : y ∈ Set.Ioc t (t+l) := ⟨lt_of_not_ge hy,hy'⟩
          have h2 : segment t (t+l) y = 1 := Set.indicator_of_mem h1 _
          have hu1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (future_nn hh hu.box.nn y))
          have ha1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (future_nn hh ha.nn y))
          have h3 := (mul_le_of_le_one_right (mul_nonneg (hf.box.nn (y-t))
            (Real.exp_pos (-future h u y)).le) ha1).trans
              ((mul_le_of_le_one_right (hf.box.nn _) hu1).trans (hf.box.ub _))
          rw [ha.inside y h1,h2]
          linarith [hu.box.nn y,hn (j+1),mul_nonneg (show 0 ≤ 1+K by positivity) (hE.nn y)]
        · rw [ha.after _ hy']
          exact add_nonneg (mul_nonneg (by positivity) (add_nonneg (hs.nn _) (hE.nn _))) (hn _)
  have ht := (tendsto_const_nhds (x := (1+K)*(segment t (t+l) x + E t x))).add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hh.area_nn hh.subcrit).const_mul M)
  simpa [segment,hx.not_gt] using ge_of_tendsto' ht (fun j => hb j x)

end Broad

namespace Broad
open PastMap

lemma nn_swap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {F : X → Y → ℝ} (hm : Measurable (Function.uncurry F)) (hn : ∀ x y, 0 ≤ F x y)
    (hi : ∀ᵐ x ∂μ, Integrable (F x) ν)
    (hj : Integrable (fun x => ∫ y, F x y ∂ν) μ) :
    Integrable (fun y => ∫ x, F x y ∂μ) ν ∧
     (∫ y, ∫ x, F x y ∂μ ∂ν) = ∫ x, ∫ y, F x y ∂ν ∂μ := by
  have h1 : Integrable (Function.uncurry F) (μ.prod ν) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨hi,?_⟩
    simpa only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_of_nonneg (hn _ _)] using hj
  exact ⟨h1.integral_prod_right, (integral_integral_swap (f := F) h1).symm⟩

variable {E : ℝ → ℝ → ℝ} {χ u f v : ℝ → ℝ} {L K q : ℝ}

lemma pair_param (hB : IsStationaryBackground P B) (hm : Measurable (Function.uncurry E)) :
    Measurable (fun p : Ω × ℝ => pairing B (E p.2) p.1) :=
  (show Measurable (fun p : (Ω × ℝ) × ℝ => B p.1.1 p.2 * E p.1.2 p.2) from
    (hB.1.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hm.comp (measurable_fst.snd.prodMk measurable_snd))
  ).stronglyMeasurable.integral_prod_right'.measurable

variable [IsProbabilityMeasure P]

lemma pair_fubini (hB : IsStationaryBackground P B) (L : ℝ)
    (hm : Measurable (Function.uncurry E)) (he : ∀ t, Box K (E t))
    (hi : Integrable (total L E) volume) :
    ∀ᵐ ω ∂P, Integrable (fun t => pairing B (E t) ω) (centers L) ∧
      (∫ t, pairing B (E t) ω ∂centers L) = pairing B (total L E) ω := by
  filter_upwards [pair_ae hB (total_box he hm L).meas hi] with ω hw
  have hb : Measurable (B ω) := hB.1.comp (measurable_const.prodMk measurable_id)
  have hn (x t) : 0 ≤ B ω x * E t x := mul_nonneg (hB.2.1 _ _) ((he _).nn _)
  have hi' : Integrable (fun x => ∫ t, B ω x * E t x ∂centers L) volume := by
    simp_rw [integral_const_mul];exact hw
  have h1 := nn_swap (F := fun x t => B ω x * E t x)
    ((hb.comp measurable_fst).mul (hm.comp measurable_swap)) hn
    (ae_of_all _ fun x => (total_int he hm L x).const_mul _) hi'
  simp_rw [integral_const_mul] at h1
  exact h1

lemma bias_total (hB : IsStationaryBackground P B) (hu : Source u) (hχ : Source χ)
    (hm : Measurable (Function.uncurry E)) (he : ∀ t, Box K (E t))
    (hb : ∀ x, total L E x ≤ q*χ x) (hq : 0 ≤ q) :
    Integrable (fun t => biased P B u (pairing B (E t))) (centers L) ∧
      (∫ t, biased P B u (pairing B (E t)) ∂centers L) ≤ q*biased P B u (pairing B χ) := by
  have hs := total_box he hm L
  have hi := (hχ.int.const_mul q).mono_nonneg hs.meas.aestronglyMeasurable
    (ae_of_all _ hs.nn) (ae_of_all _ hb)
  have h1 := pair_fubini hB L hm he hi
  have hn (ω t) : 0 ≤ weight B u ω * pairing B (E t) ω :=
    mul_nonneg (Real.exp_pos _).le (integral_nonneg fun x =>
      mul_nonneg (hB.2.1 _ _) ((he t).nn _))
  have h2 : Integrable (fun ω => ∫ t, weight B u ω * pairing B (E t) ω ∂centers L) P := by
    apply (bias_int hB hu ((Source.bound hs hi).weighted hB)).congr
    filter_upwards [h1] with ω hw
    rw [integral_const_mul,hw.2]
  obtain ⟨h3,h4⟩ := nn_swap (F := fun ω t => weight B u ω * pairing B (E t) ω)
    (((weight_meas hB hu.meas).comp measurable_fst).mul (pair_param hB hm)) hn
    (h1.mono fun ω hw => hw.1.const_mul _) h2
  refine ⟨h3.div_const _,?_⟩
  have h5 : (∫ t, biased P B u (pairing B (E t)) ∂centers L) =
      biased P B u (pairing B (total L E)) := by
    unfold biased
    rw [integral_div,h4]
    congr 1
    apply integral_congr_ae
    filter_upwards [h1] with ω hw
    rw [integral_const_mul,hw.2]
  rw [h5,← bias_scale]
  apply bias_mono hB hu ((Source.bound hs hi).weighted hB) ((hχ.weighted hB).const_mul _)
  have h6 := pair_mono_ae hB hs.meas hi (hχ.scale hq).meas (hχ.scale hq).int hb
  filter_upwards [h6] with ω hw
  unfold pairing at *
  simpa only [mul_left_comm (B ω _) q,integral_const_mul] using hw

lemma ratio_dist (hB : IsStationaryBackground P B) (hu : Source u)
    (hf : Source f) (hv : Source v) (hχ : Source χ)
    (hle : ∀ x, |f x-v x| ≤ χ x) :
    |ratio P B u f - ratio P B u v| ≤ biased P B u (pairing B χ) := by
  rw [ratio_eq hB hu hf,ratio_eq hB hu hv]
  unfold biased
  rw [← sub_div,abs_div,abs_of_pos (laplace_pos hB hu)]
  apply div_le_div_of_nonneg_right _ (laplace_pos hB hu).le
  rw [← integral_sub (bias_int hB hu (weight_int hB hf))
    (bias_int hB hu (weight_int hB hv)), ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (bias_int hB hu (hχ.weighted hB))
  have h1 := source_diff hf hv
  filter_upwards [pair_bound hB hf hv,pair_mono_ae hB h1.meas h1.int hχ.meas hχ.int hle]
    with ω h2 h3
  rw [← mul_sub, Real.norm_eq_abs, abs_mul,abs_of_pos (show 0 < weight B u ω from Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left ((exp_dist (hf.pair_nn hB ω) (hv.pair_nn hB ω)).trans
    (h2.trans h3)) (Real.exp_pos _).le

end Broad

namespace Broad
open PastMap

variable {f a w z χ u : ℝ → ℝ} {K M A δ L D ε l t C : ℝ} [IsProbabilityMeasure P]

def cost (l K M D : ℝ) := allowance l K M*(2*l)+(1+K)*(4*l*D)

lemma ratio_error (hB : IsStationaryBackground P B)
    (st : Stage h χ z A δ L D ε) (hC : biased P B (fitted h z) (pairing B χ) ≤ C*L)
    (hf : Window f K l) (hw : Probe h f w)
    (hM : ∀ r, h r ≤ M) (hsmall : M*(∫ x, f x) ≤ 1/2) (hl : l ≤ L/4) :
    ∃ R : ℝ → ℝ, Integrable R (centers L) ∧
      (∫ t, R t ∂centers L) ≤ cost l K M D * ε * (C*L) ∧
      ∀ t, |t| ≤ L/2 → ∀ a, Change h (fitted h z) f a t l →
        |ratio P B (fitted h z) a - ratio P B (fitted h z) (predicted h w t)| ≤ R t := by
  have hh := st.wide.curve
  have hε := st.wide.active
  have hp := hf.len
  have hk := hf.bound
  have hm := (hh.nn 0).trans (hM _)
  have hd := zero_le_one.trans st.wide.slack
  obtain ⟨E,he⟩ := echo_exists hh st.fit.box l
  let b := allowance l K M*ε
  have hb : 0 ≤ b := by unfold b allowance; positivity
  have hq : 0 ≤ cost l K M D*ε := by unfold cost allowance; positivity
  let F := fun t x => b * targets l t x + (1+K)*E t x
  have hF : Measurable (Function.uncurry F) :=
    (measurable_const.mul (param_seg l)).add (measurable_const.mul he.meas)
  have hs (t) : Box 1 (targets l t) := segment_box _ _
  have hG (t) : Source (F t) :=
    ((Source.seg t (t+l)).scale hb).add
      ((Source.bound (he.box t) (he.int t)).scale (by positivity))
  have hH (t) : Box (b*1+(1+K)*(1/(1-area h))) (F t) :=
    ⟨(hG t).meas,(hG t).nn,fun x => add_le_add
      (mul_le_mul_of_nonneg_left ((hs t).ub _) hb)
      (mul_le_mul_of_nonneg_left ((he.box t).ub _) (by positivity))⟩
  have h1 (x) : total L F x ≤ cost l K M D*ε*χ x := by
    unfold total F
    rw [integral_add ((total_int hs (param_seg l) L x).const_mul _)
      ((total_int he.box he.meas L x).const_mul _),integral_const_mul,integral_const_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left (total_le st hp hl x) hb)
      (mul_le_mul_of_nonneg_left (echo_total st hp hl he x)
        (show 0 ≤ 1+K by positivity))).trans_eq (by unfold b cost;ring)
  obtain ⟨h2,h3⟩ := bias_total hB st.fit.src (Source.bound st.wide.box st.wide.int) hF hH h1 hq
  refine ⟨_,h2,h3.trans (mul_le_mul_of_nonneg_left hC hq),fun t ht a ha => ?_⟩
  apply ratio_dist hB st.fit.src ha.toSource (hw.predict hh hf t).2 (hG t)
  intro x
  by_cases hx : x ∈ Set.Ioc t (t+l)
  · have heq : targets l t x = 1 := by simp [targets,segment,hx]
    unfold F
    rw [heq,mul_one]
    exact (inner_approx st hf hw hM hsmall ha ht hl x hx).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) ((he.box t).nn _)))
  rw [predicted,(hw.window hf).on_shift t x hx,mul_zero,sub_zero,abs_of_nonneg (ha.nn _)]
  rcases le_or_gt x t with h4|h4
  · exact (ha.past st.fit hf he h4).trans
      (le_add_of_nonneg_left (mul_nonneg hb ((hs t).nn _)))
  rw [ha.after _ (lt_of_not_ge fun h5 => hx ⟨h4,h5⟩)]
  exact (hG t).nn _

end Broad

namespace Broad
open PastMap
variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']
  {f a w v z χ u : ℝ → ℝ} {K M A δ L D ε l t C C' : ℝ}

def moving (P : Measure Ω) (B : Ω → ℝ → ℝ) (h u f : ℝ → ℝ) (t : ℝ) :=
  ratio P B u (predicted h f t)

def avg (P : Measure Ω) (B : Ω → ℝ → ℝ) (h u : ℝ → ℝ) (L : ℝ) (f : ℝ → ℝ) :=
  (∫ t, moving P B h u f t ∂centers L) / L

lemma predict_src (hf : Source f) (h : ℝ → ℝ) (t : ℝ) : Source (predicted h f t) :=
  (slide_source hf t).scale (factor_pos h).le

lemma moving_mem (hB : IsStationaryBackground P B) (hu : Source u) (hf : Source f)
    (h : ℝ → ℝ) (t : ℝ) : moving P B h u f t ∈ Set.Icc (0:ℝ) 1 := by
  have hp := laplace_pos hB hu
  have hs := predict_src hf h t
  refine ⟨(div_pos (laplace_pos hB (hu.add hs)) hp).le, (div_le_one hp).mpr ?_⟩
  apply integral_mono_ae (weight_int hB (hu.add hs)) (weight_int hB hu)
  filter_upwards [hu.pair_add hB hs] with ω hw
  change Real.exp (-pairing B _ ω) ≤ Real.exp (-pairing B u ω)
  rw [hw]
  exact Real.exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_right (hs.pair_nn hB _)))

lemma moving_int (hB : IsStationaryBackground P B) (hu : Source u) (hf : Source f)
    (h : ℝ → ℝ) (L : ℝ) : Integrable (moving P B h u f) (centers L) := by
  have hm : Measurable (Function.uncurry (fun t x => u x + predicted h f t x)) :=
    (hu.meas.comp measurable_snd).add
      (measurable_const.mul (hf.meas.comp (measurable_snd.sub measurable_fst)))
  have hm' : Measurable (moving P B h u f) :=
    ((pair_param hB hm).neg.exp.stronglyMeasurable.integral_prod_left'.measurable).div_const _
  apply Integrable.of_bound hm'.aestronglyMeasurable 1
  filter_upwards with t
  have ht := moving_mem hB hu hf h t
  rw [Real.norm_eq_abs,abs_of_nonneg ht.1]; exact ht.2

lemma avg_mem (hB : IsStationaryBackground P B) (hu : Source u) (hf : Source f)
    (h : ℝ → ℝ) (hL : 0 < L) : avg P B h u L f ∈ Set.Icc (0:ℝ) 1 := by
  have hm := moving_mem hB hu hf h
  refine ⟨div_nonneg (integral_nonneg (fun t => (hm t).1)) hL.le,(div_le_one hL).mpr ?_⟩
  exact (integral_mono (moving_int hB hu hf h L) (integrable_const 1) (fun t => (hm t).2)).trans_eq
    (by rw [integral_const,centers_mass hL,smul_eq_mul,mul_one])

lemma avg_compare (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (hlaw : SameTiming P B h P' B' g)
    (st : Stage h χ z A δ L D ε) (st' : Stage g χ z A δ L D ε)
    (hC : biased P B (fitted h z) (pairing B χ) ≤ C*L)
    (hC' : biased P' B' (fitted g z) (pairing B' χ) ≤ C'*L)
    (hf : Window f K l) (hw : Probe h f w) (hv : Probe g f v)
    (hM : ∀ r, h r ≤ M) (hM' : ∀ r, g r ≤ M) (hsmall : M*(∫ x, f x) ≤ 1/2) (hl : l ≤ L/4) :
    |avg P B h (fitted h z) L w - avg P' B' g (fitted g z) L v| ≤
      cost l K M D * (C+C') * ε := by
  obtain ⟨R,hi,h1,h2⟩ := ratio_error hB st hC hf hw hM hsmall hl
  obtain ⟨S,hj,h3,h4⟩ := ratio_error hB' st' hC' hf hv hM' hsmall hl
  have hp := st.wide.len
  unfold avg
  rw [← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp,← integral_sub
    (moving_int hB st.fit.src hw.toSource h L)
    (moving_int hB' st'.fit.src hv.toSource g L),← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le (hi.add hj) _).trans
  · rw [integral_add' hi hj]; linarith
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht' : |t| ≤ L/2 := abs_le.mpr ⟨by linarith [ht.1],ht.2⟩
  obtain ⟨a,b,ha,hb,he⟩ := changed_ratio hB hB' hlaw st.fit st'.fit hf.box hf.bound hf.len t
  rw [Real.norm_eq_abs]
  apply (abs_sub_le _ (ratio P B (fitted h z) a) _).trans
  rw [abs_sub_comm _ (ratio _ _ _ a)]
  exact add_le_add (h2 t ht' a ha) (he.symm ▸ h4 t ht' b hb)

end Broad

namespace Broad
open PastMap

variable [IsProbabilityMeasure P] {f v z χ u : ℝ → ℝ} {K M A δ L D ε l t C : ℝ}

lemma flip_src (hf : Source f) : Source (flipTime f) :=
  ⟨hf.meas.comp measurable_neg,fun _ => hf.nn _,hf.int.comp_neg⟩

lemma avg_flip (hB : IsBackground P B) (hu : Source u) (hf : Source f)
    (h : ℝ → ℝ) (hL : 0 < L) :
    avg P B h (flipTime u) L (flipTime f) = avg P B h u L f := by
  have he : moving P B h (flipTime u) (flipTime f) = fun t => moving P B h u f (-t) := by
    ext t
    unfold moving ratio
    have hp : predicted h (flipTime f) t = flipTime (predicted h f (-t)) := by
      ext x; simp [predicted,flipTime,slide,sub_eq_add_neg,add_comm]
    rw [hp,hB.laplace_flip hu,← hB.laplace_flip (hu.add (predict_src hf h (-t)))]
    rfl
  have hl : -L/2 ≤ L/2 := by linarith
  unfold avg centers
  rw [he,← intervalIntegral.integral_of_le hl,intervalIntegral.integral_comp_neg,
      neg_div,neg_neg,intervalIntegral.integral_of_le (by linarith)]

lemma avg_slide (hB : IsStationaryBackground P B) (hu : Source u) (hf : Source f)
    (h : ℝ → ℝ) (hL : 0 < L) (y : ℝ) :
    |avg P B h u L (slide f y) - avg P B h u L f| ≤ 2*|y|/L := by
  let F := moving P B h u f
  have he : moving P B h u (slide f y) = fun t => F (t+y) := by
    ext t
    have hp : predicted h (slide f y) t = predicted h f (t+y) := by
      ext x; simp [predicted,slide,sub_add_eq_sub_sub]
    exact congrArg (ratio P B u) hp
  have hi (a b : ℝ) : IntervalIntegrable F volume a b := by
    rw [intervalIntegrable_iff]
    let r := 2*(|a|+|b|+1)
    apply (show IntegrableOn F (Set.Ioc (-r/2) (r/2)) volume from
      moving_int hB hu hf h r).mono_set
    intro x hx
    simp only [Set.uIoc,Set.mem_Ioc,min_lt_iff,le_max_iff] at hx
    unfold r
    have ha := abs_le.mp (le_refl |a|)
    have hb := abs_le.mp (le_refl |b|)
    rcases hx with ⟨ha'|ha',hb'|hb'⟩ <;> constructor <;> linarith [abs_nonneg a,abs_nonneg b]
  have hb (a : ℝ) : |∫ x in a..a+y, F x| ≤ |y| := by
    rw [← Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) _).trans
    · simp
    intro x _
    have hx := moving_mem hB hu hf h x
    rw [Real.norm_eq_abs,abs_of_nonneg hx.1]; exact hx.2
  have hl : -L/2 ≤ L/2 := by linarith
  unfold avg centers
  rw [he,← sub_div,abs_div,abs_of_pos hL,← intervalIntegral.integral_of_le hl,
    ← intervalIntegral.integral_of_le hl,intervalIntegral.integral_comp_add_right]
  apply div_le_div_of_nonneg_right _ hL.le
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hi (-L/2) (-L/2+y)) (hi _ (L/2+y))
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hi (-L/2) (L/2)) (hi _ (L/2+y))
  change |(∫ x in -L/2+y..L/2+y, F x) - ∫ x in -L/2..L/2, F x| ≤ _
  have h3 := abs_le.mp (hb (-L/2))
  have h4 := abs_le.mp (hb (L/2))
  rw [abs_le];constructor <;> linarith

end Broad

namespace Broad
open PastMap

structure Test (f : ℝ → ℝ) : Prop extends Source f where
  box : ∃ K, Box K f
  support : ∃ R, ∀ x, R < |x| → f x = 0

variable {f v z χ u : ℝ → ℝ} {K M A δ L D ε l t C : ℝ}

lemma Window.test (hf : Window f K l) : Test f :=
  ⟨hf.src,⟨K,hf.box⟩,l,fun x hx => hf.off x (fun h =>
    hx.not_ge (by rw [abs_of_pos h.1]; exact h.2))⟩

lemma Test.flip (hf : Test f) : Test (flipTime f) := by
  obtain ⟨K,hK⟩ := hf.box
  obtain ⟨R,hR⟩ := hf.support
  exact ⟨flip_src hf.toSource,⟨K,hK.flip⟩,R,fun x hx => hR _ (by rwa [abs_neg])⟩

lemma Test.slide (hf : Test f) (y : ℝ) : Test (Broad.slide f y) := by
  obtain ⟨K,hK⟩ := hf.box
  obtain ⟨R,hR⟩ := hf.support
  refine ⟨slide_source hf.toSource y,⟨K,Box_slide hK y⟩,R+|y|,fun x hx => hR _ ?_⟩
  linarith [abs_sub_le x (x-y) 0,show |x-(x-y)| = |y| by ring_nf,
    show |x-0| = |x| by simp,show |x-y-0| = |x-y| by simp]

lemma Test.scale (hf : Test f) (ht : 0 ≤ t) : Test (fun x => t*f x) := by
  obtain ⟨K,hK⟩ := hf.box
  obtain ⟨R,hR⟩ := hf.support
  have hs := hf.toSource.scale ht
  exact ⟨hs,⟨t*K,⟨hs.meas,hs.nn,fun x => mul_le_mul_of_nonneg_left (hK.ub x) ht⟩⟩,
    R,fun x hx => by rw [hR x hx,mul_zero]⟩

lemma Test.add (hf : Test f) (hv : Test v) : Test (fun x => f x+v x) := by
  obtain ⟨K,hK⟩ := hf.box
  obtain ⟨J,hJ⟩ := hv.box
  obtain ⟨R,hR⟩ := hf.support
  obtain ⟨S,hS⟩ := hv.support
  have hs := hf.toSource.add hv.toSource
  exact ⟨hs,⟨K+J,⟨hs.meas,hs.nn,fun x => add_le_add (hK.ub _) (hJ.ub _)⟩⟩,
    max R S,fun x hx => by rw [hR x (max_lt_iff.mp hx).1,hS x (max_lt_iff.mp hx).2,add_zero]⟩

lemma Test.diff (hf : Test f) (hv : Test v) : Test (Broad.diff f v) := by
  obtain ⟨K,hK⟩ := hf.box
  obtain ⟨J,hJ⟩ := hv.box
  obtain ⟨R,hR⟩ := hf.support
  obtain ⟨S,hS⟩ := hv.support
  have hs := source_diff hf.toSource hv.toSource
  refine ⟨hs,⟨K+J,⟨hs.meas,hs.nn,fun x => ?_⟩⟩,
    max R S,fun x hx => by simp [Broad.diff,hR x (max_lt_iff.mp hx).1,hS x (max_lt_iff.mp hx).2]⟩
  rw [Broad.diff,abs_le];constructor <;> linarith [hf.nn x,hv.nn x,hK.ub x,hJ.ub x]

lemma total_slide (st : Stage h χ z A δ L D ε)
    (hf : Source f) (hr : ∀ x, L/2 < |x| → f x = 0) (x : ℝ) :
    total L (slide f) x ≤ 2*(∫ y, f y)*χ x := by
  have hn : 0 ≤ ∫ y, f y := integral_nonneg hf.nn
  have hp := st.wide.box.nn x
  rcases le_or_gt |x| L with hx|hx
  · have hi : Integrable (fun t => slide f t x) volume := by
      simp only [slide,sub_eq_add_neg];exact (hf.int.comp_add_left x).comp_neg
    apply (setIntegral_le_integral hi (ae_of_all _ fun t => hf.nn _)).trans
    simp only [slide,sub_eq_add_neg,integral_neg_eq_self (fun y => f (x+y)),integral_add_left_eq_self]
    linarith [mul_le_mul_of_nonneg_left (show 1/2 ≤ χ x by
      linarith [st.wide.core x hx,st.wide.small_delta,st.wide.tiny]) hn]
  · apply le_trans _ (show 0 ≤ 2*(∫ y, f y)*χ x by positivity)
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    apply (hr _ _).le
    rw [lt_abs]
    rcases lt_abs.mp hx with h1|h1
    · left;linarith [ht.2]
    · right;linarith [ht.1]

end Broad

namespace Broad
open PastMap

variable [IsProbabilityMeasure P] {f v z χ u : ℝ → ℝ} {A δ L D ε C : ℝ}

def distance (f v : ℝ → ℝ) := ∫ y, diff f v y

lemma avg_lip (hB : IsStationaryBackground P B)
    (st : Stage h χ z A δ L D ε) (hC : biased P B (fitted h z) (pairing B χ) ≤ C*L)
    (hf : Test f) (hv : Test v) (hr : ∀ x, L/2 < |x| → diff f v x = 0) :
    |avg P B h (fitted h z) L f - avg P B h (fitted h z) L v| ≤ 2*C*distance f v := by
  have hd := hf.diff hv
  obtain ⟨K,hK⟩ := hd.box
  have hm : Measurable (Function.uncurry (slide (diff f v))) :=
    hd.meas.comp (measurable_snd.sub measurable_fst)
  have hn : 0 ≤ distance f v := integral_nonneg hd.nn
  obtain ⟨hi,h1⟩ := bias_total hB st.fit.src (Source.bound st.wide.box st.wide.int) hm
    (Box_slide hK) (total_slide st hd.toSource hr) (show 0 ≤ 2*distance f v by positivity)
  have hp := st.wide.len
  unfold avg
  rw [← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp,← integral_sub
    (moving_int hB st.fit.src hf.toSource h L)
    (moving_int hB st.fit.src hv.toSource h L),← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le hi _).trans
  · exact (h1.trans (mul_le_mul_of_nonneg_left hC (show 0 ≤ 2*distance f v by positivity))).trans_eq (by unfold distance;ring)
  filter_upwards with t
  rw [Real.norm_eq_abs]
  apply ratio_dist hB st.fit.src (predict_src hf.toSource h t)
    (predict_src hv.toSource h t) (slide_source hd.toSource t)
  intro x
  rw [predicted,predicted,← mul_sub,abs_mul,abs_of_pos (factor_pos h)]
  exact mul_le_of_le_one_left (abs_nonneg _) (factor_le st.wide.curve)

end Broad

namespace Broad
open PastMap

structure Rules (F : (ℝ → ℝ) → ℝ) : Prop where
  unit : F 0 = 1
  mem : ∀ {f}, Test f → F f ∈ Set.Icc (0:ℝ) 1
  mono : ∀ {f v}, Test f → Test v → f ≤ v → F v ≤ F f
  blend : ∀ {f v} {a b : ℝ}, Test f → Test v → 0 ≤ a → 0 ≤ b → a+b = 1 →
    F (a • f + b • v) ≤ a*F f + b*F v
  drop : ∀ {f v w}, Test f → Test v → Test w → f ≤ v →
    F (f+w) - F (v+w) ≤ F f - F v

lemma zero_test : Test 0 :=
  ⟨⟨measurable_const,fun _ => le_rfl,integrable_zero _ _ _⟩,
    ⟨0,measurable_const,fun _ => le_rfl,fun _ => le_rfl⟩,0,fun _ _ => rfl⟩

variable [IsProbabilityMeasure P] {f v w u : ℝ → ℝ} {L : ℝ}

lemma wt_mono (hB : IsStationaryBackground P B) (hf : Source f) (hv : Source v) (hle : f ≤ v) :
    weight B v ≤ᵐ[P] weight B f :=
  (pair_mono_ae hB hf.meas hf.int hv.meas hv.int hle).mono fun _ h =>
    Real.exp_le_exp.mpr (neg_le_neg h)

lemma wt_sum (hB : IsStationaryBackground P B) (hf : Source f) (hv : Source v) :
    ∀ᵐ ω ∂P, weight B (f+v) ω = weight B f ω * weight B v ω := by
  filter_upwards [hf.pair_add hB hv] with ω hw
  change Real.exp (-pairing B (fun x => f x+v x) ω) = _
  rw [hw,neg_add,Real.exp_add]
  rfl

lemma wt_blend (hB : IsStationaryBackground P B) (hf : Source f) (hv : Source v)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b = 1) :
    ∀ᵐ ω ∂P, weight B (a • f + b • v) ω ≤ a*weight B f ω + b*weight B v ω := by
  filter_upwards [(hf.scale ha).pair_add hB (hv.scale hb)] with ω hw
  have h1 := convexOn_exp.2 (Set.mem_univ (-pairing B f ω))
    (Set.mem_univ (-pairing B v ω)) ha hb hs
  change Real.exp (-pairing B (fun x => a*f x+b*v x) ω) ≤ _
  rw [hw]
  unfold pairing at *
  simp only [mul_left_comm (B ω _) a,mul_left_comm (B ω _) b,integral_const_mul]
  simp only [smul_eq_mul,mul_neg,← neg_add] at h1; exact h1

lemma ratio_rules (hB : IsStationaryBackground P B) (hu : Source u) :
    Rules (ratio P B u) := by
  have hp := laplace_pos hB hu
  have hi {f} (hf : Test f) := weight_int hB (hu.add hf.toSource)
  have h0 : ratio P B u 0 = 1 := by simp [ratio,hp.ne']
  have hm {f v} (hf : Test f) (hv : Test v) (hle : f ≤ v) : ratio P B u v ≤ ratio P B u f :=
    div_le_div_of_nonneg_right (integral_mono_ae (hi hv) (hi hf)
      (wt_mono hB (hu.add hf.toSource) (hu.add hv.toSource) fun x => add_le_add_right (hle x) _)) hp.le
  refine ⟨h0,fun hf => ⟨(div_pos (laplace_pos hB (hu.add hf.toSource)) hp).le,
    (hm zero_test hf hf.nn).trans_eq h0⟩,hm,?_,?_⟩
  · intro f v a b hf hv ha hb hs
    have he : (fun x => u x+(a • f+b • v) x) = a • (u+f)+b • (u+v) := by
      ext x; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; linear_combination -u x*hs
    unfold ratio laplace
    rw [he,← mul_div_assoc,← mul_div_assoc,← add_div,← integral_const_mul,← integral_const_mul,
      ← integral_add ((hi hf).const_mul _) ((hi hv).const_mul _)]
    exact div_le_div_of_nonneg_right (integral_mono_ae
      (weight_int hB (((hu.add hf.toSource).scale ha).add ((hu.add hv.toSource).scale hb)))
      (((hi hf).const_mul _).add ((hi hv).const_mul _))
      (wt_blend hB (hu.add hf.toSource) (hu.add hv.toSource) ha hb hs)) hp.le
  · intro f v w hf hv hw hle
    unfold ratio laplace
    simp only [Pi.add_apply]
    rw [← sub_div,← sub_div,← integral_sub (hi (hf.add hw)) (hi (hv.add hw)),
      ← integral_sub (hi hf) (hi hv)]
    apply div_le_div_of_nonneg_right _ hp.le
    apply integral_mono_ae ((hi (hf.add hw)).sub (hi (hv.add hw))) ((hi hf).sub (hi hv))
    filter_upwards [wt_sum hB (hu.add hf.toSource) hw.toSource,
      wt_sum hB (hu.add hv.toSource) hw.toSource,wt_mono hB (hu.add hf.toSource) (hu.add hv.toSource)
        (fun x => add_le_add_right (hle x) _)] with ω h1 h2 h3
    change weight B (u+(f+w)) ω - weight B (u+(v+w)) ω ≤ _
    rw [← add_assoc,← add_assoc u v]
    rw [show weight B ((u+f)+w) ω = _ from h1,show weight B ((u+v)+w) ω = _ from h2,← sub_mul]
    exact mul_le_of_le_one_right (sub_nonneg.mpr h3)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hw.pair_nn hB _)))

end Broad

namespace Broad
open PastMap

lemma Rules.mean {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {F : X → (ℝ → ℝ) → ℝ} {L : ℝ}
    (hr : ∀ x, Rules (F x)) (hi : ∀ {f}, Test f → Integrable (fun x => F x f) μ)
    (hm : μ.real Set.univ = L) (hp : 0 < L) :
    Rules (fun f => (∫ x, F x f ∂μ)/L) := by
  have h0 : (∫ x, F x 0 ∂μ)/L = 1 := by
    simp_rw [fun x => (hr x).unit,integral_const,hm,smul_eq_mul,mul_one,div_self hp.ne']
  refine ⟨h0,?_,?_,?_,?_⟩
  · intro f hf
    exact ⟨div_nonneg (integral_nonneg fun x => ((hr x).mem hf).1) hp.le,
      (div_le_div_of_nonneg_right (integral_mono (hi hf) (hi zero_test) fun x =>
        ((hr x).mem hf).2.trans_eq (hr x).unit.symm) hp.le).trans_eq h0⟩
  · intro f v hf hv hle
    exact div_le_div_of_nonneg_right (integral_mono (hi hv) (hi hf)
      (fun x => (hr x).mono hf hv hle)) hp.le
  · intro f v a b hf hv ha hb hs
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,← integral_const_mul,← integral_const_mul,
      ← integral_add ((hi hf).const_mul _) ((hi hv).const_mul _)]
    exact div_le_div_of_nonneg_right (integral_mono (hi ((hf.scale ha).add (hv.scale hb)))
      (((hi hf).const_mul _).add ((hi hv).const_mul _))
      (fun x => (hr x).blend hf hv ha hb hs)) hp.le
  · intro f v w hf hv hw hle
    have h1 : Test (f+w) := hf.add hw
    have h2 : Test (v+w) := hv.add hw
    rw [← sub_div,← sub_div,← integral_sub (hi h1) (hi h2),← integral_sub (hi hf) (hi hv)]
    exact div_le_div_of_nonneg_right (integral_mono ((hi h1).sub (hi h2)) ((hi hf).sub (hi hv))
      (fun x => (hr x).drop hf hv hw hle)) hp.le

variable [IsProbabilityMeasure P] {f v w u : ℝ → ℝ} {L : ℝ}

lemma moving_rules (hB : IsStationaryBackground P B) (hu : Source u) (h : ℝ → ℝ) (t : ℝ) :
    Rules (fun f => moving P B h u f t) := by
  have hr := ratio_rules hB hu
  have hs {f} (hf : Test f) : Test (predicted h f t) :=
    (hf.slide t).scale (factor_pos h).le
  have hm {f v : ℝ → ℝ} (hle : f ≤ v) : predicted h f t ≤ predicted h v t :=
    fun x => mul_le_mul_of_nonneg_left (hle _) (factor_pos h).le
  have ha (f v) : predicted h (f+v) t = predicted h f t + predicted h v t := by
    ext x; simp [predicted,slide,mul_add]
  unfold moving
  refine ⟨?_,fun hf => hr.mem (hs hf),fun hf hv hl => hr.mono (hs hf) (hs hv) (hm hl),?_,?_⟩
  · rw [show predicted h 0 t = 0 by ext; simp [predicted,slide],hr.unit]
  · intro f v a b hf hv h1 h2 h3
    have he (c : ℝ) (g : ℝ → ℝ) : predicted h (c • g) t = c • predicted h g t := by
      ext; simp [predicted,slide,mul_left_comm]
    rw [ha,he,he]
    exact hr.blend (hs hf) (hs hv) h1 h2 h3
  · intro f v w hf hv hw hl
    rw [ha,ha]
    exact hr.drop (hs hf) (hs hv) (hs hw) (hm hl)

lemma avg_rules (hB : IsStationaryBackground P B) (hu : Source u) (h : ℝ → ℝ)
    (hp : 0 < L) : Rules (avg P B h u L) :=
  Rules.mean (F := fun t f => moving P B h u f t) (centers L)
    (moving_rules hB hu h) (fun hf => moving_int hB hu hf.toSource h L) (centers_mass hp) hp

def pool (J : ℕ) (F : ℕ → (ℝ → ℝ) → ℝ) (f : ℝ → ℝ) :=
  (∑ i ∈ Finset.range J, F i f) / J

lemma pool_rules {J : ℕ} {F : ℕ → (ℝ → ℝ) → ℝ} (hp : 0 < J)
    (hr : ∀ i, i < J → Rules (F i)) : Rules (pool J F) := by
  have he : pool J F = fun f => (∫ i : Fin J, F i f ∂Measure.count)/(J:ℝ) := by
    ext f
    rw [integral_count,Fin.sum_univ_eq_sum_range (fun i => F i f)];rfl
  rw [he]
  exact Rules.mean (F := fun i : Fin J => F i) Measure.count (fun i => hr i i.isLt)
    (fun _ => Integrable.of_finite) (by simp [Measure.real]) (by positivity)

end Broad

namespace Broad
open PastMap

variable {J : ℕ} {F G : ℕ → (ℝ → ℝ) → ℝ} {f v : ℝ → ℝ} {q : ℝ}

lemma pool_le (hp : 0 < J) (hb : ∀ i, i < J → F i f ≤ q) : pool J F f ≤ q := by
  rw [pool,div_le_iff₀ (by positivity : (0:ℝ)<J)]
  exact (Finset.sum_le_sum (s := Finset.range J)
    (fun i hi => hb i (Finset.mem_range.mp hi))).trans_eq (by simp [mul_comm])

lemma pool_dist (hp : 0 < J) (hb : ∀ i, i < J → |F i f - G i v| ≤ q) :
    |pool J F f - pool J G v| ≤ q := by
  unfold pool
  rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<J),
    div_le_iff₀ (by positivity : (0:ℝ)<J),← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact (Finset.sum_le_sum (s := Finset.range J)
    (fun i hi => hb i (Finset.mem_range.mp hi))).trans_eq (by simp [mul_comm])

lemma pairs_cancel (b : ℕ → ℝ) (m : ℕ) (hc : ∀ i, i < 2*m → i%2 = 0 → b i + b (i+1) = 0) :
    ∑ i ∈ Finset.range (2*m), b i = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,ih (fun i hi => hc i (by omega))]
    simp [Finset.sum_range_succ,hc (2*m) (by omega) (by omega)]

lemma pool_cancel (hp : 0 < J) (hj : J%2 = 0)
    (hr : ∀ i, i ≤ J → Rules (F i)) (hf : Test f) (r : ℕ)
    (hc : ∀ i, i < J → i%2 = r%2 → F (i+1) (flipTime f) = F i f ∧
      F (i+1) f = F i (flipTime f)) :
    |pool J F (flipTime f) - pool J F f| ≤ 2/(J:ℝ) := by
  let b := fun i => F i (flipTime f) - F i f
  have h1 (i) (hi : i < J) (he : i%2 = r%2) : b i+b (i+1) = 0 := by
    unfold b;rw [(hc i hi he).1,(hc i hi he).2];ring
  have h2 (i) (hi : i ≤ J) : |b i| ≤ 1 := by
    unfold b;rw [abs_le]
    have hx := (hr i hi).mem hf.flip
    have hy := (hr i hi).mem hf
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  unfold pool
  rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<J),← Finset.sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  change |∑ i ∈ Finset.range J, b i| ≤ 2
  have hJ : 2*(J/2) = J := by omega
  by_cases he : r%2 = 0
  · have h3 := pairs_cancel b (J/2) (fun i hi ha => h1 i (by omega) (by omega))
    rw [hJ] at h3
    rw [h3,abs_zero];norm_num
  · have h3 := pairs_cancel (fun i => b (i+1)) (J/2) (fun i hi ha =>
      h1 (i+1) (by omega) (by omega))
    rw [hJ] at h3
    have h4 : (∑ i ∈ Finset.range J, b i) = b 0 - b J := by
      have h5 := Finset.sum_range_succ b J
      rw [Finset.sum_range_succ',h3] at h5
      linarith
    rw [h4]
    exact (abs_sub _ _).trans (by linarith [h2 0 (by omega),h2 J le_rfl])

end Broad

namespace Broad
open PastMap

def cycleMean (P : Measure Ω) (B : Ω → ℝ → ℝ) (h : ℝ → ℝ)
    (L : ℝ) (J : ℕ) (z : ℕ → ℝ → ℝ) :=
  pool J (fun i => avg P B h (fitted h (z i)) L)

structure Trial (P : Measure Ω) (B : Ω → ℝ → ℝ) (h : ℝ → ℝ)
    (C R : ℝ) (J : ℕ) (F : (ℝ → ℝ) → ℝ) : Prop extends Rules F where
  lip : ∀ {f v}, Test f → Test v → (∀ x, R/2 < |x| → diff f v x = 0) →
    |F f - F v| ≤ 2*C*distance f v
  shift : ∀ {f}, Test f → ∀ y, |F (slide f y) - F f| ≤ 2*|y|/R
  flip : ∀ {f}, Test f → |F (flipTime f) - F f| ≤ 2/(J:ℝ)
  keep : ∀ {d q : ℝ}, (∀ u, Source u → (∀ x, u x < 1) → ∀ t,
    ratio P B u (predicted h (segment 0 d) t) ≤ q) → F (segment 0 d) ≤ q

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']
  {χ : ℝ → ℝ} {A δ L D ε R C C' : ℝ} {J : ℕ} {z : ℕ → ℝ → ℝ}

lemma cycle_trial (hB : IsBackground P B) (hR : 0 < R) (hL : R ≤ L)
    (hp : 0 < J) (he : J%2 = 0) (st : ∀ i, i ≤ J → Stage h χ (z i) A δ L D ε)
    (hC : ∀ i, i ≤ J → biased P B (fitted h (z i)) (pairing B χ) ≤ C*L)
    (r : ℕ) (hm : ∀ i, i < J → i%2 = r%2 →
      fitted h (z (i+1)) = flipTime (fitted h (z i))) :
    Trial P B h C R J (cycleMean P B h L J z) := by
  have hl := hR.trans_le hL
  have hr i hi := avg_rules hB.1 (st i hi).fit.src h hl
  refine ⟨pool_rules hp (fun i hi => hr i hi.le),?_,?_,?_,?_⟩
  · intro f v hf hv hb
    exact pool_dist hp fun i hi => avg_lip hB.1 (st i hi.le) (hC i hi.le)
      hf hv (fun x hx => hb x (by linarith))
  · intro f hf y
    exact pool_dist hp fun i hi =>
      (avg_slide hB.1 (st i hi.le).fit.src hf.toSource h hl y).trans
        (div_le_div_of_nonneg_left (by positivity) hR hL)
  · intro f hf
    apply pool_cancel hp he hr hf r
    intro i hi heq
    rw [hm i hi heq]
    exact ⟨avg_flip hB (st i hi.le).fit.src hf.toSource h hl,
      by simpa only [show flipTime (flipTime f) = f by ext;simp [flipTime]] using avg_flip hB (st i hi.le).fit.src (flip_src hf.toSource) h hl⟩
  · intro d q hq
    apply pool_le hp
    intro i hi
    have hu := (st i hi.le).fit
    rw [avg,div_le_iff₀ hl]
    exact (integral_mono (moving_int hB.1 hu.src (Source.seg 0 d) h L) (integrable_const q)
      (hq _ hu.src hu.lt)).trans_eq (by rw [integral_const,centers_mass hl,smul_eq_mul,mul_comm])

def steps (j : ℕ) := 2*(j+1)
def size (j : ℕ) : ℝ := j+5

def Fits (h g : ℝ → ℝ) (M R b : ℝ) (F G : (ℝ → ℝ) → ℝ) : Prop :=
  ∀ {f w v K l}, Window f K l → Probe h f w → Probe g f v →
    M*(∫ x, f x) ≤ 1/2 → l ≤ R/4 →
    |F w-G v| ≤ cost l K M (cushion h)*b*(1/R)

lemma trials_exist (hB : IsBackground P B) (hB' : IsBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g) (hle : g ≤ h) (hlaw : SameTiming P B h P' B' g)
    {M : ℝ} (hM : ∀ r, h r ≤ M) :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∀ j, ∃ F G,
      Trial P B h C (size j) (steps j) F ∧ Trial P' B' g C' (size j) (steps j) G ∧
      Fits h g M (size j) (C+C') F G := by
  obtain ⟨C,hp,hC⟩ := stage_mean hB.1 _ (cushion_ge hh)
  obtain ⟨C',hp',hC'⟩ := stage_mean hB'.1 _ (cushion_ge hh)
  refine ⟨C,C',hp,hp',fun j => ?_⟩
  have hR : 0 < size j := by unfold size;positivity
  have hJ : 0 < steps j := by unfold steps;omega
  have he : steps j%2 = 0 := by unfold steps;omega
  have ht : 1/size j ≤ 1/4 := one_div_le_one_div_of_le (by norm_num)
    (by unfold size;linarith [(Nat.cast_nonneg (α := ℝ) j)])
  obtain ⟨A,d,L,f,z,hl,hr⟩ := rounds_exist hh hg hle (by positivity) ht (steps j) (size j)
  refine ⟨_,_,cycle_trial hB hR hl hJ he hr.left (fun i hi => hC (hr.left i hi)) 1 ?_,
    cycle_trial hB' hR hl hJ he hr.right (fun i hi => hC' (hr.right i hi)) 0 ?_,?_⟩
  · intro i hi hi'
    simpa [go,show i%2 ≠ 0 by omega] using hr.mirror i hi
  · intro i hi hi'
    simpa [go,show i%2 = 0 by omega] using hr.mirror i hi
  intro f w v K l hf hw hv hs hl'
  exact pool_dist hJ fun i hi => avg_compare hB.1 hB'.1 hlaw (hr.left i hi.le)
    (hr.right i hi.le) (hC (hr.left i hi.le)) (hC' (hr.right i hi.le))
    hf hw hv hM (fun x => (hle x).trans (hM x)) hs (by linarith)

end Broad

namespace Broad

def along : Filter ℕ := (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)

instance : along.NeBot := by unfold along;infer_instance

lemma along_le : along ≤ atTop := Ultrafilter.of_le _

lemma scalar_lim {a : ℕ → ℝ} (ha : ∀ j, a j ∈ Set.Icc (0:ℝ) 1) :
    Tendsto a along (𝓝 (limUnder along a)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds'
    ((Ultrafilter.of (atTop : Filter ℕ)).map a)
    (Ultrafilter.mem_map.mpr (show ∀ᶠ j in along, a j ∈ Set.Icc (0:ℝ) 1 from
      Eventually.of_forall ha))
  rw [Ultrafilter.coe_map] at hx
  exact ⟨x,hx⟩

lemma grow_size : Tendsto size along atTop :=
  (tendsto_atTop_mono (f := fun j : ℕ => (j:ℝ)) (g := size)
    (fun j => by unfold size;linarith) tendsto_natCast_atTop_atTop).mono_left along_le

lemma grow_steps : Tendsto (fun j => (steps j:ℝ)) along atTop :=
  tendsto_atTop_mono (f := fun j : ℕ => (j:ℝ))
    (fun j => by exact_mod_cast (show j ≤ steps j by unfold steps;omega))
    (tendsto_natCast_atTop_atTop.mono_left along_le)

def outcome (F : ℕ → (ℝ → ℝ) → ℝ) (f : ℝ → ℝ) := limUnder along (fun j => F j f)

structure LimitLaw (F : (ℝ → ℝ) → ℝ) (C : ℝ) : Prop extends Rules F where
  pos : 0 < C
  lip : ∀ {f v}, Test f → Test v → |F f - F v| ≤ C*distance f v
  shift : ∀ {f}, Test f → ∀ y, F (slide f y) = F f
  flip : ∀ {f}, Test f → F (flipTime f) = F f

variable {F G : ℕ → (ℝ → ℝ) → ℝ} {f v : ℝ → ℝ} {C C' M b : ℝ}

lemma outcome_lim (hr : ∀ j, Rules (F j)) (hf : Test f) :
    Tendsto (fun j => F j f) along (𝓝 (outcome F f)) :=
  scalar_lim (fun j => (hr j).mem hf)

lemma outcome_rules (hr : ∀ j, Rules (F j)) : Rules (outcome F) := by
  have ht {f} (hf : Test f) := outcome_lim hr hf
  refine ⟨tendsto_nhds_unique (ht zero_test) (tendsto_const_nhds.congr' (Eventually.of_forall
    (fun j => (hr j).unit.symm))),?_,?_,?_,?_⟩
  · intro f hf
    exact isClosed_Icc.mem_of_tendsto (ht hf) (Eventually.of_forall fun j => (hr j).mem hf)
  · intro f v hf hv he
    exact le_of_tendsto_of_tendsto (ht hv) (ht hf) (Eventually.of_forall fun j =>
      (hr j).mono hf hv he)
  · intro f v a b hf hv ha hb hs
    exact le_of_tendsto_of_tendsto (ht (f := a • f + b • v) ((hf.scale ha).add (hv.scale hb)))
      (((ht hf).const_mul a).add ((ht hv).const_mul b))
      (Eventually.of_forall fun j => (hr j).blend hf hv ha hb hs)
  · intro f v w hf hv hw he
    exact le_of_tendsto_of_tendsto ((ht (f := f+w) (hf.add hw)).sub (ht (f := v+w) (hv.add hw)))
      ((ht hf).sub (ht hv)) (Eventually.of_forall fun j => (hr j).drop hf hv hw he)

lemma outcome_law (hc : 0 < C) (hr : ∀ j, Trial P B h C (size j) (steps j) (F j)) :
    LimitLaw (outcome F) (2*C) := by
  have hu j := (hr j).toRules
  have ht {f} (hf : Test f) := outcome_lim hu hf
  refine ⟨outcome_rules hu,by positivity,?_,?_,?_⟩
  · intro f v hf hv
    obtain ⟨R,hR⟩ := (hf.diff hv).support
    apply le_of_tendsto ((ht hf).sub (ht hv)).abs
    filter_upwards [grow_size.eventually (eventually_ge_atTop (2*R))] with j hj
    exact (hr j).lip hf hv (fun x hx => hR x (by linarith))
  · intro f hf y
    apply sub_eq_zero.mp
    apply abs_nonpos_iff.mp
    exact le_of_tendsto_of_tendsto ((ht (hf.slide y)).sub (ht hf)).abs
      (tendsto_const_nhds.div_atTop grow_size) (Eventually.of_forall fun j => (hr j).shift hf y)
  · intro f hf
    apply sub_eq_zero.mp
    apply abs_nonpos_iff.mp
    exact le_of_tendsto_of_tendsto ((ht hf.flip).sub (ht hf)).abs
      (tendsto_const_nhds.div_atTop grow_steps) (Eventually.of_forall fun j => (hr j).flip hf)

def Active (F : (ℝ → ℝ) → ℝ) := ∃ d : ℝ, 0 < d ∧ F (segment 0 d) < 1

lemma segment_window {d : ℝ} (hd : 0 < d) : Window (segment 0 d) 1 d :=
  ⟨segment_box _ _,one_pos,hd,fun _ hx => Set.indicator_of_notMem hx _⟩

lemma outcome_active [IsProbabilityMeasure P] (hB : IsBackground P B) (hp : Persistent P B)
    (hr : ∀ j, Trial P B h C (size j) (steps j) (F j)) : Active (outcome F) := by
  obtain ⟨d,q,hd,hq,hk⟩ := persist_ratio hB.1 hp (factor_pos h)
  exact ⟨d,hd,lt_of_le_of_lt (le_of_tendsto' (outcome_lim (fun j => (hr j).toRules)
    (segment_window hd).test) (fun j => (hr j).keep hk)) hq⟩

end Broad

namespace Broad

def Linked (h g : ℝ → ℝ) (M : ℝ) (F G : (ℝ → ℝ) → ℝ) : Prop :=
  ∀ {f w v}, Test f → Probe h f w → Probe g f v → M*(∫ x, f x) ≤ 1/2 → F w = G v

variable {f w v : ℝ → ℝ} {M : ℝ}

lemma Test.window (hf : Test f) : ∃ y K l, Window (Broad.slide f y) K l := by
  obtain ⟨K,hK⟩ := hf.box
  obtain ⟨R,hR⟩ := hf.support
  let y := |R|+1
  have hy : R < y := by unfold y;linarith [le_abs_self R]
  have hp : 0 < y := by unfold y;positivity
  have hb := Box_slide hK y
  refine ⟨y,K+1,2*y,⟨hb.meas,hb.nn,fun x => by linarith [hb.ub x]⟩,
    by linarith [hb.nn 0,hb.ub 0],by positivity,fun x hx => hR _ ?_⟩
  by_contra! hn
  exact hx ⟨by linarith [abs_le.mp hn],by linarith [abs_le.mp hn]⟩

lemma Probe.slide (hw : Probe h f w) (y : ℝ) : Probe h (slide f y) (slide w y) := by
  refine ⟨slide_source hw.toSource y,fun x => hw.le _,?_⟩
  ext x
  rw [action,slide_future]
  exact congrFun hw.eqn (x-y)

lemma Probe.test (hw : Probe h f w) (hf : Test f) : Test w := by
  obtain ⟨K,hK⟩ := hf.box
  obtain ⟨R,hR⟩ := hf.support
  exact ⟨hw.toSource,⟨K,hw.meas,hw.nn,fun x => (hw.le x).trans (hK.ub _)⟩,R,
    fun x hx => le_antisymm ((hw.le x).trans_eq (hR x hx)) (hw.nn _)⟩

lemma outcome_link {F G : ℕ → (ℝ → ℝ) → ℝ} {C C' b : ℝ}
    (hF : ∀ j, Rules (F j)) (hG : ∀ j, Rules (G j))
    (hf' : LimitLaw (outcome F) C) (hg' : LimitLaw (outcome G) C')
    (he : ∀ j, Fits h g M (size j) b (F j) (G j)) :
    Linked h g M (outcome F) (outcome G) := by
  intro f w v hf hw hv hs
  obtain ⟨y,K,l,hf1⟩ := hf.window
  rw [← hf'.shift (hw.test hf) y,← hg'.shift (hv.test hf) y]
  have ht := ((outcome_lim hF ((hw.test hf).slide y)).sub
    (outcome_lim hG ((hv.test hf).slide y))).abs
  have hl := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop grow_size).const_mul
    (cost l K M (cushion h)*b)
  rw [mul_zero] at hl
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply le_of_tendsto_of_tendsto ht hl
  filter_upwards [grow_size.eventually (eventually_ge_atTop (4*l))] with j hj
  exact he j hf1 (hw.slide y) (hv.slide y) (by rw [slide_total];exact hs) (by linarith)

lemma limit_pair [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hB : IsBackground P B) (hB' : IsBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g) (hle : g ≤ h) (hlaw : SameTiming P B h P' B' g)
    (hM : ∀ r, h r ≤ M) (hp : Persistent P B ∨ Persistent P' B') :
    ∃ C C' F G, LimitLaw F C ∧ LimitLaw G C' ∧ Linked h g M F G ∧ (Active F ∨ Active G) := by
  obtain ⟨C,C',hc,hc',ha⟩ := trials_exist hB hB' hh hg hle hlaw hM
  choose F G ht using ha
  have h1 j := (ht j).1
  have h2 j := (ht j).2.1
  have hf := outcome_law hc h1
  have hg' := outcome_law hc' h2
  refine ⟨_,_,_,_,hf,hg',outcome_link (fun j => (h1 j).toRules)
    (fun j => (h2 j).toRules) hf hg' (fun j => (ht j).2.2),?_⟩
  exact hp.imp (fun p => outcome_active hB p h1) (fun p => outcome_active hB' p h2)

end Broad

namespace Broad
open PastMap
variable {f v w g : ℝ → ℝ} {a b c d r R δ ε q C : ℝ}

def mass (f : ℝ → ℝ) := ∫ x, f x

def convolution (f v : ℝ → ℝ) (x : ℝ) := ∫ y, f y * v (x-y)

lemma Test.restrict (hf : Test f) {s : Set ℝ} (hs : MeasurableSet s) :
    Test (s.indicator f) := by
  obtain ⟨K,hK⟩ := hf.box
  obtain ⟨R,hR⟩ := hf.support
  have hm := hf.meas.indicator hs
  have hn := Set.indicator_nonneg (s := s) (fun x _ => hf.nn x)
  have hl (x) : s.indicator f x ≤ f x := Set.indicator_le_self'
    (fun _ _ => hf.nn _) x
  exact ⟨⟨hm,hn,hf.int.indicator hs⟩,⟨K,hm,hn,fun x => (hl x).trans (hK.ub _)⟩,
    R,fun x hx => le_antisymm ((hl x).trans_eq (hR _ hx)) (hn x)⟩

lemma Test.mass_nn (hf : Test f) : 0 ≤ mass f := integral_nonneg hf.nn

lemma conv_int (hf : Test f) (hv : Test v) (x : ℝ) :
    Integrable (fun y => f y * v (x-y)) volume := by
  obtain ⟨K,hK⟩ := hv.box
  exact hf.int.mul_bdd (c := K)
    (hv.meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs,abs_of_nonneg (hv.nn _)];exact hK.ub _)

lemma conv_comm (f v : ℝ → ℝ) : convolution f v = convolution v f := by
  ext x
  unfold convolution
  rw [← integral_add_left_eq_self (fun y => v y * f (x-y)) x,
    ← integral_neg_eq_self (fun y => v (x+y) * f (x-(x+y)))]
  simp [sub_eq_add_neg,mul_comm]

lemma conv_test (hf : Test f) (hv : Test v) :
    Test (convolution f v) ∧ mass (convolution f v) = mass f * mass v := by
  have hm : Measurable (fun p : ℝ × ℝ => f p.1 * v (p.2-p.1)) :=
    (hf.meas.comp measurable_fst).mul (hv.meas.comp (measurable_snd.sub measurable_fst))
  have hn (y x) : 0 ≤ f y * v (x-y) := mul_nonneg (hf.nn _) (hv.nn _)
  have he (y) : (∫ x, f y * v (x-y)) = f y * mass v := by
    rw [integral_const_mul]; exact congrArg _ (slide_total v y)
  have hi : Integrable (fun y => ∫ x, f y * v (x-y)) volume := by
    simp_rw [he];exact hf.int.mul_const _
  obtain ⟨h1,h2⟩ := nn_swap (F := fun y x => f y * v (x-y)) hm hn
    (ae_of_all _ fun y => (slide_source hv.toSource y).int.const_mul _) hi
  have hs : Source (convolution f v) :=
    ⟨hm.stronglyMeasurable.integral_prod_left'.measurable,fun x => integral_nonneg
      (fun y => hn y x),h1⟩
  obtain ⟨K,hK⟩ := hv.box
  obtain ⟨R,hR⟩ := hf.support
  obtain ⟨S,hS⟩ := hv.support
  refine ⟨⟨hs,⟨mass f*K,hs.meas,hs.nn,fun x => ?_⟩,R+S,fun x hx => ?_⟩,?_⟩
  · exact (integral_mono (conv_int hf hv x) (hf.int.mul_const K)
      (fun y => mul_le_mul_of_nonneg_left (hK.ub _) (hf.nn _))).trans_eq (integral_mul_const _ _)
  · have h3 (y) : f y * v (x-y) = 0 := by
      rcases lt_or_ge R |y| with hy|hy
      · rw [hR _ hy,zero_mul]
      have h4 : S < |x-y| := by linarith [abs_sub_abs_le_abs_sub x y]
      rw [hS _ h4,mul_zero]
    simp [convolution,h3]
  · simp_rw [he,integral_mul_const] at h2
    exact h2

lemma slide_near (hf : Test f) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, |x| ≤ δ → distance (slide f x) f ≤ ε := by
  have ht : Tendsto (fun x => distance (slide f x) f) (𝓝 0) (𝓝 0) := by
    rw [tendsto_iff_seq_tendsto]
    intro s hs
    have h1 := translation_l1 hf.int (show Tendsto (fun n => -s n) atTop (𝓝 0) by
      simpa using hs.neg)
    simpa [distance,diff,slide,Function.comp_def,sub_eq_add_neg,add_comm] using h1
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (ht.eventually (gt_mem_nhds he))
  exact ⟨δ/2,half_pos hδ,fun x hx => (show distance (slide f x) f < ε from
    hd (by rw [Metric.mem_ball,Real.dist_eq,sub_zero];linarith)).le⟩

end Broad

namespace Broad

variable {f v w g : ℝ → ℝ} {a b c d r R δ ε q C : ℝ}

lemma conv_near (hf : Test f) (hv : Test v) (hw : Test w)
    (hm : mass f = 1) (he : ∀ y, 0 < f y → distance (slide v y) w ≤ ε) :
    distance (convolution f v) w ≤ ε := by
  let H := fun y x => f y * diff (slide v y) w x
  have h1 : Measurable (Function.uncurry H) :=
    (hf.meas.comp measurable_fst).mul
      (((hv.meas.comp (measurable_snd.sub measurable_fst)).sub
       (hw.meas.comp measurable_snd)).abs)
  have hn (y x) : 0 ≤ H y x := mul_nonneg (hf.nn _) (abs_nonneg _)
  have h2 (y) : (∫ x, H y x) ≤ f y*ε := by
    unfold H; rw [integral_const_mul]
    rcases (hf.nn y).eq_or_lt with h|h
    · rw [← h,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (he _ h) h.le
  have h3 := (hf.int.mul_const ε).mono_nonneg
    h1.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (ae_of_all _ fun y => integral_nonneg (hn y)) (ae_of_all _ h2)
  obtain ⟨hi,h4⟩ := nn_swap h1 hn
    (ae_of_all _ fun y => ((hv.slide y).diff hw).int.const_mul _) h3
  apply (integral_mono (((conv_test hf hv).1.diff hw).int) hi _).trans
  · rw [h4]
    exact (integral_mono h3 (hf.int.mul_const ε) h2).trans_eq (by
      rw [integral_mul_const,show (∫ x, f x) = 1 from hm,one_mul])
  intro x
  have h5 : w x = ∫ y, f y*w x := by
    rw [integral_mul_const,show (∫ x, f x) = 1 from hm,one_mul]
  change |convolution f v x-w x| ≤ _
  rw [convolution,h5,← integral_sub (conv_int hf hv x) (hf.int.mul_const _),← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  filter_upwards with y
  rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hf.nn _)]
  rfl

lemma slide_dist (f : ℝ → ℝ) (x y : ℝ) :
    distance (slide f x) (slide f y) = distance (slide f (x-y)) f := by
  unfold distance
  rw [← integral_add_right_eq_self (diff (slide f x) (slide f y)) y]
  simp [diff,slide,show ∀ z : ℝ, z+y-x = z-(x-y) by intro;ring]

lemma distance_add (f v w : ℝ → ℝ) :
    distance (f+w) (v+w) = distance f v := by simp [distance,diff]

lemma distance_symm (f v : ℝ → ℝ) : distance f v = distance v f := by
  unfold distance diff
  exact integral_congr_ae (ae_of_all _ fun _ => abs_sub_comm _ _)

lemma Test.point (hf : Test f) (hm : mass f = 1) : ∃ x, 0 < f x := by
  by_contra! hn
  have : f = 0 := funext fun x => le_antisymm (hn x) (hf.nn x)
  simp [this,mass] at hm

lemma conv_add (hf : Test f) (hg : Test g) (hv : Test v) :
    convolution (f+g) v = convolution f v + convolution g v := by
  ext x
  simp only [convolution,Pi.add_apply,add_mul,integral_add (conv_int hf hv x) (conv_int hg hv x)]

lemma conv_smul (c : ℝ) (f v : ℝ → ℝ) : convolution (c • f) v = c • convolution f v := by
  ext x; simp [convolution,mul_assoc,integral_const_mul]

lemma conv_zero (hf : Test f) (hz : mass f = 0) (v : ℝ → ℝ) : convolution f v = 0 := by
  have he := (integral_eq_zero_iff_of_nonneg hf.nn hf.int).mp hz
  ext x
  exact integral_eq_zero_of_ae (he.mono fun y h => by simp [h])

end Broad

namespace Broad

variable {F : (ℝ → ℝ) → ℝ} {f v w g : ℝ → ℝ} {a b c d r R δ ε q C : ℝ}

def normalize (f : ℝ → ℝ) := (mass f)⁻¹ • f

lemma Test.normed (hf : Test f) : Test (normalize f) :=
  hf.scale (inv_nonneg.mpr hf.mass_nn)

lemma norm_mass (ha : 0 < mass f) : mass (normalize f) = 1 := by
  simp only [mass,normalize,Pi.smul_apply,smul_eq_mul,integral_const_mul]
  exact inv_mul_cancel₀ ha.ne'

lemma Test.norm_pos (hf : Test f) {x : ℝ} (hx : 0 < normalize f x) : 0 < f x := by
  by_contra! h
  exact hx.not_ge (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hf.mass_nn) h)

lemma LimitLaw.divide (hF : LimitLaw F C) (hf : Test f) (hg : Test g) (hv : Test v) (hw : Test w)
    (h1 : 0 < mass f → F (convolution (normalize f) v+w) ≤ q)
    (h2 : 0 < mass g → F (convolution (normalize g) v+w) ≤ q)
    (hp : 0 < mass (f+g)) : F (convolution (normalize (f+g)) v+w) ≤ q := by
  have he : mass (f+g) = mass f + mass g := integral_add' hf.int hg.int
  rcases hf.mass_nn.eq_or_lt with hz|ha
  · rw [normalize,conv_smul,conv_add hf hg hv,conv_zero hf hz.symm,zero_add,he,← hz,
      zero_add,← conv_smul]
    exact h2 (by linarith)
  rcases hg.mass_nn.eq_or_lt with hz|hb
  · rw [normalize,conv_smul,conv_add hf hg hv,conv_zero hg hz.symm,add_zero,he,← hz,
      add_zero,← conv_smul]
    exact h1 (by linarith)
  let c := (mass (f+g))⁻¹
  have hc := inv_pos.mpr hp
  have hs : c*mass f+c*mass g = 1 := by rw [← mul_add,← he]; exact inv_mul_cancel₀ hp.ne'
  have hl : convolution (normalize (f+g)) v+w =
      (c*mass f) • (convolution (normalize f) v+w) +
      (c*mass g) • (convolution (normalize g) v+w) := by
    rw [normalize,conv_smul,conv_add hf hg hv,normalize,normalize,conv_smul,conv_smul,
      smul_add (c*mass f),smul_add (c*mass g),smul_smul,smul_smul,
      mul_inv_cancel_right₀ ha.ne',mul_inv_cancel_right₀ hb.ne',smul_add]
    have hq : (c*mass f) • w + (c*mass g) • w = w := by rw [← add_smul,hs,one_smul]
    change c • _ + c • _ + w = _
    nth_rw 1 [← hq]
    abel
  have h3 : 0 ≤ c*mass f := mul_nonneg hc.le ha.le
  have h4 : 0 ≤ c*mass g := mul_nonneg hc.le hb.le
  rw [hl]
  apply (hF.blend (f := convolution (normalize f) v+w) (v := convolution (normalize g) v+w)
    ((conv_test hf.normed hv).1.add hw) ((conv_test hg.normed hv).1.add hw) h3 h4 hs).trans
  exact (add_le_add (mul_le_mul_of_nonneg_left (h1 ha) h3) (mul_le_mul_of_nonneg_left (h2 hb) h4)
    ).trans_eq (by rw [← add_mul,hs,one_mul])

end Broad

namespace Broad
open PastMap Signed
variable {F G : (ℝ → ℝ) → ℝ} {f v w φ : ℝ → ℝ} {a b c d r R δ ε q C D M e u t : ℝ}

lemma Test.sum (hf : Test f) (hv : Test v) : Test (f+v) := hf.add hv
lemma Test.mul (hf : Test f) (ha : 0 ≤ a) : Test (a • f) := hf.scale ha

lemma LimitLaw.partition (hF : LimitLaw F C) (hv : Test v) (hw : Test w)
    (he : 0 < ε) (hn : ∀ x, |x| ≤ δ → distance (slide v x) v ≤ ε)
    (n : ℕ) (hf : Test f) (hp : 0 < mass f) (s : ℝ)
    (hb : ∀ x, 0 < f x → s ≤ x ∧ x ≤ s+(n:ℝ)*δ)
    (hq : ∀ x, 0 < f x → F (slide v x+w) ≤ q) :
    F (convolution (normalize f) v+w) ≤ q+C*ε := by
  induction n generalizing s f with
  | zero =>
    obtain ⟨x,hx⟩ := hf.normed.point (norm_mass hp)
    have h1 := hb x (hf.norm_pos hx)
    have h2 := conv_near hf.normed hv (hv.slide x) (norm_mass hp) (ε := ε) (by
      intro y hy
      rw [slide_dist,show y-x = 0 by push_cast at *;linarith [hb y (hf.norm_pos hy)]]
      simp [distance,diff,slide,he.le])
    have h3 := (abs_le.mp (hF.lip ((conv_test hf.normed hv).1.sum hw)
      ((hv.slide x).sum hw))).2
    rw [distance_add] at h3
    linarith [hq x (hf.norm_pos hx),mul_le_mul_of_nonneg_left h2 hF.pos.le]
  | succ n ih =>
    let S := Set.Iic (s+δ)
    let l := S.indicator f
    let g := Sᶜ.indicator f
    have hl : Test l := hf.restrict measurableSet_Iic
    have hg : Test g := hf.restrict measurableSet_Iic.compl
    have heq : l+g = f := by ext x; by_cases hx : x ∈ S <;> simp [l,g,hx]
    have hl' (x) (hx : 0 < l x) : x ≤ s+δ ∧ 0 < f x := by
      by_cases h : x ∈ S
      · exact ⟨h,by simpa [l,h] using hx⟩
      simp [l,h] at hx
    have hg' (x) (hx : 0 < g x) : s+δ ≤ x ∧ 0 < f x := by
      by_cases h : x ∈ S
      · simp [g,h] at hx
      exact ⟨le_of_not_ge h,by simpa [g,h] using hx⟩
    rw [← heq] at hp ⊢
    apply hF.divide hl hg hv hw _ _ hp
    · intro hpos
      obtain ⟨x,hx⟩ := hl.normed.point (norm_mass hpos)
      have h1 := hl' x (hl.norm_pos hx)
      have h2 := conv_near hl.normed hv (hv.slide x) (norm_mass hpos) (ε := ε) (by
        intro y hy
        rw [slide_dist]
        have h3 := hl' y (hl.norm_pos hy)
        apply hn
        rw [abs_le]
        constructor <;> linarith [(hb x h1.2).1,(hb y h3.2).1])
      have h3 := (abs_le.mp (hF.lip ((conv_test hl.normed hv).1.sum hw)
        ((hv.slide x).sum hw))).2
      rw [distance_add] at h3
      linarith [hq x h1.2,mul_le_mul_of_nonneg_left h2 hF.pos.le]
    · intro hpos
      refine ih hg hpos (s+δ) (fun x hx => ⟨(hg' x hx).1,?_⟩)
        (fun x hx => hq x (hg' x hx).2)
      have h := (hb x (hg' x hx).2).2
      push_cast at h
      linarith

lemma LimitLaw.jensen (hF : LimitLaw F C) (hf : Test f) (hv : Test v) (hw : Test w)
    (hm : mass f = 1) (hq : ∀ x, 0 < f x → F (slide v x+w) ≤ q) :
    F (convolution f v+w) ≤ q := by
  by_contra! h
  obtain ⟨ε,hε,h1⟩ := exists_between (div_pos (sub_pos.mpr h) hF.pos)
  obtain ⟨δ,hδ,hn⟩ := slide_near hv hε
  obtain ⟨R,hR⟩ := hf.support
  obtain ⟨n,hn'⟩ := exists_nat_gt (2*R/δ)
  have h2 := hF.partition hv hw hε hn n hf (by rw [hm];norm_num) (-R) (by
    intro x hx
    have hx' := abs_le.mp (le_of_not_gt fun ht => hx.ne' (hR x ht))
    exact ⟨hx'.1,by linarith [(div_lt_iff₀ hδ).mp hn']⟩) hq
  simp only [normalize,hm,inv_one,one_smul] at h2
  linarith [(lt_div_iff₀ hF.pos).mp h1]

end Broad

namespace Broad
open PastMap Signed
variable {F G : (ℝ → ℝ) → ℝ} {f v w φ : ℝ → ℝ} {a b c d r R δ ε q C D M e u t : ℝ}

lemma mass_mul (a : ℝ) (f : ℝ → ℝ) : mass (a • f) = a * mass f :=
  integral_const_mul _ _

lemma mass_sum (hf : Test f) (hv : Test v) : mass (f+v) = mass f + mass v :=
  integral_add' hf.int hv.int

lemma distance_mul (hf : Test f) (a b : ℝ) :
    distance (a • f) (b • f) = |a-b| * mass f := by
  unfold distance diff mass
  simp only [Pi.smul_apply,smul_eq_mul,← sub_mul,abs_mul,abs_of_nonneg (hf.nn _),integral_const_mul]

lemma width_pos (n) : 0 < width n := by unfold width;positivity
lemma width_lim : Tendsto width along (𝓝 0) :=
  (show Tendsto width atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat).mono_left along_le

def rho (n : ℕ) := (width n)⁻¹ • segment 0 (width n)

structure Pin (p : ℕ → ℝ → ℝ) : Prop where
  test : ∀ n, Test (p n)
  unit : ∀ n, mass (p n) = 1
  small : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in along, ∀ x, 0 < p n x → |x| ≤ δ

lemma rho_in {n : ℕ} {x : ℝ} (hx : x ∈ Set.Ioc 0 (width n)) :
    rho n x = (width n)⁻¹ := by simp [rho,segment,hx]
lemma rho_off {n : ℕ} {x : ℝ} (hx : x ∉ Set.Ioc 0 (width n)) :
    rho n x = 0 := by simp [rho,segment,hx]

lemma rho_pin : Pin rho := by
  refine ⟨fun n => (segment_window (width_pos n)).test.mul (inv_pos.mpr (width_pos n)).le,
    fun n => ?_,fun δ hd => ?_⟩
  · rw [rho,mass_mul,show mass (segment 0 (width n)) = width n from segment_total (width_pos n).le]
    exact inv_mul_cancel₀ (width_pos n).ne'
  filter_upwards [width_lim.eventually (gt_mem_nhds hd)] with n hn
  intro x hx
  have hs : x ∈ Set.Ioc 0 (width n) := by_contra fun h => hx.ne' (rho_off h)
  rw [abs_of_pos hs.1]
  exact hs.2.trans hn.le

variable {p k : ℕ → ℝ → ℝ}

def focused (F : (ℝ → ℝ) → ℝ) (p : ℕ → ℝ → ℝ) (a : ℝ) (w : ℝ → ℝ) :=
  limUnder along (fun n => F (a • p n+w))

abbrev spot (F : (ℝ → ℝ) → ℝ) := focused F rho

lemma LimitLaw.focus_lim (hF : LimitLaw F C) (hp : Pin p) (ha : 0 ≤ a) (hw : Test w) :
    Tendsto (fun n => F (a • p n+w)) along (𝓝 (focused F p a w)) :=
  scalar_lim (fun n => hF.mem (((hp.test n).mul ha).sum hw))

lemma LimitLaw.smooth (hF : LimitLaw F C) (hp : Pin p) (ha : 0 ≤ a) (hw : Test w)
    (hf : Test f) (hm : mass f = 1)
    (he : ∀ x, 0 < f x → distance (slide w (-x)) w ≤ ε) :
    F (a • f+w) ≤ focused F p a w + C*ε := by
  have ht : Tendsto (fun n => F (convolution (p n) (a • f)+w)) along (𝓝 (F (a • f+w))) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨r,hr,h1⟩ := exists_between (div_pos hη hF.pos)
    obtain ⟨δ,hδ,h2⟩ := slide_near (hf.mul ha) hr
    filter_upwards [hp.small δ hδ] with n hn
    rw [Real.dist_eq]
    apply (hF.lip ((conv_test (hp.test n) (hf.mul ha)).1.sum hw) ((hf.mul ha).sum hw)).trans_lt
    rw [distance_add]
    exact (mul_le_mul_of_nonneg_left (conv_near (hp.test n) (hf.mul ha) (hf.mul ha)
      (hp.unit n) (fun x hx => h2 x (hn x hx))) hF.pos.le).trans_lt ((lt_div_iff₀' hF.pos).mp h1)
  apply le_of_tendsto_of_tendsto ht ((hF.focus_lim hp ha hw).add_const _)
  filter_upwards with n
  rw [conv_comm,conv_smul,conv_comm,← conv_smul,conv_comm]
  apply hF.jensen hf ((hp.test n).mul ha) hw hm
  intro x hx
  rw [← hF.shift ((((hp.test n).mul ha).slide x).sum hw) (-x),
    show slide (slide (a • p n) x+w) (-x) = slide w (-x) + a • p n by
      ext; simp [slide,add_comm], add_comm (a • p n) w]
  have h := (abs_le.mp (hF.lip ((hw.slide (-x)).sum ((hp.test n).mul ha))
    (hw.sum ((hp.test n).mul ha)))).2
  rw [distance_add] at h
  linarith [mul_le_mul_of_nonneg_left (he x hx) hF.pos.le]

lemma LimitLaw.focus_le (hF : LimitLaw F C) (hp : Pin p) (hk : Pin k)
    (ha : 0 ≤ a) (hw : Test w) : focused F k a w ≤ focused F p a w := by
  by_contra! h
  obtain ⟨ε,he,h1⟩ := exists_between (div_pos (sub_pos.mpr h) hF.pos)
  obtain ⟨δ,hδ,hn⟩ := slide_near hw he
  have h2 := le_of_tendsto (hF.focus_lim hk ha hw)
    (show ∀ᶠ n in along, F (a • k n+w) ≤ focused F p a w+C*ε by
      filter_upwards [hk.small δ hδ] with n hn'
      exact hF.smooth hp ha hw (hk.test n) (hk.unit n) (fun x hx =>
        hn _ (by rw [abs_neg];exact hn' _ hx)))
  linarith [(lt_div_iff₀ hF.pos).mp h1]

lemma LimitLaw.pin_lim (hF : LimitLaw F C) (hp : Pin p) (ha : 0 ≤ a) (hw : Test w) :
    Tendsto (fun n => F (a • p n+w)) along (𝓝 (spot F a w)) := by
  rw [show spot F a w = focused F p a w from
    le_antisymm (hF.focus_le hp rho_pin ha hw) (hF.focus_le rho_pin hp ha hw)]
  exact hF.focus_lim hp ha hw

end Broad

namespace Broad
open PastMap Signed
variable {F G : (ℝ → ℝ) → ℝ} {f v w φ : ℝ → ℝ} {a b c d r R δ ε q C D M e u t : ℝ}

lemma Test.order (hf : Test f) (hab : a ≤ b) : a • f ≤ b • f :=
  fun x => mul_le_mul_of_nonneg_right hab (hf.nn x)

lemma LimitLaw.spot_lim (hF : LimitLaw F C) (ha : 0 ≤ a) (hw : Test w) :
    Tendsto (fun n => F (a • rho n+w)) along (𝓝 (spot F a w)) :=
  hF.pin_lim rho_pin ha hw

lemma LimitLaw.shrink (hF : LimitLaw F C) {p : ℕ → ℝ → ℝ}
    (hp : ∀ n, Test (p n)) (hw : Test w)
    (ho : ∀ᶠ n in along, ∀ x, 0 < p n x → |x| ≤ width n)
    (ht : Tendsto (fun n => mass (p n)) along (𝓝 a)) :
    Tendsto (fun n => F (p n+w)) along (𝓝 (spot F a w)) := by
  have ha := ge_of_tendsto' ht (fun n => (hp n).mass_nn)
  let k := fun n => if mass (p n) = 0 then rho n else normalize (p n)
  have hk : Pin k := by
    constructor
    · intro n; unfold k;split
      · exact rho_pin.test n
      exact (hp n).normed
    · intro n;unfold k;split
      · exact rho_pin.unit n
      next h => exact norm_mass (lt_of_le_of_ne (hp n).mass_nn (Ne.symm h))
    intro δ hd
    filter_upwards [ho,width_lim.eventually (gt_mem_nhds hd),rho_pin.small δ hd] with n hn h1 h2
    unfold k;split
    · exact h2
    exact fun x hx => (hn _ ((hp n).norm_pos hx)).trans h1.le
  have h1 (n) : distance (p n) (a • k n) = |mass (p n)-a| := by
    unfold k; split
    next h =>
      have hz := (integral_eq_zero_iff_of_nonneg (hp n).nn (hp n).int).mp h
      rw [h,← mul_one |0-a|,← rho_pin.unit n,← distance_mul (rho_pin.test n)]
      unfold distance
      apply integral_congr_ae
      filter_upwards [hz] with x hx
      simp [diff,hx]
    next h =>
      have he : mass (p n) • normalize (p n) = p n := by
        rw [normalize,smul_smul,mul_inv_cancel₀ h,one_smul]
      exact (congrArg (fun v => distance v (a • normalize (p n))) he.symm).trans
        ((distance_mul (hp n).normed _ _).trans (by
          rw [norm_mass (lt_of_le_of_ne (hp n).mass_nn (Ne.symm h)),mul_one]))
  have h2 : Tendsto (fun n => F (p n+w)-F (a • k n+w)) along (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have h3 := ((ht.sub_const a).abs.const_mul C)
    simp only [sub_self,abs_zero,mul_zero] at h3
    apply squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) _ h3
    filter_upwards with n
    have h := hF.lip ((hp n).sum hw) (((hk.test n).mul ha).sum hw)
    rwa [distance_add,h1] at h
  simpa using h2.add (hF.pin_lim hk ha hw)

lemma LimitLaw.spot_flip (hF : LimitLaw F C) (ha : 0 ≤ a) (hw : Test w) :
    spot F a (flipTime w) = spot F a w := by
  have hp : Pin (fun n => flipTime (rho n)) := by
    refine ⟨fun n => (rho_pin.test n).flip,fun n => ?_,fun δ hd => ?_⟩
    · exact (integral_neg_eq_self (rho n) volume).trans (rho_pin.unit n)
    filter_upwards [rho_pin.small δ hd] with n hn x hx
    simpa using hn (-x) hx
  apply tendsto_nhds_unique (hF.pin_lim hp ha hw.flip)
  exact (hF.spot_lim ha hw).congr (fun n => (hF.flip (((rho_pin.test n).mul ha).sum hw)).symm)

lemma LimitLaw.spot_mono (hF : LimitLaw F C) (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : Test f) (hv : Test v) (hle : f ≤ v) :
    spot F b v ≤ spot F a f :=
  le_of_tendsto_of_tendsto (hF.spot_lim (ha.trans hab) hv) (hF.spot_lim ha hf)
    (Eventually.of_forall fun n => hF.mono (((rho_pin.test n).mul ha).sum hf)
      (((rho_pin.test n).mul (ha.trans hab)).sum hv)
      (add_le_add ((rho_pin.test n).order hab) hle))

lemma LimitLaw.spot_drop (hF : LimitLaw F C) (ha : 0 ≤ a) (hab : a ≤ b) (hw : Test w) :
    spot F a w - spot F b w ≤ spot F a 0 - spot F b 0 := by
  have hb := ha.trans hab
  apply le_of_tendsto_of_tendsto ((hF.spot_lim ha hw).sub (hF.spot_lim hb hw))
    ((hF.spot_lim ha zero_test).sub (hF.spot_lim hb zero_test))
  filter_upwards with n
  simp only [add_zero]
  exact hF.drop ((rho_pin.test n).mul ha) ((rho_pin.test n).mul hb) hw ((rho_pin.test n).order hab)

lemma LimitLaw.cap (hF : LimitLaw F C) (hf : Test f) : F f ≤ spot F (mass f) 0 := by
  rcases hf.mass_nn.eq_or_lt with h|h
  · rw [← h,show spot F 0 0 = 1 by
      simpa [spot,focused,hF.unit] using (show limUnder along (fun _ => (1:ℝ)) = 1 from
        tendsto_nhds_unique (scalar_lim (a := fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩))
          tendsto_const_nhds)]
    exact (hF.mem hf).2
  have h1 := hF.smooth rho_pin h.le zero_test hf.normed (norm_mass h)
    (ε := 0) (fun x _ => by simp [distance,diff,slide])
  rwa [normalize,smul_smul,mul_inv_cancel₀ h.ne',one_smul,add_zero,mul_zero,add_zero] at h1

lemma LimitLaw.spot_cap (hF : LimitLaw F C) (ha : 0 ≤ a) (hw : Test w) :
    spot F a w ≤ spot F (a+mass w) 0 := by
  apply le_of_tendsto' (hF.spot_lim ha hw)
  intro n
  have h := hF.cap (((rho_pin.test n).mul ha).sum hw)
  rwa [mass_sum ((rho_pin.test n).mul ha) hw,mass_mul,rho_pin.unit,mul_one] at h

end Broad

namespace Broad
open PastMap Signed
variable {F G : (ℝ → ℝ) → ℝ} {f v w φ : ℝ → ℝ} {a b c d r R δ ε q C D M e u t : ℝ}

def ker (h : ℝ → ℝ) (x : ℝ) := factor h * h x

lemma ker_curve (hh : IsCurve h) : IsCurve (ker h) := by
  have hp := (factor_pos h).le
  obtain ⟨M,hM⟩ := hh.2.2.2.1
  refine ⟨measurable_const.mul hh.1,fun x => mul_nonneg hp (hh.nn _),
    fun x hx => by rw [ker,hh.2.2.1 _ hx,mul_zero],
    ⟨M,fun x => (mul_le_of_le_one_left (hh.nn _) (factor_le hh)).trans (hM x)⟩,
    continuousOn_const.mul hh.2.2.2.2.1,hh.int.const_mul _,?_⟩
  rw [scaled_area (g := ker h) (h := h) (factor h) (fun _ _ => rfl)]
  exact (mul_le_of_le_one_left hh.area_nn (factor_le hh)).trans_lt hh.subcrit

lemma ker_future (h f : ℝ → ℝ) (x : ℝ) : future (ker h) f x = factor h * future h f x := by
  simp only [future,ker,mul_assoc,integral_const_mul]

structure Frame (h : ℝ → ℝ) (M e : ℝ) : Prop where
  curve : IsCurve h
  bound : ∀ x, h x ≤ M
  pos : 0 < e
  lim : Tendsto (ker h) (𝓝[>] 0) (𝓝 e)

lemma Frame.ub (hh : Frame h M e) (x) : ker h x ≤ M :=
  (mul_le_of_le_one_left (hh.curve.nn _) (factor_le hh.curve)).trans (hh.bound x)

lemma Frame.nn (hh : Frame h M e) : 0 ≤ M := (hh.curve.nn 0).trans (hh.bound _)

lemma Test.mass_mono (hf : Test f) (hv : Test v) (hle : f ≤ v) :
    mass f ≤ mass v := integral_mono hf.int hv.int hle

lemma Test.between (hf : Test f) (hh : IsCurve h) {x : ℝ}
    (he : ∀ y, 0 < f y → a ≤ h (y-x) ∧ h (y-x) ≤ b) :
    a * mass f ≤ future h f x ∧ future h f x ≤ b * mass f := by
  obtain ⟨_,hK⟩ := hf.box
  exact pulse_integral_bounds hh hK hf.int he

lemma Test.before (hf : Test f) (hh : IsCurve h) {x : ℝ}
    (he : ∀ y, 0 < f y → y ≤ x) : future h f x = 0 := by
  have h1 := hf.between hh (a := 0) (b := 0) (x := x) (fun y hy => by
    rw [hh.2.2.1 _ (sub_nonpos.mpr (he y hy))];exact ⟨le_rfl,le_rfl⟩)
  simpa [le_antisymm_iff.symm] using And.symm h1

lemma Test.response (hf : Test f) (hv : Test v) (hh : IsCurve h) :
    Test (action h f v) ∧ action h f v ≤ f := by
  obtain ⟨K,hK⟩ := hf.box
  obtain ⟨J,hJ⟩ := hv.box
  obtain ⟨R,hR⟩ := hf.support
  obtain ⟨hb,hle⟩ := action_range hh
    (show Box (max K J) f from ⟨hf.meas,hf.nn,fun x => (hK.ub x).trans (le_max_left _ _)⟩)
    (show Box (max K J) v from ⟨hv.meas,hv.nn,fun x => (hJ.ub x).trans (le_max_right _ _)⟩)
  exact ⟨⟨Source.bound hb (hf.int.mono_nonneg hb.meas.aestronglyMeasurable (ae_of_all _ hb.nn)
    (ae_of_all _ hle)),⟨_,hb⟩,R,fun x hx => by rw [action,hR x hx,zero_mul]⟩,hle⟩

structure Run (h : ℝ → ℝ) (u : ℝ) (w : ℝ → ℝ) (p q : ℕ → ℝ → ℝ) : Prop where
  nn : 0 ≤ u
  side : Test w
  left : ∀ n, Test (p n)
  right : ∀ n, Test (q n)
  le : ∀ n, p n ≤ u • rho n
  sub : ∀ n, q n ≤ w
  eqL : ∀ n x, p n x = u * rho n x * Real.exp (-(future (ker h) (p n) x + future (ker h) (q n) x))
  eqR : ∀ n x, q n x = w x * Real.exp (-(future (ker h) (p n) x + future (ker h) (q n) x))

lemma Frame.run (hh : Frame h M e) (hu : 0 ≤ u) (hw : Test w)
    (hs : M*(u+mass w) ≤ 1/2) :
    ∃ p q, Run h u w p q ∧ ∀ n, Probe h (u • rho n+w) (p n+q n) := by
  have hf n := ((rho_pin.test n).mul hu).sum hw
  have h1 (n) : ∃ v, Probe h (u • rho n+w) v := by
    obtain ⟨_,hK⟩ := (hf n).box
    apply probe_exists hh.curve hh.bound hK (hf n).int
    change M*mass _ < 1
    rw [mass_sum ((rho_pin.test n).mul hu) hw,mass_mul,rho_pin.unit,mul_one]
    linarith
  choose v hv using h1
  let p n := action h (u • rho n) (v n)
  let q n := action h w (v n)
  have hp n := ((rho_pin.test n).mul hu).response ((hv n).test (hf n)) hh.curve
  have hq n := hw.response ((hv n).test (hf n)) hh.curve
  have he (n) : p n + q n = v n := by
    refine Eq.trans ?_ (hv n).eqn.symm
    ext; simp only [p,q,action,Pi.add_apply,add_mul]
  have he' (n x) : factor h * future h (v n) x =
      future (ker h) (p n) x + future (ker h) (q n) x := by
    obtain ⟨_,hP⟩ := (hp n).1.box
    obtain ⟨_,hQ⟩ := (hq n).1.box
    rw [← ker_future,← he n]
    exact congrFun (future_add (ker_curve hh.curve) hP hQ) x
  exact ⟨p,q,⟨hu,hw,fun n => (hp n).1,fun n => (hq n).1,fun n => (hp n).2,fun n => (hq n).2,
    fun n x => by rw [← he'];rfl,fun n x => by rw [← he'];rfl⟩,fun n => by rw [he];exact hv n⟩

lemma Linked.runs (hl : Linked h g M F G) (hh : Frame h M e) (hg : Frame g M b)
    (hu : 0 ≤ u) (hw : Test w) (hs : M*(u+mass w) ≤ 1/2) :
    ∃ p q p' q', Run h u w p q ∧ Run g u w p' q' ∧ ∀ n, F (p n+q n) = G (p' n+q' n) := by
  obtain ⟨p,q,hp,h1⟩ := hh.run hu hw hs
  obtain ⟨p',q',hp',h2⟩ := hg.run hu hw hs
  refine ⟨p,q,p',q',hp,hp',fun n => hl (((rho_pin.test n).mul hu).sum hw) (h1 n) (h2 n) ?_⟩
  change M*mass _ ≤ _
  rwa [mass_sum ((rho_pin.test n).mul hu) hw,mass_mul,rho_pin.unit,mul_one]

variable {p q' : ℕ → ℝ → ℝ}

lemma Run.inside (hp : Run h u w p q') (n x) (hx : 0 < p n x) : x ∈ Set.Ioc 0 (width n) := by
  by_contra hn
  have h1 := hx.trans_le (hp.le n x)
  simp [rho_off hn] at h1

lemma Run.total (hp : Run h u w p q') (n) : mass (p n) ≤ u :=
  ((hp.left n).mass_mono ((rho_pin.test n).mul hp.nn) (hp.le n)).trans_eq
    (by rw [mass_mul,rho_pin.unit,mul_one])

lemma Run.limits (hp : Run h u w p q') :
    ∃ z, 0 ≤ z ∧ Tendsto (fun n => mass (p n)) along (𝓝 z) := by
  obtain ⟨z,hz,ht⟩ := isCompact_Icc.ultrafilter_le_nhds'
    ((Ultrafilter.of (atTop : Filter ℕ)).map (fun n => mass (p n)))
    (Ultrafilter.mem_map.mpr (show ∀ᶠ n in along, mass (p n) ∈ Set.Icc 0 u from
      Eventually.of_forall fun n => ⟨(hp.left n).mass_nn,hp.total n⟩))
  rw [Ultrafilter.coe_map] at ht
  exact ⟨z,hz.1,ht⟩

lemma Run.spot (hp : Run h u w p q') (hF : LimitLaw F C) (hv : Test v)
    (ht : Tendsto (fun n => mass (p n)) along (𝓝 a)) :
    Tendsto (fun n => F (p n+v)) along (𝓝 (Broad.spot F a v)) :=
  hF.shrink hp.left hv (Eventually.of_forall fun n x hx =>
    by rw [abs_of_pos (hp.inside n x hx).1];exact (hp.inside n x hx).2) ht

end Broad

namespace Broad
open PastMap Signed
variable {F G : (ℝ → ℝ) → ℝ} {f v w φ : ℝ → ℝ} {a b c d r R δ ε q C D M e u t : ℝ}

variable {p s : ℕ → ℝ → ℝ} {l z : ℝ}

lemma Run.bounds (hp : Run h u w p s) (hh : Frame h M e)
    (ht : Tendsto (fun n => mass (p n)) along (𝓝 z))
    (hl : ∀ᶠ n in along, ∀ x ∈ Set.Ioc 0 (width n),
      l ≤ future (ker h) (s n) x ∧ future (ker h) (s n) x ≤ r) :
    amplitude e (u*Real.exp (-r)) ≤ z ∧ z ≤ amplitude e (u*Real.exp (-l)) := by
  have hu := hp.nn
  have he := hh.pos
  have hk := ker_curve hh.curve
  have off n x (hx : x ∉ Set.Ioc 0 (0+width n)) : p n x = 0 := by
    rw [zero_add] at hx
    exact le_antisymm (le_of_not_gt fun h => hx (hp.inside n x h)) ((hp.left n).nn _)
  have h1 (ε : ℝ) (hε : 0 < ε) :
      e*u*Real.exp (-r-ε) ≤ Real.exp (e*z)-1 ∧ Real.exp (e*z)-1 ≤ e*u*Real.exp (-l+ε) := by
    let η := ε/(u+1)
    have hη : 0 < η := by unfold η;positivity
    obtain ⟨δ,hd,hsmall⟩ := Metric.mem_nhdsWithin_iff.mp
      (hh.lim.eventually (Metric.ball_mem_nhds e hη))
    have h2 : ∀ᶠ n in along,
        e*u*Real.exp (-r-ε) ≤ Real.exp (e*mass (p n))-1 ∧
        Real.exp (e*mass (p n))-1 ≤ e*u*Real.exp (-l+ε)+width n*e*Real.exp (e*u) := by
      filter_upwards [hl,width_lim.eventually (gt_mem_nhds hd)] with n hn hn'
      have hb (y) (hy : 0 < y) (hy' : y ≤ width n) : |ker h y-e| ≤ η := by
        rw [← Real.dist_eq]
        exact (show dist (ker h y) e < η from hsmall ⟨by
          rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hy]; exact hy'.trans_lt hn',hy⟩).le
      let H := fun x => future (ker h) (p n) x + future (ker h) (s n) x
      have h3 := tail_sandwich (H := H) (Q := (l+r)/2) (ε := (r-l)/2+ε)
        (hp.left n).toSource (off n) (hp.total n) (width_pos n) he hu (by
          intro x hx
          rw [zero_add] at hx
          rw [hp.eqL,rho_in hx,div_eq_mul_inv]
          exact ⟨le_rfl,le_add_of_nonneg_left zero_le_one⟩) (by
          intro x hx
          have h4 := tail_error hk (hp.left n).toSource (off n) hb hη.le hx
          have h5 : η*(u+1) = ε := div_mul_cancel₀ _ (by positivity)
          have h6 := mul_le_mul_of_nonneg_left (hp.total n) hη.le
          rw [zero_add] at hx
          unfold H
          change |future (ker h) (p n) x - _| ≤ η*mass (p n) at h4
          rw [abs_le]
          constructor <;> linarith [abs_le.mp h4,hn x hx])
      rw [show -((l+r)/2)-((r-l)/2+ε) = -r-ε by ring,
        show -((l+r)/2)+((r-l)/2+ε) = -l+ε by ring] at h3
      exact h3
    have h3 := (ht.const_mul e).rexp.sub_const 1
    have h4 := ((width_lim.mul_const e).mul_const (Real.exp (e*u))).const_add (e*u*Real.exp (-l+ε))
    rw [zero_mul,zero_mul,add_zero] at h4
    exact ⟨ge_of_tendsto h3 (h2.mono fun _ h => h.1),
      le_of_tendsto_of_tendsto h3 h4 (h2.mono fun _ h => h.2)⟩
  have h2 : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := eventually_mem_nhdsWithin
  have h3 := le_of_tendsto (((tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ))
    tendsto_id).const_sub (-r)).rexp.const_mul (e*u)) (h2.mono fun _ h => (h1 _ h).1)
  have h4 := ge_of_tendsto ((nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)) (a := 0) |>
    tendsto_id.mono_left).const_add (-l) |>.rexp.const_mul (e*u)) (h2.mono fun _ h => (h1 _ h).2)
  rw [sub_zero] at h3
  rw [add_zero] at h4
  constructor
  · rw [amplitude,div_le_iff₀ he,Real.log_le_iff_le_exp (by positivity),mul_comm z]
    linarith
  · rw [amplitude,le_div_iff₀ he,Real.le_log_iff_exp_le (by positivity),mul_comm z]
    linarith

lemma Run.unforced (hp : Run h u w p s) (hh : Frame h M e)
    (hw : ∀ y, 0 < w y → y ≤ 0) :
    Tendsto (fun n => mass (p n)) along (𝓝 (amplitude e u)) := by
  obtain ⟨z,_,ht⟩ := hp.limits
  have h := hp.bounds hh ht (l := 0) (r := 0) (Eventually.of_forall fun n x hx => by
    rw [(hp.right n).before (ker_curve hh.curve)
      (fun y hy => (hw _ (hy.trans_le (hp.sub n y))).trans hx.1.le)]
    exact ⟨le_rfl,le_rfl⟩)
  simp only [neg_zero,Real.exp_zero,mul_one] at h
  rwa [le_antisymm h.1 h.2]

lemma Linked.single (hl : Linked h g M F G) (hh : Frame h M e) (hg : Frame g M b)
    (hF : LimitLaw F C) (hG : LimitLaw G D) (hu : 0 ≤ u) (hs : M*u ≤ 1/2) :
    spot F (amplitude e u) 0 = spot G (amplitude b u) 0 := by
  obtain ⟨p,s,p',s',hp,hp',he⟩ := hl.runs hh hg hu zero_test (by simpa [mass] using hs)
  have h0 : ∀ y, 0 < (0 : ℝ → ℝ) y → y ≤ 0 := by simp
  apply tendsto_nhds_unique (hp.spot hF zero_test (hp.unforced hh h0))
  apply (hp'.spot hG zero_test (hp'.unforced hg h0)).congr
  intro n
  rw [← show s n = 0 from le_antisymm (hp.sub n) (hp.right n).nn,
    he,show s n = 0 from le_antisymm (hp.sub n) (hp.right n).nn,show s' n = 0 from le_antisymm (hp'.sub n) (hp'.right n).nn]

end Broad

namespace Broad
open PastMap Signed
variable {F G : (ℝ → ℝ) → ℝ} {f v w φ : ℝ → ℝ} {a b c d r R δ ε q C D M e u t : ℝ}

variable {p s : ℕ → ℝ → ℝ} {A B H L j z : ℝ}

structure Band (h g φ : ℝ → ℝ) (A H L B δ : ℝ) : Prop where
  test : Test φ
  unit : mass φ = 1
  pos : 0 < δ
  low : 0 < A
  low' : 0 < L
  localize : ∀ y, 0 < φ y → ∀ x, |x| ≤ δ →
    0 < y-x ∧ A ≤ ker h (y-x) ∧ ker h (y-x) ≤ H ∧ L ≤ ker g (y-x) ∧ ker g (y-x) ≤ B

lemma Band.after (hb : Band h g φ A H L B δ) {y : ℝ} (hy : 0 < φ y) : 0 < y := by
  simpa using (hb.localize y hy 0 (by simpa using hb.pos.le)).1

lemma Band.high (hb : Band h g φ A H L B δ) : 0 < H ∧ 0 < B := by
  obtain ⟨y,hy⟩ := hb.test.point hb.unit
  obtain ⟨_,h1,h2,h3,h4⟩ := hb.localize y hy 0 (by simpa using hb.pos.le)
  exact ⟨hb.low.trans_le (h1.trans h2),hb.low'.trans_le (h3.trans h4)⟩

lemma scale_pos {x : ℝ} (ha : 0 ≤ a) (hx : 0 < (a • f) x) : 0 < f x :=
  lt_of_not_ge (fun h => hx.not_ge (mul_nonpos_of_nonneg_of_nonpos ha h))

lemma Run.self_bound (hp : Run h u w p s) (hh : Frame h M e)
    (n : ℕ) (x : ℝ) : future (ker h) (s n) x ≤ M * mass w :=
  ((hp.right n).between (ker_curve hh.curve) (x := x) (a := 0)
    (fun _ _ => ⟨(ker_curve hh.curve).nn _,hh.ub _⟩)).2.trans
    (mul_le_mul_of_nonneg_left ((hp.right n).mass_mono hp.side (hp.sub n)) hh.nn)

lemma Run.lower (hp : Run h u w p s) {n : ℕ} {x : ℝ}
    (he : 0 < w x → t ≤ Real.exp (-(future (ker h) (p n) x + future (ker h) (s n) x))) :
    t * w x ≤ s n x := by
  rcases (hp.side.nn x).eq_or_lt with hx|hx
  · rw [← hx,mul_zero];exact (hp.right n).nn _
  rw [hp.eqR,mul_comm t]
  exact mul_le_mul_of_nonneg_left (he hx) hx.le

lemma Run.upper (hp : Run h u w p s) {n : ℕ} {x : ℝ}
    (he : 0 < w x → Real.exp (-(future (ker h) (p n) x + future (ker h) (s n) x)) ≤ t) :
    s n x ≤ t * w x := by
  rw [hp.eqR,mul_comm t]
  rcases (hp.side.nn x).eq_or_lt with hx|hx
  · rw [← hx,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (he hx) hx.le

lemma flip_mass (f : ℝ → ℝ) : mass (flipTime f) = mass f :=
  integral_neg_eq_self f volume

lemma Linked.early (hl : Linked h g M F G) (hh : Frame h M e) (hg : Frame g M b)
    (hF : LimitLaw F C) (hG : LimitLaw G D) (hb : Band h g φ A H L B δ)
    (hu : 0 ≤ u) (ht : 0 ≤ t) (hj : 0 < j) (hR : 0 ≤ R)
    (hs : M*(u+j*t) ≤ 1/2)
    (h1 : j*Real.exp (-(A*amplitude e u)) < R)
    (h2 : 1 < j*Real.exp (-(B*amplitude b u+M*(j*t)))) :
    spot F (amplitude e u) ((R*t) • φ) ≤ spot G (amplitude b u) (t • φ) := by
  let w := (j*t) • flipTime φ
  have hn := mul_nonneg hj.le ht
  have hw : Test w := hb.test.flip.mul hn
  have hm : mass w = j*t := by unfold w; rw [mass_mul,flip_mass,hb.unit,mul_one]
  obtain ⟨p,s,p',s',hp,hp',he⟩ := hl.runs hh hg hu hw (by rwa [hm])
  have hx (x) (h : 0 < w x) : 0 < φ (-x) := scale_pos (f := flipTime φ) hn h
  have hw' (x) (h : 0 < w x) : x ≤ 0 := by linarith [hb.after (hx _ h)]
  have hf := hp.unforced hh hw'
  have hg' := hp'.unforced hg hw'
  rw [← hF.spot_flip (amplitude_nonneg hh.pos hu) (hb.test.mul (mul_nonneg hR ht)),
      ← hG.spot_flip (amplitude_nonneg hg.pos hu) (hb.test.mul ht)]
  apply le_of_tendsto_of_tendsto
    (hp.spot hF (hb.test.mul (mul_nonneg hR ht)).flip hf)
    (hp'.spot hG (hb.test.mul ht).flip hg')
  filter_upwards [width_lim.eventually (gt_mem_nhds hb.pos),
    ((hf.const_mul A).neg.rexp.const_mul j).eventually (gt_mem_nhds h1),
    (((hg'.const_mul B).add_const (M*(j*t))).neg.rexp.const_mul j).eventually
      (lt_mem_nhds h2)] with n nd n1 n2
  have hy (x) (hwx : 0 < w x) (y) (hy : y ∈ Set.Ioc 0 (width n)) :
      (A ≤ ker h (y-x) ∧ ker h (y-x) ≤ H) ∧ (L ≤ ker g (y-x) ∧ ker g (y-x) ≤ B) := by
    have h3 := hb.localize (-x) (hx x hwx) (-y) (by
      rw [abs_neg,abs_of_pos hy.1];exact hy.2.trans nd.le)
    rw [show -x - -y = y-x by ring] at h3
    exact ⟨⟨h3.2.1,h3.2.2.1⟩,h3.2.2.2⟩
  have hs1 : s n ≤ flipTime ((R*t) • φ) := by
    intro x
    apply (hp.upper (x := x) (n := n) (t := Real.exp (-(A*mass (p n)))) (fun h => by
      apply Real.exp_le_exp.mpr
      have h3 := ((hp.left n).between (ker_curve hh.curve) (x := x)
        (fun y h' => (hy x h y (hp.inside n y h')).1)).1
      linarith [future_nn (ker_curve hh.curve) (hp.right n).nn x])).trans
    change _ * (j*t*φ (-x)) ≤ R*t*φ (-x)
    exact le_trans (le_of_eq (by ring : _ = j*Real.exp (-(A*mass (p n)))*t*φ (-x)))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right n1.le ht) (hb.test.nn _))
  have hs2 : flipTime (t • φ) ≤ s' n := by
    intro x
    apply le_trans _ (hp'.lower (x := x) (n := n)
      (t := Real.exp (-(B*mass (p' n)+M*(j*t)))) (fun h => by
        apply Real.exp_le_exp.mpr
        have h3 := ((hp'.left n).between (ker_curve hg.curve) (x := x)
          (fun y h' => (hy x h y (hp'.inside n y h')).2)).2
        linarith [hp'.self_bound hg n x,congrArg (M*·) hm]))
    change t*φ (-x) ≤ _ * (j*t*φ (-x))
    calc
      _ = 1*t*φ (-x) := by ring
      _ ≤ j*Real.exp (-(B*mass (p' n)+M*(j*t)))*t*φ (-x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right n2.le ht) (hb.test.nn _)
      _ = _ := by ring
  exact (hF.mono ((hp.left n).sum (hp.right n))
    ((hp.left n).sum (hb.test.mul (mul_nonneg hR ht)).flip) (add_le_add le_rfl hs1)).trans
    ((he n).le.trans (hG.mono ((hp'.left n).sum (hb.test.mul ht).flip)
      ((hp'.left n).sum (hp'.right n)) (add_le_add le_rfl hs2)))

end Broad

namespace Broad
open PastMap Signed
variable {F G : (ℝ → ℝ) → ℝ} {f v w φ : ℝ → ℝ} {a b c d r R δ ε q C D M e u t : ℝ}

variable {p s : ℕ → ℝ → ℝ} {A B H L j z : ℝ}

lemma Run.after (hp : Run h u (t • φ) p s) (hh : Frame h M e) (ht : 0 ≤ t)
    (hφ : Test φ) (hm : mass φ = 1)
    (hd : ∀ x, 0 < φ x → ∀ y, |y| ≤ δ → 0 < x-y ∧ A ≤ ker h (x-y) ∧ ker h (x-y) ≤ H)
    (hA : 0 < A) (hH : 0 < H) (hc : c ≤ Real.exp (-(M*t)))
    (n : ℕ) (hn : width n ≤ δ) :
    (c*t) • φ ≤ s n ∧ ∀ x ∈ Set.Ioc 0 (width n),
      A*(c*t) ≤ future (ker h) (s n) x ∧ future (ker h) (s n) x ≤ H*t := by
  have hm' : mass (t • φ) = t := by rw [mass_mul,hm,mul_one]
  have h1 : c • (t • φ) ≤ s n := by
    intro x
    apply hp.lower
    intro hx
    rw [(hp.left n).before (ker_curve hh.curve) (fun y hy => by
      have h := hp.inside n y hy
      exact (sub_pos.mp (hd x (scale_pos ht hx) y (by
        rw [abs_of_pos h.1];exact h.2.trans hn)).1).le),zero_add]
    exact hc.trans (Real.exp_le_exp.mpr (neg_le_neg ((hp.self_bound hh n x).trans_eq
      (by rw [hm']))))
  rw [smul_smul] at h1
  refine ⟨h1,fun x hx => ?_⟩
  have h2 := (hp.right n).between (ker_curve hh.curve) (x := x) (fun y hy =>
    (hd y (scale_pos ht (hy.trans_le (hp.sub n y))) x (by
      rw [abs_of_pos hx.1];exact hx.2.trans hn)).2)
  have h3 : c*t ≤ mass (s n) := by
    have h4 := integral_mono (hφ.int.const_mul (c*t)) (hp.right n).int h1
    rw [integral_const_mul,show (∫ x, φ x) = 1 from hm,mul_one] at h4
    exact h4
  exact ⟨(mul_le_mul_of_nonneg_left h3 hA.le).trans h2.1,
    h2.2.trans (mul_le_mul_of_nonneg_left
      (((hp.right n).mass_mono hp.side (hp.sub n)).trans_eq hm') hH.le)⟩

lemma amp_mono (he : 0 < e) (ha : 0 ≤ a) (hab : a ≤ b) : amplitude e a ≤ amplitude e b :=
  (PastMap.inv_mono he).le_iff_le.mp (by rw [inv_amp he ha,inv_amp he (ha.trans hab)];exact hab)

lemma Linked.late (hl : Linked h g M F G) (hh : Frame h M e) (hg : Frame g M b)
    (hF : LimitLaw F C) (hG : LimitLaw G D) (hb : Band h g φ A H L B δ)
    (hu : 0 ≤ u) (ht : 0 ≤ t) (hc : 0 ≤ c) (hc' : c ≤ Real.exp (-(M*t)))
    (hs : M*(u*Real.exp (H*t)+t) ≤ 1/2) :
    spot G (amplitude b (u*Real.exp ((H-L*c)*t))) (t • φ) ≤
      spot F (amplitude e u) ((c*t) • φ) := by
  have hw := hb.test.mul ht
  have hm : mass (t • φ) = t := by rw [mass_mul,hb.unit,mul_one]
  have hp0 := mul_nonneg hu (Real.exp_pos (H*t)).le
  obtain ⟨p,s,p',s',hp,hp',he⟩ := hl.runs hh hg hp0 hw (by rwa [hm])
  obtain ⟨z,hz,htz⟩ := hp.limits
  obtain ⟨z',hz',htz'⟩ := hp'.limits
  have h1 := width_lim.eventually (gt_mem_nhds hb.pos)
  have h2 n (hn : width n < δ) := hp.after hh ht hb.test hb.unit (H := H) (fun x hx y hy => by
    obtain ⟨h0,h1,h2,_⟩ := hb.localize x hx y hy
    exact ⟨h0,h1,h2⟩) hb.low hb.high.1 hc' n hn.le
  have h3 n (hn : width n < δ) := hp'.after hg ht hb.test hb.unit (H := B) (fun x hx y hy => by
    obtain ⟨h0,_,_,h1,h2⟩ := hb.localize x hx y hy
    exact ⟨h0,h1,h2⟩) hb.low' hb.high.2 hc' n hn.le
  have h4 := (hp.bounds hh htz (h1.mono fun n hn => (h2 n hn).2)).1
  have h5 := (hp'.bounds hg htz' (h1.mono fun n hn => (h3 n hn).2)).2
  rw [mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one] at h4
  rw [mul_assoc,← Real.exp_add,show H*t + -(L*(c*t)) = (H-L*c)*t by ring] at h5
  have hw' := hb.test.mul (mul_nonneg hc ht)
  refine (hG.spot_mono hz' h5 hw hw le_rfl).trans (le_trans ?_
    (hF.spot_mono (amplitude_nonneg hh.pos hu) h4 hw' hw' le_rfl))
  apply le_of_tendsto_of_tendsto (hp'.spot hG hw htz') (hp.spot hF hw' htz)
  filter_upwards [h1] with n hn
  exact (hG.mono ((hp'.left n).sum (hp'.right n)) ((hp'.left n).sum hw)
    (add_le_add le_rfl (hp'.sub n))).trans ((he n).symm.le.trans
      (hF.mono ((hp.left n).sum hw') ((hp.left n).sum (hp.right n))
        (add_le_add le_rfl (h2 n hn).1)))

end Broad

namespace Broad
open PastMap Signed
variable {F G : (ℝ → ℝ) → ℝ} {f v w φ : ℝ → ℝ} {a b c d r R δ ε q C D M e u t : ℝ}

variable {A B H L j T z : ℝ}

structure Gap (h g φ : ℝ → ℝ) (e b u A H L B δ j R T c : ℝ) : Prop extends Band h g φ A H L B δ where
  input : 0 < u
  jump : 0 < j
  remain : 0 < R
  extra : 0 < T
  pay : 0 < c
  slack : c < 1
  gain : 0 < H-L*c
  first : j * Real.exp (-(A*amplitude e u)) < R
  second : 1 < j * Real.exp (-(B*amplitude b u))
  cost : u*(H-L*c) < T*(1+e*u)
  strict : R+T < c

lemma amp_cost (he : 0 < e) (hu : 0 < u) (ht : 0 ≤ t) (_hT : 0 < T)
    (hcost : u*D*Real.exp (D*t) ≤ T*(1+e*u)) :
    amplitude e (u*Real.exp (D*t)) ≤ amplitude e u + T*t := by
  have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(D*t))) (Real.exp_pos (D*t)).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h1
  have h2 : u*Real.exp (D*t) ≤ u + T*(1+e*u)*t := by
    linarith [mul_le_mul_of_nonneg_left h1 hu.le,mul_le_mul_of_nonneg_right hcost ht]
  rw [amplitude,div_le_iff₀ he,Real.log_le_iff_le_exp (by positivity),
    add_mul,amplitude,div_mul_cancel₀ _ he.ne',Real.exp_add,Real.exp_log (by positivity)]
  exact le_trans (by linarith [mul_le_mul_of_nonneg_left h2 he.le] :
      1+e*(u*Real.exp (D*t)) ≤ (1+e*u)*(T*t*e+1))
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))

def loss (F : (ℝ → ℝ) → ℝ) (a : ℝ) (φ : ℝ → ℝ) (t : ℝ) :=
  spot F a 0 - spot F a (t • φ)

lemma Linked.reduce (hl : Linked h g M F G) (hh : Frame h M e) (hg : Frame g M b)
    (hF : LimitLaw F C) (hG : LimitLaw G D) (hb : Gap h g φ e b u A H L B δ j R T c)
    (hs : M*u < 1/2) : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t →
      loss F (amplitude e u) φ (c*t) ≤
        loss F (amplitude e u) φ (R*t) + loss F (amplitude e u) φ (T*t) := by
  have hu := hb.input
  have h1 : ∀ᶠ t in 𝓝 (0:ℝ), M*(u+j*t) < 1/2 :=
    (show Continuous (fun t => M*(u+j*t)) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hs))
  have h2 : ∀ᶠ t in 𝓝 (0:ℝ), 1 < j*Real.exp (-(B*amplitude b u+M*(j*t))) :=
    (show Continuous (fun t => j*Real.exp (-(B*amplitude b u+M*(j*t)))) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simpa using hb.second))
  have h3 : ∀ᶠ t in 𝓝 (0:ℝ), c < Real.exp (-(M*t)) :=
    (show Continuous (fun t => Real.exp (-(M*t))) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simpa using hb.slack))
  have h4 : ∀ᶠ t in 𝓝 (0:ℝ), M*(u*Real.exp (H*t)+t) < 1/2 :=
    (show Continuous (fun t => M*(u*Real.exp (H*t)+t)) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hs))
  have h5 : ∀ᶠ t in 𝓝 (0:ℝ), u*(H-L*c)*Real.exp ((H-L*c)*t) < T*(1+e*u) :=
    (show Continuous (fun t => u*(H-L*c)*Real.exp ((H-L*c)*t)) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hb.cost))
  filter_upwards [h1,h2,h3,h4,h5] with t ht1 ht2 ht3 ht4 ht5 ht
  have hearly := hl.early hh hg hF hG hb.toBand hu.le ht hb.jump hb.remain.le ht1.le hb.first ht2
  have hlate := hl.late hh hg hF hG hb.toBand hu.le ht hb.pay.le ht3.le ht4.le
  let y := u*Real.exp ((H-L*c)*t)
  have hy : u ≤ y := le_mul_of_one_le_right hu.le
    (Real.one_le_exp_iff.mpr (mul_nonneg hb.gain.le ht))
  have hys : M*y ≤ 1/2 := by
    apply le_trans _ ht4.le
    apply mul_le_mul_of_nonneg_left _ hh.nn
    apply le_add_of_le_of_nonneg _ ht
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (sub_le_self _ (mul_nonneg hb.low'.le hb.pay.le)) ht)) hu.le
  have hdrop := hG.spot_drop (amplitude_nonneg hg.pos hu.le) (amp_mono hg.pos hu.le hy)
    (hb.test.mul ht)
  rw [← hl.single hh hg hF hG hu.le hs.le,← hl.single hh hg hF hG (hu.le.trans hy) hys] at hdrop
  have hac : amplitude e y ≤ amplitude e u + T*t :=
    amp_cost hh.pos hu ht hb.extra ht5.le
  have hcap := hF.spot_cap (amplitude_nonneg hh.pos hu.le)
    (hb.test.mul (mul_nonneg hb.extra.le ht))
  rw [mass_mul,hb.unit,mul_one] at hcap
  have hlower := hcap.trans (hF.spot_mono (amplitude_nonneg hh.pos (hu.le.trans hy))
    hac zero_test zero_test le_rfl)
  unfold loss
  unfold y at *
  linarith

lemma LimitLaw.loss_bound (hF : LimitLaw F C) (ha : 0 ≤ a) (hf : Test φ)
    (hm : mass φ = 1) (ht : 0 ≤ t) : loss F a φ t ≤ C*t := by
  apply le_of_tendsto' ((hF.spot_lim ha zero_test).sub (hF.spot_lim ha (hf.mul ht)))
  intro n
  have hp := (rho_pin.test n).mul ha
  have h1 := (abs_le.mp (hF.lip (hp.sum zero_test) (hp.sum (hf.mul ht)))).2
  rw [add_comm _ 0,add_comm _ (t • φ),distance_add,
    show distance 0 (t • φ) = t by
      simpa [abs_of_nonneg ht,hm] using distance_mul hf 0 t] at h1
  simpa [add_comm] using h1

lemma loss_zero {f : ℝ → ℝ} (hc : 0 < c) (hR : 0 < R) (hT : 0 < T)
    (hs : R+T < c) (h1 : ∀ t, 0 ≤ t → f t ≤ C*t)
    (h2 : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t → f (c*t) ≤ f (R*t)+f (T*t)) :
    ∃ t, 0 < t ∧ f t ≤ 0 := by
  obtain ⟨δ,hδ,h3⟩ := Metric.mem_nhds_iff.mp h2
  let r := (R+T)/c
  have hr : 0 < r := by unfold r;positivity
  have hr' : r < 1 := (div_lt_one hc).mpr hs
  have h4 (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (ht' : t < δ) : f (c*t) ≤ r^n * (C*(c*t)) := by
    induction n generalizing t with
    | zero => rw [pow_zero,one_mul];exact h1 _ (mul_nonneg hc.le ht)
    | succ n ih =>
      have h5 := h3 (show t ∈ Metric.ball (0:ℝ) δ by
        rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht]) ht
      have h6 (a : ℝ) (ha : 0 < a) (ha' : a < c) : f (a*t) ≤ r^n*(C*(a*t)) := by
        have hl := ih (a*t/c) (by positivity)
          ((div_lt_iff₀ hc).mpr (by nlinarith))
        rwa [mul_div_cancel₀ _ hc.ne'] at hl
      apply h5.trans
      apply (add_le_add (h6 R hR (by linarith)) (h6 T hT (by linarith))).trans_eq
      rw [pow_succ]
      unfold r
      field_simp
  refine ⟨c*(δ/2),by positivity,?_⟩
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').mul_const (C*(c*(δ/2)))
  rw [zero_mul] at ht
  exact ge_of_tendsto' ht (fun n => h4 n _ (by positivity) (half_lt_self hδ))

end Broad

namespace Broad
open PastMap Signed
variable {F G : (ℝ → ℝ) → ℝ} {f v w φ : ℝ → ℝ} {a b c d r R δ ε q C D M e u t : ℝ}

variable {y k m : ℝ}

lemma strict_gain (he : 0 < e) (hb : 0 < b) (hbe : b < e)
    (hu : 0 < u) (hr : 0 < r) (hr' : r < 1) :
    Real.exp (b*r*amplitude b u) * Real.exp (-(e*r*amplitude e u)) +
      u*(e*r-b*r)/(1+e*u) < 1 := by
  let x := Real.log (1+b*u)-Real.log (1+e*u)
  have hx : x < 0 := sub_neg.mpr (Real.log_lt_log (by positivity)
    (by nlinarith))
  have h := strictConvexOn_exp.2 (Set.mem_univ x) (Set.mem_univ 0) hx.ne hr
    (sub_pos.mpr hr') (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one] at h
  rw [← Real.exp_add,show b*r*amplitude b u + -(e*r*amplitude e u) = r*x by
    unfold amplitude x
    field_simp
    ring]
  have h1 : Real.exp x = (1+b*u)/(1+e*u) := by
    rw [show x = _ - _ from rfl,Real.exp_sub,Real.exp_log (by positivity),Real.exp_log (by positivity)]
  rw [h1] at h
  exact (add_lt_add_left h _).trans_eq (by field_simp;ring)

lemma tune (he : 0 < e) (_hb : 0 < b) (hu : 0 < u) (hm : 0 < m) (hk : m < k)
    (hgain : Real.exp (m*amplitude b u) * Real.exp (-(k*amplitude e u)) +
      u*(k-m)/(1+e*u) < 1) :
    ∃ ε j R T c : ℝ, 0 < ε ∧ 0 < k-ε ∧ 0 < m-ε ∧ 0 < j ∧ 0 < R ∧ 0 < T ∧ 0 < c ∧ c < 1 ∧
      0 < k+ε-(m-ε)*c ∧ j*Real.exp (-((k-ε)*amplitude e u)) < R ∧
      1 < j*Real.exp (-((m+ε)*amplitude b u)) ∧
      u*(k+ε-(m-ε)*c) < T*(1+e*u) ∧ R+T < c := by
  let a := Real.exp (m*amplitude b u)
  let d := Real.exp (-(k*amplitude e u))
  have ha : 0 < a := Real.exp_pos _
  have hd : 0 < d := Real.exp_pos _
  have hp : 0 < u*(k-m)/(1+e*u) :=
    div_pos (mul_pos hu (sub_pos.mpr hk)) (by positivity)
  obtain ⟨R,hR,hR'⟩ := exists_between (lt_sub_iff_add_lt.mpr hgain)
  obtain ⟨T,hT,hT'⟩ := exists_between (lt_sub_iff_add_lt'.mpr (lt_sub_iff_add_lt.mp hR'))
  obtain ⟨j,hj,hj'⟩ := exists_between ((lt_div_iff₀ hd).mpr hR)
  have h1 : ∀ᶠ x : ℝ in 𝓝 0, j*Real.exp (-((k-x)*amplitude e u)) < R :=
    (show Continuous (fun x => j*Real.exp (-((k-x)*amplitude e u))) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa [d] using (lt_div_iff₀ hd).mp hj'))
  have h2 : ∀ᶠ x : ℝ in 𝓝 0, 1 < j*Real.exp (-((m+x)*amplitude b u)) :=
    (show Continuous (fun x => j*Real.exp (-((m+x)*amplitude b u))) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simpa [Real.exp_neg,div_eq_mul_inv,a] using (one_lt_div ha).mpr hj))
  have h3 : ∀ᶠ x : ℝ in 𝓝 0, u*(k+x-(m-x)*(1-x)) < T*(1+e*u) :=
    (show Continuous (fun x => u*(k+x-(m-x)*(1-x))) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using (div_lt_iff₀ (by positivity : 0 < 1+e*u)).mp hT))
  have h4 := ((h1.and (h2.and h3)).and ((gt_mem_nhds hm).and
    (gt_mem_nhds (show 0 < 1-(R+T) by linarith))))
  obtain ⟨x,hx,⟨h5,h6,h7⟩,h8,h9⟩ := (eventually_mem_nhdsWithin.and
    (h4.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0)))).exists
  change 0 < x at hx
  have hr : 0 < R := (mul_pos ha hd).trans hR
  have ht := hp.trans hT
  exact ⟨x,j,R,T,1-x,hx,by linarith,by linarith,ha.trans hj,hr,ht,by linarith,by linarith,
    by nlinarith,h5,h6,h7,by linarith⟩

end Broad

namespace Broad
open PastMap Signed
variable {F G : (ℝ → ℝ) → ℝ} {f v w φ : ℝ → ℝ} {a b c d r R δ ε q C D M e u t : ℝ}

variable {y m : ℝ}

def bar (y d : ℝ) := slide (d⁻¹ • segment 0 d) y

lemma bar_test (y : ℝ) (hd : 0 < d) : Test (bar y d) :=
  ((segment_window hd).test.mul (inv_pos.mpr hd).le).slide y

lemma bar_mass (y : ℝ) (hd : 0 < d) : mass (bar y d) = 1 := by
  unfold bar
  exact (slide_total _ _).trans (show mass (d⁻¹ • segment 0 d) = 1 by
    rw [mass_mul,show mass (segment 0 d) = d from segment_total hd.le,inv_mul_cancel₀ hd.ne'])

lemma bar_support {x : ℝ} (hd : 0 < d) (hx : 0 < bar y d x) : x-y ∈ Set.Ioc 0 d := by
  have h1 := scale_pos (f := segment 0 d) (x := x-y) (inv_pos.mpr hd).le hx
  by_contra h
  simp [segment,h] at h1

lemma make_band (hh : IsCurve h) (hg : IsCurve g) (hy : 0 < y)
    (hε : 0 < ε) (hk : 0 < ker h y-ε) (hm : 0 < ker g y-ε) :
    ∃ d, 0 < d ∧ Band h g (bar y d) (ker h y-ε) (ker h y+ε) (ker g y-ε) (ker g y+ε) d := by
  have hc := (ker_curve hh).2.2.2.2.1.continuousAt (isOpen_Ioi.mem_nhds hy)
  have hc' := (ker_curve hg).2.2.2.2.1.continuousAt (isOpen_Ioi.mem_nhds hy)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp ((lt_mem_nhds hy).and
    ((hc.eventually (Metric.ball_mem_nhds _ hε)).and (hc'.eventually (Metric.ball_mem_nhds _ hε))))
  have hd : 0 < r/3 := by positivity
  refine ⟨r/3,hd,bar_test y hd,bar_mass y hd,hd,hk,hm,?_⟩
  intro z hz x hx
  obtain ⟨h1,h2⟩ := bar_support hd hz
  have h3 : z-x ∈ Metric.ball y r := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith [abs_le.mp hx]
  obtain ⟨h4,h5,h6⟩ := hr' h3
  simp only [Real.dist_eq,abs_lt] at h5 h6
  exact ⟨h4,by linarith,by linarith,by linarith,by linarith⟩

lemma Linked.flat (hl : Linked h g M F G) (hh : Frame h M e) (hg : Frame g M b)
    (hF : LimitLaw F C) (hG : LimitLaw G D) (hbe : b < e)
    (hy : 0 < y) (hr : 0 < r) (hr' : r < 1)
    (hk : ker h y = e*r) (hm : ker g y = b*r)
    (hu : 0 < u) (hs : M*u < 1/2) :
    ∃ d t, 0 < d ∧ 0 < t ∧ loss F (amplitude e u) (bar y d) t ≤ 0 := by
  have h1 := strict_gain hh.pos hg.pos hbe hu hr hr'
  rw [← hk,← hm] at h1
  obtain ⟨ε,j,R,T,c,hε,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ :=
    tune hh.pos hg.pos hu (by rw [hm];exact mul_pos hg.pos hr)
      (by rw [hk,hm];exact mul_lt_mul_of_pos_right hbe hr) h1
  obtain ⟨d,hd,hb⟩ := make_band hh.curve hg.curve hy hε h2 h3
  have hgap : Gap h g (bar y d) e b u (ker h y-ε) (ker h y+ε) (ker g y-ε) (ker g y+ε)
      d j R T c := ⟨hb,hu,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩
  obtain ⟨t,ht,ht'⟩ := loss_zero h7 h5 h6 h13
    (fun _ h => hF.loss_bound (amplitude_nonneg hh.pos hu.le) hb.test hb.unit h)
    (hl.reduce hh hg hF hG hgap hs)
  exact ⟨d,t,hd,ht,ht'⟩

end Broad

namespace Broad
open PastMap Signed
variable {F G : (ℝ → ℝ) → ℝ} {f v w φ : ℝ → ℝ} {a b c d r R δ ε q C D M e u t : ℝ}

variable {y : ℝ}

lemma LimitLaw.repeat_drop (hF : LimitLaw F C) (ha : 0 ≤ a) (hf : Test f)
    (ht : 0 < t) (h0 : loss F a f t ≤ 0) (n : ℕ) :
    spot F a 0 ≤ spot F a (((n:ℝ)*t) • f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : spot F a (((n:ℝ)*t) • f) - spot F a ((((n+1:ℕ):ℝ)*t) • f) ≤
        loss F a f t := by
      have hn : 0 ≤ (n:ℝ)*t := by positivity
      apply le_of_tendsto_of_tendsto
        ((hF.spot_lim ha (hf.mul hn)).sub (hF.spot_lim ha
          (hf.mul (show 0 ≤ ((n+1:ℕ):ℝ)*t by positivity))))
        ((hF.spot_lim ha zero_test).sub (hF.spot_lim ha (hf.mul ht.le)))
      filter_upwards with j
      have hp := (rho_pin.test j).mul ha
      have h2 := hF.drop hp (hp.sum (hf.mul ht.le)) (hf.mul hn)
        (le_add_of_nonneg_right (hf.mul ht.le).nn)
      push_cast
      rw [add_mul,one_mul,add_smul,add_zero,add_comm (((n:ℝ)*t) • f),← add_assoc]
      exact h2
    linarith

lemma LimitLaw.flat_all (hF : LimitLaw F C) (ha : 0 ≤ a) (hf : Test f)
    (ht : 0 < t) (h0 : loss F a f t ≤ 0) (hb : 0 ≤ b) :
    spot F a 0 ≤ spot F a (b • f) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (b/t)
  have h1 := (div_lt_iff₀ ht).mp hn
  exact (hF.repeat_drop ha hf ht h0 n).trans (hF.spot_mono ha le_rfl (hf.mul hb)
    (hf.mul (hb.trans h1.le)) (hf.order h1.le))

lemma LimitLaw.low (hF : LimitLaw F C) (ha : 0 ≤ a) : 1-C*a ≤ spot F a 0 := by
  apply ge_of_tendsto' (hF.spot_lim ha zero_test)
  intro n
  have h := (abs_le.mp (hF.lip ((rho_pin.test n).mul (le_refl (0:ℝ)))
    ((rho_pin.test n).mul ha))).2
  rw [distance_mul (rho_pin.test n),rho_pin.unit,zero_smul,hF.unit,zero_sub,abs_neg,
    abs_of_nonneg ha,mul_one] at h
  rw [add_zero]
  linarith

lemma LimitLaw.spot_le (hF : LimitLaw F C) (ha : 0 ≤ a) (hw : Test w) :
    spot F a w ≤ F w := by
  apply le_of_tendsto' (hF.spot_lim ha hw)
  exact fun n => hF.mono hw (((rho_pin.test n).mul ha).sum hw)
    (le_add_of_nonneg_left ((rho_pin.test n).mul ha).nn)

lemma LimitLaw.flat_unit (hF : LimitLaw F C) (he : 0 < e) (_hM : 0 ≤ M)
    (hl : ∀ u : ℝ, 0 < u → M*u < 1/2 →
      ∃ d t, 0 < d ∧ 0 < t ∧ loss F (amplitude e u) (bar y d) t ≤ 0)
    (hb : 0 ≤ b) : 1 ≤ spot F b 0 := by
  have h1 : ∀ᶠ u : ℝ in 𝓝[>] 0, M*u < 1/2 :=
    ((show Continuous (fun u => M*u) by fun_prop).continuousWithinAt).eventually
      (gt_mem_nhds (by norm_num))
  have h2 := ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)) (a := 0))).const_mul C).const_sub 1
  rw [mul_zero,sub_zero] at h2
  apply le_of_tendsto h2
  filter_upwards [eventually_mem_nhdsWithin,h1] with u hu hs
  obtain ⟨d,t,hd,ht,ht'⟩ := hl u hu hs
  have ha := amplitude_nonneg he (le_of_lt hu)
  have h3 := (hF.flat_all ha (bar_test y hd) ht ht' hb).trans
    (hF.spot_cap ha ((bar_test y hd).mul hb))
  rw [mass_mul,bar_mass y hd,mul_one] at h3
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (amplitude_le he (le_of_lt hu))
    hF.pos.le) 1).trans ((hF.low ha).trans (h3.trans
      (hF.spot_mono hb (le_add_of_nonneg_left ha) zero_test zero_test le_rfl)))

lemma LimitLaw.no_drop (hF : LimitLaw F C) (hf : Test f) (hv : Test v)
    (h1 : 1 ≤ F f) (h2 : 1 ≤ F v) : 1 ≤ F (f+v) := by
  have h3 := hF.drop zero_test hf hv hf.nn
  rw [hF.unit,zero_add] at h3
  linarith

lemma LimitLaw.stretch (hF : LimitLaw F C) (hf : Test f) (ht : 0 < t)
    (h1 : 1 ≤ F (t • f)) : 1 ≤ F f := by
  have h2 (n : ℕ) : 1 ≤ F (((n:ℝ)*t) • f) := by
    induction n with
    | zero => simp [hF.unit]
    | succ n ih =>
      push_cast
      rw [add_mul,one_mul,add_smul]
      exact hF.no_drop (hf.mul (by positivity)) (hf.mul ht.le) ih h1
  obtain ⟨n,hn⟩ := exists_nat_gt (1/t)
  have h := (div_lt_iff₀ ht).mp hn
  exact (h2 n).trans (hF.mono hf (hf.mul (by positivity))
    (by simpa using hf.order h.le))

lemma LimitLaw.inactive (hF : LimitLaw F C) (hd : 0 < d)
    (h0 : 1 ≤ F (segment 0 d)) : ¬Active F := by
  have h1 (n : ℕ) : 1 ≤ F (segment 0 (((n+1:ℕ):ℝ)*d)) := by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      let x := ((n+1:ℕ):ℝ)*d
      have hx : 0 < x := by unfold x;positivity
      have hf := (segment_window hd).test
      have h2 := hF.no_drop (segment_window hx).test (hf.slide x) ih
        (h0.trans_eq (hF.shift hf x).symm)
      have he : segment 0 x + slide (segment 0 d) x = segment 0 (x+d) := by
        ext y
        simp only [segment,slide,Pi.add_apply,Set.indicator,Set.mem_Ioc]
        split_ifs <;> norm_num <;> grind
      rw [he] at h2
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact h2
  rintro ⟨z,hz,hz'⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (z/d)
  apply hz'.not_ge
  apply (h1 n).trans
  apply hF.mono (segment_window hz).test (segment_window (show 0 < ((n+1:ℕ):ℝ)*d by positivity)).test
  intro x
  by_cases hx : x ∈ Set.Ioc 0 z
  · have hx' : x ∈ Set.Ioc 0 (((n+1:ℕ):ℝ)*d) :=
      ⟨hx.1,by push_cast;linarith [hx.2,(div_lt_iff₀ hd).mp hn]⟩
    simp only [segment,Set.indicator_of_mem hx,Set.indicator_of_mem hx',le_refl]
  rw [show segment 0 z x = 0 from Set.indicator_of_notMem hx _]
  exact (segment_box _ _).nn _

end Broad

namespace Broad
open PastMap Signed
variable {F G : (ℝ → ℝ) → ℝ} {f v w φ : ℝ → ℝ} {a b c d r R δ ε q C D M e u t : ℝ}

lemma Linked.transfer (hl : Linked h g M F G) (hh : Frame h M e) (hg : Frame g M b)
    (hF : LimitLaw F C) (hG : LimitLaw G D) (hna : ¬Active F) : ¬Active G := by
  rintro ⟨d,hd,hd'⟩
  have hf := (segment_window hd).test
  have h1 : 1 ≤ F (segment 0 d) := le_of_not_gt fun h => hna ⟨_,hd,h⟩
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, M*(t*d) < 1/2 :=
    (show Continuous (fun t => M*(t*d)) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (by norm_num))
  obtain ⟨t,ht,ht',ht1⟩ := (eventually_mem_nhdsWithin.and
    (hs.and ((gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds))).exists
  change 0 < t at ht
  have hw := hf.mul ht.le
  have hm : M*mass (t • segment 0 d) ≤ 1/2 := by
    rw [mass_mul,show mass (segment 0 d) = d from segment_total hd.le]
    exact ht'.le
  obtain ⟨_,hK⟩ := hw.box
  obtain ⟨p,hp⟩ := probe_exists hh.curve hh.bound hK hw.int (hm.trans_lt (by norm_num))
  obtain ⟨s,hs'⟩ := probe_exists hg.curve hg.bound hK hw.int (hm.trans_lt (by norm_num))
  have h2 := h1.trans (hF.mono (hp.test hw) hf (hp.le.trans
    (by simpa using hf.order ht1.le)))
  rw [hl hw hp hs' hm] at h2
  let z := Real.exp (-(1/2))*t
  have hz : 0 < z := mul_pos (Real.exp_pos _) ht
  apply hd'.not_ge
  apply hG.stretch hf hz
  apply h2.trans
  apply hG.mono (hf.mul hz.le) (hs'.test hw)
  intro x
  have h3 := ((hs'.test hw).between (ker_curve hg.curve) (x := x)
    (fun y _ => ⟨(ker_curve hg.curve).nn _,hg.ub _⟩)).2
  have h4 := h3.trans ((mul_le_mul_of_nonneg_left
    ((hs'.test hw).mass_mono hw hs'.le) hg.nn).trans hm)
  rw [ker_future] at h4
  rw [congrFun hs'.eqn x,action]
  change Real.exp (-(1/2))*t*segment 0 d x ≤ _
  rw [mul_assoc,mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg h4)) (hw.nn x)

lemma Linked.exclude (hl : Linked h g M F G) (hh : Frame h M e) (hg : Frame g M b)
    (hF : LimitLaw F C) (hG : LimitLaw G D) (hbe : b < e)
    {y : ℝ} (hy : 0 < y) (hr : 0 < r) (hr' : r < 1)
    (hk : ker h y = e*r) (hm : ker g y = b*r) (ha : Active F ∨ Active G) : False := by
  have h1 := fun u hu hs => hl.flat hh hg hF hG hbe hy hr hr' hk hm (u := u) hu hs
  have hs : ∀ᶠ u : ℝ in 𝓝[>] 0, M*u < 1/2 :=
    (show Continuous (fun u => M*u) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (by norm_num))
  obtain ⟨u,hu,hs'⟩ := (eventually_mem_nhdsWithin.and hs).exists
  obtain ⟨d,t,hd,ht,ht'⟩ := h1 u hu hs'
  have hn := amplitude_nonneg hh.pos (le_of_lt hu)
  have h2 := hF.flat_unit hh.pos hh.nn h1 hn
  have h3 := bar_test y hd
  have h4 := (h2.trans (hF.flat_all hn h3 ht ht' zero_le_one)).trans
    (hF.spot_le hn (h3.mul zero_le_one))
  rw [one_smul,bar,hF.shift ((segment_window hd).test.mul (inv_pos.mpr hd).le)] at h4
  have h5 := hF.inactive hd (hF.stretch (segment_window hd).test (inv_pos.mpr hd) h4)
  exact ha.elim h5 (hl.transfer hh hg hF hG h5)

end Broad

namespace Broad
open PastMap Signed
variable {F G : (ℝ → ℝ) → ℝ} {f v w φ : ℝ → ℝ} {a b c d r R δ ε q C D M e u t : ℝ}

lemma no_scale [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hB : IsBackground P B) (hB' : IsBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g) (hlaw : SameTiming P B h P' B' g)
    (ha : Persistent P B ∨ Persistent P' B')
    (hne : ∃ t, 0 < t ∧ 0 < h t) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (heq : ∀ t, 0 < t → g t = p * h t) : False := by
  obtain ⟨x,hx,ht⟩ := positive_height_of_scale hB.1 hB'.1 hh hg hlaw hne hp.le hp' heq
  obtain ⟨y,δ,hd,hband⟩ := hh.middle_band hx ht
  obtain ⟨hy,h1,h2⟩ := hband y (by simpa using hd)
  have h3 : g ≤ h := by
    intro t
    rcases le_or_gt t 0 with hn|hn
    · rw [hg.2.2.1 _ hn];exact hh.nn _
    rw [heq t hn]
    exact mul_le_of_le_one_left (hh.nn _) hp'.le
  obtain ⟨M,hM⟩ := hh.2.2.2.1
  obtain ⟨C,D,F,G,hF,hG,hl,hactive⟩ := limit_pair hB hB' hh hg h3 hlaw hM ha
  have h4 : factor g*p < factor h := by
    unfold factor
    rw [scaled_area p heq,← Real.exp_log hp,← Real.exp_add,Real.exp_log hp,Real.exp_lt_exp]
    nlinarith [Real.log_lt_sub_one_of_pos hp hp'.ne,hh.subcrit]
  have h5 : Frame h M (factor h*x) :=
    ⟨hh,hM,mul_pos (factor_pos h) hx,ht.const_mul _⟩
  have h6 : Frame g M (factor g*p*x) := by
    refine ⟨hg,fun t => (h3 t).trans (hM t),mul_pos (mul_pos (factor_pos g) hp) hx,?_⟩
    apply (ht.const_mul (factor g*p)).congr'
    filter_upwards [eventually_mem_nhdsWithin] with t h
    rw [ker,heq t h,mul_assoc]
  apply hl.exclude h5 h6 hF hG (mul_lt_mul_of_pos_right h4 hx) hy
    (show 0 < h y / x from div_pos (by linarith) hx) ((div_lt_one hx).mpr h2) _ _ hactive
  · rw [ker,mul_assoc,mul_div_cancel₀ _ hx.ne']
  · rw [ker,heq _ hy,mul_assoc (factor g*p),mul_div_cancel₀ _ hx.ne',mul_assoc]

end Broad
/-- C. Without either activity condition, equality of timing laws still
    determines whether triggering occurs at any positive delay. -/
theorem triggering_iff [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hB : IsBackground P B) (hB' : IsBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g)
    (hlaw : SameTiming P B h P' B' g) :
    (∃ t : ℝ, 0 < t ∧ 0 < h t) ↔ (∃ t : ℝ, 0 < t ∧ 0 < g t) := by
  constructor
  · intro hn
    by_contra hno
    have hg0 := hg.zero_of_inactive hno
    subst g
    exact PastMap.no_zero hB hB' hh hg hlaw hn
  · intro gn
    by_contra hno
    have hh0 := hh.zero_of_inactive hno
    subst h
    exact PastMap.no_zero hB' hB hg hh hlaw.swap gn

/-- B. The same identification holds if either background retains the
    specified chance of activity under every integrable quiet-period weight. -/
theorem identify_of_persistent [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hB : IsBackground P B) (hB' : IsBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g)
    (hlaw : SameTiming P B h P' B' g)
    (hactive : Persistent P B ∨ Persistent P' B') :
    (∀ t : ℝ, 0 < t → h t = g t) ∧ area h = area g ∧
      SameBackground P B P' B' := by
  apply identify_of_eq hB.1 hB'.1 hh hlaw
  have ht := triggering_iff hB hB' hh hg hlaw
  by_cases hn : ∃ t, 0 < t ∧ 0 < h t
  · have hp := proportional_of_same_timing hB.1 hB'.1 hh hg hlaw hn (ht.mp hn)
    by_cases hs : SmallInitialAverage h
    · exact hh.ext_pos hg (identify_of_small_initial_average hB.1 hB'.1 hh hg hlaw hs hn).1
    apply hh.eq_of_scaled_area hg hn hp
    obtain ⟨p, hp, he⟩ := hp
    rcases lt_trichotomy p 1 with hlt | h1 | hgt
    · exact (Broad.no_scale hB hB' hh hg hlaw hactive hn hp hlt he).elim
    · rw [scaled_area p he, h1, one_mul]
    · have hrev : ∀ t, 0 < t → h t = p⁻¹ * g t := by
        intro t ht'
        rw [he t ht', inv_mul_cancel_left₀ hp.ne']
      have hlt : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
      exact (Broad.no_scale hB' hB hg hh hlaw.swap hactive.symm (ht.mp hn)
        (inv_pos.mpr hp) hlt hrev).elim
  · rw [hh.zero_of_inactive hn, hg.zero_of_inactive (mt ht.mpr hn)]

/-- A. A positive floor in either model suffices to recover the whole
    triggering curve, its area and the background interval laws. -/
theorem identify_of_positive_floor [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hB : IsBackground P B) (hB' : IsBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g)
    (hlaw : SameTiming P B h P' B' g)
    (hfloor : PositiveFloor P B ∨ PositiveFloor P' B') :
    (∀ t : ℝ, 0 < t → h t = g t) ∧ area h = area g ∧
      SameBackground P B P' B' := by
  exact identify_of_persistent hB hB' hh hg hlaw
    (hfloor.imp (fun h => h.persistent hB.1) (fun h => h.persistent hB'.1))

end QuakeTiming
