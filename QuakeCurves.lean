module
public import Mathlib
public import QuakeTiming
public import QuakeMoments
@[expose] public section
noncomputable section

namespace QuakeCurves

open QuakeTiming MeasureTheory

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- At almost every time the background rate has a finite moment of order m. -/
def FiniteMoment (m : ℕ) (P : Measure Ω) (B : Ω → ℝ → ℝ) : Prop :=
  ∀ᵐ s ∂(volume : Measure ℝ), Integrable (fun ω => (B ω s) ^ m) P

/-- The curve is positive at every positive delay and its logarithm is convex
    there. -/
def IsLogConvex (h : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 < t → 0 < h t) ∧
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t => Real.log (h t))

/-- Exponential triggering with area n and decay rate b. -/
def exponentialCurve (n b t : ℝ) : ℝ :=
  if 0 < t then n * (b * Real.exp (-(b * t))) else 0

/-- Modified Omori triggering with area n, exponent a and time offset c. For
    positive delays this is a constant multiple of (c + t)^(-a). -/
def omoriCurve (n a c t : ℝ) : ℝ :=
  if 0 < t then n * ((a - 1) / c * (1 + t / c) ^ (-a)) else 0

/-- The average of the curve over the delays from zero to l is as small as we
    like for suitable arbitrarily small l. This holds if the curve tends to
    zero at zero delay, in particular if there is a positive minimum delay. -/
def StartsFromZero (h : ℝ → ℝ) : Prop :=
  ∀ ε δ : ℝ, 0 < ε → 0 < δ →
    ∃ l : ℝ, 0 < l ∧ l ≤ δ ∧ (∫ r in Set.Ioc (0 : ℝ) l, h r) ≤ ε * l

variable {P : Measure Ω} {P' : Measure Ω'}
variable {B : Ω → ℝ → ℝ} {B' : Ω' → ℝ → ℝ}
variable {h g : ℝ → ℝ}

open Filter Topology QuakeMoments QuakeMoments.Filters

/-! ## Model and pair estimates for a finite moment of order N

These are the order-dependent parts of QuakeMoments.Filters. The energy,
regular times and signed pulses retain their original definitions. -/

section
variable {N : ℕ} [Fact (2 ≤ N)]

lemma order_two (N : ℕ) [Fact (2 ≤ N)] : 2 ≤ (N : ENNReal) := by
  exact_mod_cast (Fact.out : 2 ≤ N)

lemma order_one (N : ℕ) [Fact (2 ≤ N)] : 1 ≤ (N : ENNReal) := le_trans (by norm_num) (order_two N)
lemma order_pos (N : ℕ) [Fact (2 ≤ N)] : 0 < N := lt_of_lt_of_le (by decide : 0 < 2) Fact.out
lemma order_ne (N : ℕ) [Fact (2 ≤ N)] : (N : ENNReal) ≠ 0 := by exact_mod_cast (order_pos N).ne'

section
variable {R Q : ℝ → ℝ} {s e b p : ℝ} {t : ℕ → ℝ}
structure ModelN (N : ℕ) (P : Measure Ω) (B : Ω → ℝ → ℝ) {h R : ℝ → ℝ}
    (r : Resolvent h R) (e b : ℝ) : Prop where
  bg : IsBackground P B
  moment : FiniteMoment N P B
  height : 0 < e
  initial : Tendsto h (𝓝[>] 0) (𝓝 e)
  mean : Mean P B (intensity r B) b
  start : RateTime P B 0

variable {r : Resolvent h R} {q : Resolvent g Q}

namespace ModelN
variable [IsProbabilityMeasure P] (d : ModelN N P B r e b)
include d

lemma lpN (hx : RateTime P B s) : MemLp (fun ω => intensity r B ω s) N P := by
  simpa using intensity_lp d.bg.1 (order_pos N) d.moment hx r

lemma lp (hx : RateTime P B s) : MemLp (fun ω => intensity r B ω s) 2 P :=
  (d.lpN hx).mono_exponent (order_two N)

lemma increment_lp (hx : RateTime P B s) : MemLp (delta (intensity r B) s) N P :=
  (d.lpN hx).sub (d.lpN d.start)

lemma data (hx : RateTime P B s) : Ray.PairData P B r e b s :=
  ⟨d.bg.1,d.height,d.initial,d.mean,d.start,hx,d.lp d.start,d.lp hx⟩

lemma energy_eq (hx : RateTime P B s) :
    energy P (intensity r B) R b s = 2 * (Ray.pairValue P (intensity r B) R 0 b -
      Ray.pairValue P (intensity r B) R s b + b * R s) := by
  have hs : RateTime P B (0+s) := by rwa [zero_add]
  have hh := shift_mu d.bg.1 r d.start d.start hs hs
    (f := fun u _ => u^2) (measurable_fst.pow_const _)
  rw [zero_add] at hh
  unfold energy
  rw [changeSq_eq r]
  unfold square delta Ray.pairValue
  rw [square_sub (d.lp d.start) (d.lp hx)]
  simp only [square,← hh,r.off 0 le_rfl,add_zero,← sq]
  ring

omit [IsProbabilityMeasure P] [Fact (2 ≤ N)] in
lemma energy_nn (s : ℝ) : 0 ≤ energy P (intensity r B) R b s :=
  add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (mul_nonneg d.mean.pos.le (integral_nonneg fun _ => sq_nonneg _))

lemma energy_limit (hs : ∀ n, RateTime P B (t n)) (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => energy P (intensity r B) R b (t n)) atTop (𝓝 0) := by
  have hi : ∀ᵐ x : ℝ, Integrable (fun ω => B ω x ^ 2) P := by
    filter_upwards [ae_rate_time d.bg.1] with x hx
    exact (memLp_two_iff_integrable_sq (rate_meas d.bg.1 x).aestronglyMeasurable).mp
      ((rate_lp d.bg.1 (order_pos N) d.moment hx).mono_exponent (order_two N))
  have hh := intensity_shift d.bg.1 r (by decide : 0 < 2) hi d.start hs ht
  simpa only [energy,square,delta,sq_abs,mul_zero,add_zero] using hh.add ((changeSq_limit r ht).const_mul b)

lemma pair_limit (hs : ∀ n, RateTime P B (t n)) (hp : ∀ n, 0 < t n)
    (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => Ray.pairValue P (intensity r B) R (t n) b) atTop
      (𝓝 (Ray.pairValue P (intensity r B) R 0 b + b * e)) := by
  have hl := (r.initial d.initial).comp (tendsto_nhdsWithin_iff.mpr
    ⟨ht,Eventually.of_forall hp⟩)
  have hh := (((hl.const_mul b).const_add (Ray.pairValue P (intensity r B) R 0 b)).sub
    ((d.energy_limit hs ht).div_const 2))
  rw [zero_div,sub_zero] at hh
  apply hh.congr
  intro n
  dsimp only [Function.comp_apply]
  rw [d.energy_eq (hs n)]
  ring

end ModelN

omit [Fact (2 ≤ N)] in
lemma moment_shiftN (hm : FiniteMoment N P B) (a : ℝ) : FiniteMoment N P (translate B a) :=
  (measurePreserving_add_right volume a).quasiMeasurePreserving.ae hm

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

omit [Fact (2 ≤ N)] in
lemma make_modelN (hB : IsBackground P B) (hm : FiniteMoment N P B)
    (hh : IsCurve h) (he : 0 < e) (ht : Tendsto h (𝓝[>] 0) (𝓝 e))
    (h0 : RateTime P B 0) : ∃ R, ∃ r : Resolvent h R, ∃ b, ModelN N P B r e b := by
  obtain ⟨R,r⟩ := Resolvent.exists_density hh
  obtain ⟨β,hβ⟩ := background_mean hB.1
  exact ⟨R,r,_,hB,hm,he,ht,intensity_mean hB.1 r hβ,h0⟩

variable {r : Resolvent h R} {q : Resolvent g Q}

structure MatchN (N : ℕ) (P : Measure Ω) (B : Ω → ℝ → ℝ) (P' : Measure Ω') (B' : Ω' → ℝ → ℝ)
    {h R g Q : ℝ → ℝ} (r : Resolvent h R) (q : Resolvent g Q) (p e b : ℝ)
    (t : ℕ → ℝ) : Prop where
  larger : ModelN N P B r e b
  smaller : ModelN N P' B' q (p*e) b
  positive : 0 < p
  less : p < 1
  factor : ∀ x, 0 < x → g x = p*h x
  law : SameTiming P B h P' B' g
  origin : Good P B 0 ∧ Good P' B' 0
  ends : ∀ n, Good P B (t n) ∧ Good P' B' (t n)
  delays : ∀ n, 0 < t n
  limit : Tendsto t atTop (𝓝 0)

lemma make_matchN (hB : IsBackground P B) (hB' : IsBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g) (hlaw : SameTiming P B h P' B' g)
    (hm : FiniteMoment N P B) (hm' : FiniteMoment N P' B')
    (hp : 0 < p) (hp' : p < 1) (heq : ∀ x, 0 < x → g x = p*h x)
    (he : 0 < e) (ht : Tendsto h (𝓝[>] 0) (𝓝 e))
    (hd : ∀ n, 0 < t n) (hl : Tendsto t atTop (𝓝 0)) :
    ∃ a R Q, ∃ r : Resolvent h R, ∃ q : Resolvent g Q, ∃ b,
      MatchN N P (translate B a) P' (translate B' a) r q p e b t := by
  obtain ⟨a,h0,hs⟩ := good_origin hB hB' t
  have hg' : Tendsto g (𝓝[>] 0) (𝓝 (p*e)) :=
    (ht.const_mul p).congr' (eventually_mem_nhdsWithin.mono fun x hx => (heq x hx).symm)
  obtain ⟨R,r,b,d⟩ := make_modelN (hB.translate_by a) (moment_shiftN hm _) hh he ht h0.1.1
  obtain ⟨Q,q,b',d'⟩ := make_modelN (hB'.translate_by a) (moment_shiftN hm' _) hg
    (mul_pos hp he) hg' h0.2.1
  have he' := (Ray.pair_identity (d.data (hs 0).1.1) (d'.data (hs 0).2.1)
    (hlaw.translate_by a) (hd 0)).1
  subst b'
  exact ⟨a,R,Q,r,q,b,d,d',hp,hp',heq,hlaw.translate_by a,h0,hs,hd,hl⟩

end
section
variable {R Q : ℝ → ℝ} {s e b p : ℝ} {t : ℕ → ℝ}
variable {r : Resolvent h R} {q : Resolvent g Q}

namespace MatchN

variable (d : MatchN N P B P' B' r q p e b t)
include d

omit [Fact (2 ≤ N)] in
lemma pos (n : ℕ) : 0 < total P B P' B' r q b (t n) :=
  add_pos_of_pos_of_nonneg (d.delays n) (add_nonneg
    (d.larger.energy_nn _) (d.smaller.energy_nn _))

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma small : Tendsto (fun n => total P B P' B' r q b (t n)) atTop (𝓝 0) := by
  have h1 := d.larger.energy_limit (fun n => (d.ends n).1.1) d.limit
  have h2 := d.smaller.energy_limit (fun n => (d.ends n).2.1) d.limit
  simpa only [total,add_zero] using d.limit.add (h1.add h2)

lemma at_zero : Ray.pairValue P (intensity r B) R 0 b + b * e =
    Ray.pairValue P' (intensity q B') Q 0 b + b * (p*e) := by
  have h1 := d.larger.pair_limit (fun n => (d.ends n).1.1) d.delays d.limit
  have h2 := d.smaller.pair_limit (fun n => (d.ends n).2.1) d.delays d.limit
  exact tendsto_nhds_unique (h1.congr fun n => (Ray.pair_identity
    (d.larger.data (d.ends n).1.1) (d.smaller.data (d.ends n).2.1) d.law (d.delays n)).2) h2

lemma at_time (hs : 0 < s) (ha : RateTime P B s) (hb : RateTime P' B' s) :
    2*b * (R s - Q s - (1-p)*e) =
      energy P (intensity r B) R b s - energy P' (intensity q B') Q b s := by
  rw [d.larger.energy_eq ha,d.smaller.energy_eq hb,
    (Ray.pair_identity (d.larger.data ha) (d.smaller.data hb) d.law hs).2]
  linarith only [d.at_zero]

lemma gap_bound (n : ℕ) :
    |R (t n) - Q (t n) - (1-p)*e| ≤ (2*b)⁻¹ * total P B P' B' r q b (t n) := by
  have hb := d.larger.mean.pos
  have hb' : 0 < 2*b := by positivity
  rw [le_inv_mul_iff₀ hb',← abs_of_pos hb',← abs_mul,d.at_time (d.delays n)
    (d.ends n).1.1 (d.ends n).2.1,total]
  have h1 := d.larger.energy_nn (t n)
  have h2 := d.smaller.energy_nn (t n)
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg h1,abs_of_nonneg h2]
                                exact le_add_of_nonneg_left (d.delays n).le)

lemma height_bound : ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
    |e - h (t n)| ≤ K * total P B P' B' r q b (t n) := by
  let c := e^2 - (p*e)^2
  have ht : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨d.limit,Eventually.of_forall d.delays⟩
  have hl := ((r.slope d.larger.initial).sub (q.slope d.smaller.initial)).comp ht
  have hb := d.larger.mean.pos
  have hp := sub_pos.mpr d.less
  refine ⟨(1+|c|+(2*b)⁻¹)/(1-p),by positivity,?_⟩
  filter_upwards [hl.eventually (Metric.ball_mem_nhds c one_pos)] with n hn
  change dist ((R (t n) - h (t n))/t n - (Q (t n) - g (t n))/t n) c < 1 at hn
  rw [Real.dist_eq,← sub_div] at hn
  have ht' := d.delays n
  have hz := (abs_sub_abs_le_abs_sub _ _).trans hn.le
  rw [abs_div,abs_of_pos ht'] at hz
  have hz' := (div_le_iff₀ ht').mp (sub_le_iff_le_add.mp hz)
  rw [d.factor _ ht'] at hz'
  have hu : t n ≤ total P B P' B' r q b (t n) :=
    le_add_of_nonneg_right (add_nonneg (d.larger.energy_nn _) (d.smaller.energy_nn _))
  rw [div_mul_eq_mul_div,le_div_iff₀ hp,← abs_of_pos hp,← abs_mul]
  have hh := hz'.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [show (e - h (t n)) * (1-p) =
    (R (t n) - h (t n) - (Q (t n) - p*h (t n))) -
    (R (t n) - Q (t n) - (1-p)*e) by ring,add_mul (1+|c|)]
  exact (abs_sub _ _).trans (add_le_add hh (d.gap_bound n))

end MatchN

variable {x : ℝ}

variable [IsProbabilityMeasure P]

lemma ModelN.corr (d : ModelN N P B r e b)
    (hs : RateTime P B s) (hx : RateTime P B x) (hx' : RateTime P B (x+s)) :
    |(∫ ω, intensity r B ω 0 * intensity r B ω (x+s) ∂P) -
      (∫ ω, intensity r B ω 0 * intensity r B ω x ∂P)| ≤
      √(square P (fun ω => intensity r B ω 0)) * √(square P (delta (intensity r B) s)) := by
  have h := corr_change (d.lp d.start) (d.lp hx) (d.lp hx')
  have hx0 : RateTime P B (0+x) := by rwa [zero_add]
  have hsx : RateTime P B (s+x) := by rwa [add_comm]
  have he := shift_mu d.bg.1 r d.start hs hx0 hsx
    (f := fun u v => (v-u)^2) (by unfold Function.uncurry; fun_prop)
  rw [zero_add,add_comm s x] at he
  unfold square delta
  rw [he]
  exact h

lemma ModelN.pair_change (d : ModelN N P B r e b)
    (hs : RateTime P B s) (hx : RateTime P B x) (hx' : RateTime P B (x+s))
    {T : ℝ} (hT : energy P (intensity r B) R b s ≤ T) :
    |Ray.pairValue P (intensity r B) R (x+s) b - Ray.pairValue P (intensity r B) R x b -
      b*(R (x+s)-R x)| ≤ bound P (intensity r B) R b * √T := by
  have hb := d.mean.pos
  have h1 : square P (delta (intensity r B) s) ≤ T :=
    le_trans (le_add_of_nonneg_right (mul_nonneg hb.le (integral_nonneg fun _ => sq_nonneg _))) hT
  have h2 : b * changeSq R s ≤ T :=
    le_trans (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)) hT
  have hh := Real.sqrt_le_sqrt h2
  rw [Real.sqrt_mul hb.le] at hh
  unfold Ray.pairValue bound
  rw [add_sub_add_comm,← mul_sub,add_sub_assoc,← mul_sub,add_sub_add_comm,
    add_sub_cancel_left,add_mul]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · exact (d.corr hs hx hx').trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) (Real.sqrt_nonneg _))
  rw [abs_mul,abs_of_pos hb]
  refine (mul_le_mul_of_nonneg_left (spatial_corr r x s) hb.le).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left hh
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  rw [mul_mul_mul_comm,Real.mul_self_sqrt hb.le]

variable [IsProbabilityMeasure P']

lemma MatchN.diff_bound (d : MatchN N P B P' B' r q p e b t) (n : ℕ) (hx : 0 < x) :
    |(R (x+t n)-R x) - (Q (x+t n)-Q x)| ≤
      (bound P (intensity r B) R b + bound P' (intensity q B') Q b) / b *
        √(total P B P' B' r q b (t n)) := by
  let T := total P B P' B' r q b (t n)
  have h1 : energy P (intensity r B) R b (t n) ≤ T := by
    unfold T total
    linarith [d.delays n,d.smaller.energy_nn (t n)]
  have h2 : energy P' (intensity q B') Q b (t n) ≤ T := by
    unfold T total
    linarith [d.delays n,d.larger.energy_nn (t n)]
  have hg := (ae_rate_time d.larger.bg.1).and (ae_rate_time d.smaller.bg.1)
  have hc {h R : ℝ → ℝ} (r : Resolvent h R) : ContinuousAt (fun y => R (y+t n) - R y) x :=
    ((r.cont.continuousAt (isOpen_Ioi.mem_nhds (add_pos hx (d.delays n)))).comp (f := fun y => y+t n)
      (continuousAt_id.add_const (t n))).sub (r.cont.continuousAt (isOpen_Ioi.mem_nhds hx))
  have hf := ((hc r).sub (hc q)).abs
  by_contra! hbad
  have hd := Measure.dense_of_ae (hg.and
    ((measurePreserving_add_right volume (t n)).quasiMeasurePreserving.ae hg))
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp (hd x) _
    (inter_mem (lt_mem_nhds hx) (hf.eventually (lt_mem_nhds hbad)))
  have hy0 : 0 < y := hy.1
  obtain ⟨⟨ha,hb⟩,ha',hb'⟩ := hy'
  have ha1 := d.larger.pair_change (d.ends n).1.1 ha ha' h1
  have hb1 := d.smaller.pair_change (d.ends n).2.1 hb hb' h2
  rw [(Ray.pair_identity (d.larger.data ha) (d.smaller.data hb) d.law hy0).2,
    (Ray.pair_identity (d.larger.data ha') (d.smaller.data hb') d.law
      (add_pos hy0 (d.delays n))).2] at ha1
  apply (not_le_of_gt hy.2)
  have hpos := d.larger.mean.pos
  change |(R (y+t n)-R y) - (Q (y+t n)-Q y)| ≤ _
  rw [div_mul_eq_mul_div,le_div_iff₀ hpos,mul_comm _ b,add_mul]
  rw [← abs_of_pos hpos,← abs_mul,abs_of_pos hpos]
  have h3 := (abs_sub _ _).trans (add_le_add ha1 hb1)
  rw [← abs_neg]
  convert h3 using 2
  ring

end
section
variable {R Q : ℝ → ℝ} {x s e b p : ℝ} {t : ℕ → ℝ}
variable {r : Resolvent h R} {q : Resolvent g Q}

namespace MatchN

variable (d : MatchN N P B P' B' r q p e b t)
include d

omit [Fact (2 ≤ N)] in
lemma spatial (n : ℕ) :
    √(changeSq R (t n)) + √(changeSq Q (t n)) ≤
      (2 * √b⁻¹) * √(total P B P' B' r q b (t n)) := by
  have hb := d.larger.mean.pos
  have ha := d.larger.energy_nn (t n)
  have hc := d.smaller.energy_nn (t n)
  have hl : b*changeSq R (t n) ≤ energy P (intensity r B) R b (t n) :=
    le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)
  have hr : b*changeSq Q (t n) ≤ energy P' (intensity q B') Q b (t n) :=
    le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)
  let T := total P B P' B' r q b (t n)
  have hs (a : ℝ) (hh : b*a ≤ T) : √a ≤ √b⁻¹ * √T := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt ((le_inv_mul_iff₀ hb).mpr hh)
  rw [mul_assoc,two_mul]
  exact add_le_add (hs _ (by unfold T total; linarith [d.delays n]))
    (hs _ (by unfold T total; linarith [d.delays n]))

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma moduli : ∃ K : ℝ, 0 < K ∧ ∀ n x, 0 < x →
    |R (x+t n)-R x| + |Q (x+t n)-Q x| + |h (x+t n)-h x| ≤
      K * √(total P B P' B' r q b (t n)) := by
  let A := (bound P (intensity r B) R b + bound P' (intensity q B') Q b) / b
  let C := 2 * √b⁻¹
  let K := (A + √(square volume g)*C)/(1-p)
  have hp := sub_pos.mpr d.less
  have hb := d.larger.mean.pos
  have ha : 0 ≤ A := by unfold A bound; positivity
  have hc : 0 ≤ C := by unfold C; positivity
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨1 + 3*K + A + √(square volume h)*C,by positivity,fun n x hx => ?_⟩
  let T := √(total P B P' B' r q b (t n))
  have h1 := d.diff_bound n hx
  have h2 := mod_recover r q d.factor x (t n)
  rw [abs_of_pos hp] at h2
  have hr : |R (x+t n) - R x| ≤ K*T := by
    unfold K
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm _ (1-p),add_mul,mul_assoc]
    exact h2.trans (add_le_add h1 (mul_le_mul_of_nonneg_left (d.spatial n) (Real.sqrt_nonneg _)))
  have hq : |Q (x+t n) - Q x| ≤ K*T + A*T :=
    (abs_sub_le (Q (x+t n)) (Q x + (R (x+t n)-R x)) (Q x)).trans (by
      rw [add_sub_cancel_left,show Q (x+t n) - (Q x + (R (x+t n)-R x)) =
        -((R (x+t n)-R x)-(Q (x+t n)-Q x)) by ring,abs_neg,add_comm]
      exact add_le_add hr h1)
  have hh : |h (x+t n) - h x| ≤ K*T + √(square volume h)*(C*T) :=
    (mod_curve r x (t n)).trans (add_le_add hr (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (d.spatial n)) (Real.sqrt_nonneg _)))
  have ht : 0 ≤ T := Real.sqrt_nonneg _
  change _ ≤ _ * T
  linarith only [hr,hq,hh,ht]

end MatchN

end
open QuakeMoments.Certificate
section
variable {R Q : ℝ → ℝ} {s e b p : ℝ} {t : ℕ → ℝ}
variable {r : Resolvent h R} {q : Resolvent g Q}

namespace MatchN

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']
variable (d : MatchN N P B P' B' r q p e b t)
include d

lemma second :
    Vanishes atTop (fun n => discrepancy p e h
      (profile P (intensity r B) R b e) (profile P' (intensity q B') Q b e) (t n) 2) := by
  let V := profile P (intensity r B) R b e
  let U := profile P' (intensity q B') Q b e
  have he := d.larger.height
  have hb := d.larger.mean.pos
  have ht : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨d.limit,Eventually.of_forall d.delays⟩
  have hc := ((cross_limit r d.larger.initial).sub (cross_limit q d.smaller.initial)).comp ht
  have hl := ((r.slope d.larger.initial).sub (q.slope d.smaller.initial)).comp ht
  have hm := (((hl.const_mul 2).sub hc).div_const (e^2)).const_add (-1+p^2)
  rw [show -1+p^2 + (2*(e^2-(p*e)^2) - (e^2-(p*e)^2))/e^2 = 0 by field_simp; ring] at hm
  have hh : Tendsto (fun n => residual p (t n) ((1-h (t n)/e)/e) (V (t n)) (U (t n)) 2 / t n)
      atTop (𝓝 0) := by
    apply hm.congr
    intro n
    dsimp only [Function.comp_apply]
    rw [d.factor _ (d.delays n)]
    apply Eq.symm
    apply second_algebra (d.delays n) he hb
    rw [d.at_time (d.delays n) (d.ends n).1.1 (d.ends n).2.1,
      profile_energy r P _ hb he,profile_energy q P' _ hb he]
  have hm2 := hh.norm
  rw [norm_zero] at hm2
  apply squeeze_zero_norm _ hm2
  intro n
  have hn : t n ≤ scale (t n) (V (t n)) (U (t n)) :=
    le_add_of_nonneg_right (add_nonneg (profile_nn _ _ _ hb _ _) (profile_nn _ _ _ hb _ _))
  have hp := d.delays n
  change ‖_ / scale (t n) (V (t n)) (U (t n))‖ ≤ _
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_div,abs_of_pos hp,
    abs_of_pos (hp.trans_le hn)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hp hn

end MatchN

namespace MatchN

variable (d : MatchN N P B P' B' r q p e b t)
include d

omit [Fact (2 ≤ N)] in
lemma scale_transfer {f : ℕ → ℝ}
    (hf : Vanishes atTop (fun n => f n / total P B P' B' r q b (t n))) :
    Vanishes atTop (fun n => f n /
      scale (t n) (profile P (intensity r B) R b e (t n)) (profile P' (intensity q B') Q b e (t n))) := by
  let K := 1 + b*(e^2 + r.box.choose^2 + q.box.choose^2)
  have hb := d.larger.mean.pos
  have hk : 0 < K := by unfold K; positivity
  unfold Vanishes at hf
  have hlim := hf.norm.const_mul K
  rw [norm_zero,mul_zero] at hlim
  apply squeeze_zero_norm _ hlim
  intro n
  let V := profile P (intensity r B) R b e (t n)
  let U := profile P' (intensity q B') Q b e (t n)
  have ha : 0 ≤ V 2 := profile_nn _ _ _ hb _ _
  have hc : 0 ≤ U 2 := profile_nn _ _ _ hb _ _
  have hs := d.delays n
  have hd : 0 < scale (t n) V U := add_pos_of_pos_of_nonneg hs (add_nonneg ha hc)
  have h : total P B P' B' r q b (t n) ≤ K * scale (t n) V U := by
    rw [total,profile_energy r P _ hb d.larger.height,profile_energy q P' _ hb d.larger.height]
    change t n + (b * (e^2 * V 2 + _) + b * (e^2 * U 2 + _)) ≤ _
    have hu := add_nonneg ha hc
    have h1 := mul_le_mul_of_nonneg_left (crossing_upper r hs) hb.le
    have h2 := mul_le_mul_of_nonneg_left (crossing_upper q hs) hb.le
    unfold K scale
    linarith only [h1,h2,hu,mul_nonneg (mul_nonneg hb.le (sq_nonneg e)) hs.le,
      mul_nonneg (mul_nonneg hb.le (sq_nonneg r.box.choose)) hu,
      mul_nonneg (mul_nonneg hb.le (sq_nonneg q.box.choose)) hu]
  change ‖f n / scale (t n) V U‖ ≤ _
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_div,abs_of_pos hd,abs_of_pos (d.pos n),
    ← mul_div_assoc,div_le_div_iff₀ hd (d.pos n),mul_comm K |f n|,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

end MatchN
end
section
def OddDecayN (N : ℕ) (P : Measure Ω) (X : Ω → ℝ → ℝ) (t T : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, 3 ≤ j → j ≤ N → Odd j →
    Tendsto (fun n => (∫ ω, delta X (t n) ω ^ j ∂P) / T n) atTop (𝓝 0)

variable {R Q : ℝ → ℝ} {e b p : ℝ} {t T : ℕ → ℝ}
variable {r : Resolvent h R} {q : Resolvent g Q}

omit [Fact (2 ≤ N)] in
lemma projectOdd {X : Ω → ℝ → ℝ} (hv : OddDecayN N P X t T)
    (R : ℝ → ℝ) (b e k : ℝ) (d : ℕ → ℝ) {i : ℕ} (hi : i ≤ N) :
    Vanishes atTop (fun n =>
      (pulse k (t n) (d n) (higherMoments (profile P X R b e (t n))) i -
       pulse k (t n) (d n) (evenMoments (profile P X R b e (t n))) i) / T n) := by
  simp only [pulse,add_sub_add_left_eq_sub]
  apply falling_limit (v := fun n => higherMoments (profile P X R b e (t n)))
    (u := fun n => evenMoments (profile P X R b e (t n)))
  intro j _ hj
  by_cases h : 2 ≤ j ∧ j%2 ≠ 0
  · have h3 : 3 ≤ j := by omega
    have he : Odd j := Nat.odd_iff.mpr (by omega)
    have hh := ((hv j h3 (by omega) he).div_const (e^j)).div_const b
    simp only [zero_div] at hh
    apply Tendsto.congr _ hh
    intro n
    simp only [higherMoments,evenMoments,h.1,h.2,and_false,
      ite_true,ite_false,sub_zero,profile,moments,D,div_pow,integral_div,
      show j ≠ 2 by omega,add_zero]
    ring
  have he (v : ℕ → ℝ) : higherMoments v j = evenMoments v j := by
    unfold higherMoments evenMoments
    split_ifs <;> first | rfl | omega
  simp only [he,sub_self,zero_div]
  exact tendsto_const_nhds

def PureN (N : ℕ) (P : Measure Ω) (B : Ω → ℝ → ℝ) (P' : Measure Ω') (B' : Ω' → ℝ → ℝ)
    {h R g Q : ℝ → ℝ} (r : Resolvent h R) (q : Resolvent g Q)
    (p e b : ℝ) (t : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, 3 ≤ i → i ≤ N →
    Vanishes atTop (fun n =>
      (pulse 1 (t n) ((1-h (t n)/e)/e)
        (higherMoments (profile P (intensity r B) R b e (t n))) i -
       pulse p (t n) ((1-h (t n)/e)/e)
        (higherMoments (profile P' (intensity q B') Q b e (t n))) i) /
          total P B P' B' r q b (t n))

end

/-! ## Pure coefficients through order N

At degree j the random bound is in L^(N/j). Equality on nonnegative
rays extends to signed coefficients by polynomial continuation. -/

open QuakeMoments.Jets
section
open Filters

variable {R Q : ℝ → ℝ} {r : Resolvent h R} {q : Resolvent g Q}
variable {s e b : ℝ}

lemma holder_degreeN (j : ℕ) :
    ENNReal.HolderTriple N (N / ((j:ENNReal)+1)) (N / ((j:ENNReal)+1+1)) := by
  constructor
  rw [ENNReal.inv_div (.inr (by simp)) (.inr (order_ne N)),
    ENNReal.inv_div (.inr (by simp)) (.inr (order_ne N)),add_comm,← one_div,ENNReal.div_add_div_same]

lemma power_lpN {Z : ℕ → Ω → ℝ} (hz : ∀ n, MemLp (Z n) N P) (j n : ℕ) :
    MemLp (positivePower (· * ·) Z j n) (N/((j:ENNReal)+1)) P := by
  induction j generalizing n with
  | zero => simpa [positivePower] using hz n
  | succ j ih =>
    have := holder_degreeN (N := N) j
    rw [Nat.cast_succ,positivePower,conv]
    apply memLp_finsetSum'
    intro i hi
    exact (hz _).mul (ih _)

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma transform_integrableN {Z : ℕ → Ω → ℝ} (hz : ∀ n, MemLp (Z n) N P)
    {n : ℕ} (hn : n ≤ N) : Integrable (transform Z n) P := by
  refine Integrable.sub ?_ ((hz _).integrable (order_one N))
  unfold tail
  apply integrable_finsetSum'
  intro i hi
  rw [Finset.mem_range] at hi
  apply Integrable.smul
  apply (power_lpN (Z := -Z) (fun j => (hz j).neg) (i+1) n).integrable
  rw [ENNReal.le_div_iff_mul_le (.inr (order_ne N)) (.inr (by norm_num)),one_mul]
  exact_mod_cast (show i+1+1 ≤ N by omega)

lemma pairOp_lpN (hB : IsStationaryBackground P B) (hm : FiniteMoment N P B)
    (r : Resolvent h R) (f : Density) : MemLp (pairOp (intensity r B) f) N P := by
  apply (memLp_congr_ae (pairOp_ae hB r f)).mpr
  rw [intensity_eq]
  apply (memLp_congr_ae ((action_dual hB (S r) f).mono fun _ h => h.2)).mpr
  exact test_lp hB (order_pos N) hm
    ((S r).toProd.1 • f + star (S r).toProd.2 * f)

lemma exponent_lpN (d : ModelN N P B r e b) (hs : RateTime P B s) (f : Density) (w : State)
    (n : ℕ) : MemLp (exponent (intensity r B) s f w n) N P :=
  (((d.lpN d.start).const_mul (w.early n)).add ((d.lpN hs).const_mul (w.late n))).add
    (pairOp_lpN d.bg.1 d.moment r _)

lemma coeff_pathN (d : ModelN N P B r e b) (hs : RateTime P B s)
    {u v : ℝ → ℝ} {f : ℝ → Density} (hu : Path u) (hv : Path v) (hf : Path f)
    {n : ℕ} (hn : n ≤ N) :
    Path (fun t => coeff P B r s e (u t) (v t) (f t) n) := by
  let w t := solution r s e (u t) (v t) (f t)
  let Z t := exponent (intensity r B) s (f t) (w t)
  have hw : StatePath w := solution_path r s e hu hv hf
  have hz := transform_path (Z := Z) (exponent_path (intensity r B) s hf hw) n
  exact hz.integrate (fun t => transform_integrableN (exponent_lpN d hs _ _) hn)

end

section
open Filters

def EqualOnRaysN (N : ℕ) (P : Measure Ω) (B : Ω → ℝ → ℝ) (P' : Measure Ω') (B' : Ω' → ℝ → ℝ)
    {h R g Q : ℝ → ℝ} (r : Resolvent h R) (q : Resolvent g Q) (s e e' : ℝ) :=
  ∀ (u v : ℝ) (f : Density) (_ : 0 ≤ u) (_ : 0 ≤ v) (_ : ∀ x, 0 ≤ f.val x)
    (n : ℕ), 1 ≤ n → n ≤ N →
    coeff P B r s e u v f n = coeff P' B' q s e' u v f n

def EqualN (N : ℕ) (P : Measure Ω) (B : Ω → ℝ → ℝ) (P' : Measure Ω') (B' : Ω' → ℝ → ℝ)
    {h R g Q : ℝ → ℝ} (r : Resolvent h R) (q : Resolvent g Q) (s e e' : ℝ) :=
  ∀ (u v : ℝ) (f : Density) (n : ℕ), 1 ≤ n → n ≤ N →
    coeff P B r s e u v f n = coeff P' B' q s e' u v f n

variable {R Q : ℝ → ℝ} {s e e' b b' : ℝ} {r : Resolvent h R} {q : Resolvent g Q}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- Extend along the single polynomial path from the signed direction to
that direction plus t times its absolute value. -/
lemma signedN (d : ModelN N P B r e b) (d' : ModelN N P' B' q e' b')
    (hs : RateTime P B s) (hs' : RateTime P' B' s)
    (h : EqualOnRaysN N P B P' B' r q s e e') : EqualN N P B P' B' r q s e e' := by
  intro u v f n hn hk
  let U (x t : ℝ) := x + t*|x|
  let F (t : ℝ) := f + t • magnitude f
  have hu x : Path (U x) := (Path.const x).add (Path.const |x|).param
  have hf : Path F := (Path.const f).add (Path.const (magnitude f)).param
  have hh x t (ht : 1 ≤ t) : 0 ≤ U x t := by
    have ha := le_mul_of_one_le_left (abs_nonneg x) ht
    unfold U
    linarith [neg_le_abs x]
  have he := Jets.Path.extend (coeff_pathN d hs (hu u) (hu v) hf hk)
    (coeff_pathN d' hs' (hu u) (hu v) hf hk) (fun t ht =>
      h _ _ _ (hh u t ht) (hh v t ht) (fun x => hh (f.val x) t ht) n hn hk)
  simpa [F,U] using congrFun he 0

end

section
def randomN (N : ℕ) [Fact (2 ≤ N)] (P : Measure Ω) : Bounds Ω where
  atPts := ae P
  valid n f := MemLp f (N/n) P
  zero _ := MemLp.zero
  add hf hg := MemLp.add hf hg
  mul := by
    intro n m f g hf hg
    have ht : ENNReal.HolderTriple (N/n) (N/m) (N/((n+m:ℕ) : ENNReal)) := by
      constructor
      simp only [Nat.cast_add,ENNReal.inv_div (.inr (by norm_num : (N:ENNReal) ≠ ⊤))
        (.inr (order_ne N)),ENNReal.add_div]
    exact hf.fun_mul hg
  scale c hf := MemLp.const_mul hf c

end

section
open Filters
variable {R : ℝ → ℝ} {r : Resolvent h R} {s e b : ℝ}
variable {t : ℕ → ℝ} {n : ℕ} {G a : ℕ → Density}

omit [Fact (2 ≤ N)] in
lemma grade_leN (hn : 0 < n) : (N:ENNReal)/n ≤ N := by
  rw [ENNReal.div_le_iff (by positivity) (by simp)]
  exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hn)

lemma grade_geN (hn : n ≤ N) : (1:ENNReal) ≤ N/n := by
  rw [ENNReal.le_div_iff_mul_le (.inr (order_ne N)) (.inr (by simp)),one_mul]
  exact_mod_cast hn

variable [IsProbabilityMeasure P]

lemma space_pair (ha : Space t G a n) (d : ModelN N P B r e b) (hn : 0 < n) :
    Term (randomN N P) t (fun i => pairOp (intensity r B) (G i))
      (fun ω k => pairOp (intensity r B) (a k) ω) n := by
  let X := intensity r B
  obtain ⟨M,hm⟩ := ha.control
  let V i := vecRem (t i) (G i) a n
  have hi (f : Density) : ∀ᵐ ω ∂P, Integrable (fun x => X ω x * f.val x) volume := by
    unfold X
    rw [intensity_eq]
    exact (action_dual d.bg.1 (S r) f).mono fun _ h => h.1
  have hv (i : ℕ) := (pairOp_ae d.bg.1 r (V i)).and (hi (V i))
  refine ⟨pairOp X M,(pairOp_lpN d.bg.1 d.moment r M).mono_exponent (grade_leN (N := N) hn),?_⟩
  filter_upwards [hi M,pairOp_ae d.bg.1 r M,pairOp_ae d.bg.1 r (a n),ae_all_iff.mpr hv]
    with ω hM hM' ha' hV
  have he i : rem (t i) (pairOp X (G i) ω) (fun k => pairOp X (a k) ω) n =
      ∫ x, X ω x * (V i).val x := by
    let L := (LinearMap.proj ω : (Ω → ℝ) →ₗ[ℝ] ℝ).comp (pairOp X)
    exact (rem_map L (t i) (G i) a n).symm.trans (hV i).1
  change Tendsto (fun i => rem (t i) (pairOp X (G i) ω) (fun k => pairOp X (a k) ω) n)
    _ (𝓝 (pairOp X (a n) ω)) ∧ ∀ i, |rem (t i) (pairOp X (G i) ω)
      (fun k => pairOp X (a k) ω) n| ≤ pairOp X M ω
  simp_rw [he]
  have hb i x : |X ω x * (V i).val x| ≤ X ω x * M.val x := by
    have hx : 0 ≤ X ω x := intensity_nn d.bg.1 r _ _
    rw [abs_mul,abs_of_nonneg hx]
    exact mul_le_mul_of_nonneg_left ((hm x).2 i) hx
  constructor
  · unfold X
    rw [ha',pairing]
    exact tendsto_integral_of_dominated_convergence _ (fun i => (hV i).2.aestronglyMeasurable)
      hM (fun i => ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb i x)
      (ae_of_all _ fun x => (hm x).1.const_mul _)
  intro i
  exact abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) hM (ae_of_all _ (hb i))).trans_eq hM'.symm)

end

section
variable {t : ℕ → ℝ} {n : ℕ} {F a : ℕ → Ω → ℝ}

lemma term_integrate [IsProbabilityMeasure P] (h : Term (randomN N P) t F (fun ω k => a k ω) n)
    (hf : ∀ i, Integrable (F i) P)
    (ha : ∀ k, 0 < k → k < n → Integrable (a k) P) (hn : n ≤ N) :
    Tendsto (fun i => rem (t i) (∫ ω, F i ω ∂P) (fun k => ∫ ω, a k ω ∂P) n)
      atTop (𝓝 (∫ ω, a n ω ∂P)) := by
  have he i := rem_integral (t i) (hf i) ha
  obtain ⟨M,hm,hM⟩ := h
  have hi : Integrable M P := MemLp.integrable (grade_geN hn) hm
  simp_rw [← fun i => (he i).2]
  exact tendsto_integral_of_dominated_convergence _ (fun i => (he i).1.aestronglyMeasurable)
    hi (fun i => hM.mono fun ω hω => by rw [Real.norm_eq_abs]; exact hω.2 i)
    (hM.mono fun _ hω => hω.1)

end

section
open Filters Atoms QuakeMoments.Jets.Pulse

variable {R : ℝ → ℝ} {r : Resolvent h R} {s e u v b : ℝ} {f : Density} {t : ℕ → ℝ}
variable (p : Pulse r s e u v f t)

variable [IsProbabilityMeasure P]

lemma cost_termN (d : ModelN N P B r e b) (hs : RateTime P B s) {n : ℕ} (hn : 0 < n) :
    Term (randomN N P) t (p.cost B)
      (fun ω k => exponent (intensity r B) s f (solution r s e u v f) k ω) n := by
  have H := p.fits n hn
  have h1 := H.early.weight (D := randomN N P) (u := fun ω => intensity r B ω 0)
    ((d.lpN d.start).abs.mono_exponent (grade_leN (N := N) hn))
  have h2 := H.late.weight (D := randomN N P) (u := fun ω => intensity r B ω s)
    ((d.lpN hs).abs.mono_exponent (grade_leN (N := N) hn))
  apply ((h1.add h2).add (space_pair H.residual d hn)).congr _ (Eventually.of_forall fun _ _ _ _ => rfl) hn
  apply ae_all_iff.mpr
  intro i
  filter_upwards [Ray.exponent d.bg.1 r (p.w i),pairOp_ae d.bg.1 r (p.residual i)] with ω he hp
  dsimp only [Pulse.cost]
  rw [hp,he,mul_comm (intensity r B ω 0),mul_comm (intensity r B ω s)]

lemma cost_capN (d : ModelN N P B r e b) (hs : RateTime P B s) :
    Capped (randomN N P) t (-p.cost B) := by
  obtain ⟨M,hm,h⟩ := cost_termN p d hs one_pos
  refine ⟨0,M,hm,?_⟩
  filter_upwards [h] with ω hω i
  have hi := hω.2 i
  rw [rem_one,abs_div,abs_of_pos (p.step_pos i),div_le_iff₀ (p.step_pos i),mul_comm] at hi
  simp only [Pi.neg_apply,abs_neg]
  exact ⟨hi,neg_nonpos.mpr (p.cost_nn d.bg.1 _ _)⟩

end

section
open Filters Atoms QuakeMoments.Jets.Pulse
variable {R : ℝ → ℝ} {r : Resolvent h R} {s e u v b : ℝ} {f : Density} {t : ℕ → ℝ}
variable (p : Pulse r s e u v f t) [IsProbabilityMeasure P]

lemma cost_limitN (d : ModelN N P B r e b) (hs : RateTime P B s) {n : ℕ}
    (hn : 0 < n) (hk : n ≤ N) :
    Tendsto (fun i => rem (t i) ((p.w i).value P B - 1) (coeff P B r s e u v f) n)
      atTop (𝓝 (coeff P B r s e u v f n)) := by
  let Z := exponent (intensity r B) s f (solution r s e u v f)
  let F i ω := Real.exp (-p.cost B i ω)
  have hF i : Integrable (F i) P := by
    refine (integrable_const (1 : ℝ)).mono' ((p.cost_meas d.bg.1 i).neg.exp.aestronglyMeasurable)
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (p.cost_nn d.bg.1 _ _))
  have he i : (p.w i).value P B - 1 = ∫ ω, F i ω - 1 ∂P := by
    rw [integral_sub (hF i) (integrable_const _)]
    simp [Solution.value,F,Pulse.cost]
  have hh := term_exp p.step_pos p.small (cost_capN p d hs) hn
    (a := fun ω k => Z k ω) (fun _ hl _ => cost_termN p d hs hl)
  have ha : Term (randomN N P) t (fun i ω => F i ω - 1) (fun ω k => transform Z k ω) n := by
    refine hh.congr (Eventually.of_forall fun _ _ => rfl) ?_ hn
    refine Eventually.of_forall fun ω k _ _ => ?_
    have h := tail_map (LinearMap.proj ω : (Ω → ℝ) →ₗ[ℝ] ℝ) (T := (· * ·))
      (fun _ _ => rfl) (-Z) k
    exact congrArg (fun x => x - Z k ω) h.symm
  simp_rw [he]
  exact term_integrate (a := transform Z) ha (fun i => (hF i).sub (integrable_const _))
    (fun j _ hj => transform_integrableN (exponent_lpN d hs _ _) (by omega)) hk

end

section
open Filters Atoms QuakeMoments.Jets.Pulse

variable {R Q : ℝ → ℝ} {s e e' b b' : ℝ} {r : Resolvent h R} {q : Resolvent g Q}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma equal_on_raysN (d : ModelN N P B r e b) (d' : ModelN N P' B' q e' b')
    (hlaw : SameTiming P B h P' B' g) (hs : RateTime P B s) (hs' : RateTime P' B' s)
    (hpos : 0 < s) : EqualOnRaysN N P B P' B' r q s e e' := by
  intro u v f hu hv hf n hn hk
  obtain ⟨t,hp,hle,ht,hz⟩ := ray_steps f hf
  choose w w' he using fun i => two_atom_identity d.bg.1 d'.bg.1 r.curve q.curve hlaw
    d.start hs d'.start hs' d.height d'.height d.initial d'.initial (hz i) hpos
    (mul_nonneg (hp i).le hu) (mul_nonneg (hp i).le hv)
  let p : Pulse r s e u v f t := ⟨hp,hle,ht,hpos.le,d.height,hu,hv,hf,w⟩
  let p' : Pulse q s e' u v f t := ⟨hp,hle,ht,hpos.le,d'.height,hu,hv,hf,w'⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    apply tendsto_nhds_unique _ (cost_limitN p' d' hs' hn hk)
    refine (cost_limitN p d hs hn hk).congr (fun i => ?_)
    dsimp only [p,p']
    rw [he]
    exact rem_congr _ _ fun j hj hl => ih j hl hj (by omega)

lemma equalN (d : ModelN N P B r e b) (d' : ModelN N P' B' q e' b')
    (hlaw : SameTiming P B h P' B' g) (hs : RateTime P B s) (hs' : RateTime P' B' s)
    (hpos : 0 < s) : EqualN N P B P' B' r q s e e' :=
  signedN d d' hs hs' (equal_on_raysN d d' hlaw hs hs' hpos)

end

namespace MatchN
variable {R Q : ℝ → ℝ} {r : Resolvent h R} {q : Resolvent g Q}
variable {e b p : ℝ} {t : ℕ → ℝ}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma equal_coefficients (d : MatchN N P B P' B' r q p e b t) (n : ℕ) :
    EqualN N P B P' B' r q (t n) e (p*e) :=
  equalN d.larger d.smaller d.law (d.ends n).1.1 (d.ends n).2.1 (d.delays n)

end MatchN

section
open Asymptotics

variable {F G : ℕ → ℕ → Ω → ℝ} {T : ℕ → ℝ} {n : ℕ}

/-- For products of at least two small factors an O(T) perturbation
of each factor changes the product by o(T). -/
lemma near_powerN (ht : Tendsto T atTop (𝓝 0))
    (ha : ∀ k, Near P T N (fun i => F i k) (fun i => G i k))
    (j : ℕ) (hj : j + 2 ≤ N) (n : ℕ) :
    Closer P T (N/((j:ENNReal)+1+1))
      (fun i => positivePower (· * ·) (F i) (j+1) n)
      (fun i => positivePower (· * ·) (G i) (j+1) n) := by
  induction j using Nat.strong_induction_on generalizing n with
  | h j ih =>
    have hr : 1 ≤ (N:ENNReal)/(j+1+1) := by
      simpa only [Nat.cast_add,Nat.cast_one] using grade_geN (show j+1+1 ≤ N from hj)
    have hq : 1 ≤ (N:ENNReal)/(j+1) := by
      simpa only [Nat.cast_add,Nat.cast_one] using grade_geN (show j+1 ≤ N by omega)
    have hprev l : Near P T (N/((j:ENNReal)+1))
        (fun i => positivePower (· * ·) (F i) j l)
        (fun i => positivePower (· * ·) (G i) j l) := by
      cases j with
      | zero => simpa [positivePower] using ha l
      | succ j =>
        rw [Nat.cast_succ]
        exact (ih j (by omega) (by omega) l).toNear
    have := holder_degreeN (N := N) j
    simp only [positivePower,conv]
    exact Closer.sum _ hr (fun l _ => (ha _).mul (hprev _) hq hr ht)

lemma near_tailN [IsProbabilityMeasure P] (ht : Tendsto T atTop (𝓝 0))
    (ha : ∀ k, Near P T N (fun i => F i k) (fun i => G i k)) (hn : n ≤ N) :
    Closer P T 1 (fun i => tail (· * ·) (F i) n) (fun i => tail (· * ·) (G i) n) := by
  unfold tail
  apply Closer.sum _ le_rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have hh : j+1+1 ≤ N := by omega
  exact ((near_powerN ht ha j hh n).smul _).lower
    (by simpa only [Nat.cast_add,Nat.cast_one] using grade_geN hh)

end

section
open Filters Asymptotics

variable {R : ℝ → ℝ} {r : Resolvent h R} {s e b : ℝ} {T t : ℕ → ℝ}
variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma normN {X : Ω → ℝ} (hx : MemLp X N P) :
    lpNorm X N P ^ N = ∫ ω, |X ω| ^ N ∂P := by
  simpa using lp_power (order_pos N) hx.aestronglyMeasurable

lemma pair_normN (d : ModelN N P B r e b) (f : Density) :
    lpNorm (pairOp (intensity r B) f) N P ≤
    2 * Density.mass f * lpNorm (fun ω => intensity r B ω 0) N P := by
  have hn := Density.mass_nn f
  apply le_of_pow_le_pow_left₀ (order_pos N).ne' (mul_nonneg (by positivity) lpNorm_nonneg)
  have he := pairOp_ae d.bg.1 r f
  rw [norm_congr he,normN ((pairOp_lpN d.bg.1 d.moment r f).ae_eq he),mul_pow,
    normN (d.lpN d.start)]
  apply pair_moment (order_pos N) (intensity_meas d.bg.1 r)
  obtain ⟨M,hM⟩ := intensity_uniform d.bg.1 r (order_pos N) d.moment
  filter_upwards [ae_rate_time d.bg.1] with x hx
  simp only [abs_of_nonneg (intensity_nn d.bg.1 r _ _)]
  exact ⟨(hM x hx).1,(hM x hx).2.trans (hM 0 d.start).2.symm⟩

lemma delta_smallN (d : ModelN N P B r e b) (hs : ∀ i, RateTime P B (t i))
    (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun i => lpNorm (delta (intensity r B) (t i)) N P) atTop (𝓝 0) := by
  have hl : Tendsto (fun i => lpNorm (delta (intensity r B) (t i)) N P ^ N)
      atTop (𝓝 0) := by
    simp_rw [fun i => normN (d.increment_lp (hs i))]
    exact intensity_shift d.bg.1 r (order_pos N) d.moment d.start hs ht
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hl.eventually (gt_mem_nhds (pow_pos hε N))] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg lpNorm_nonneg]
  exact lt_of_pow_lt_pow_left₀ N hε.le hi

lemma pair_errorN (d : ModelN N P B r e b) {A : ℕ → ℝ} {f : ℕ → Density}
    (ha : A =O[atTop] T) (hf : (fun i => Density.mass (f i)) =O[atTop] T) :
    (fun i => lpNorm (A i • (fun ω => intensity r B ω 0) +
      pairOp (intensity r B) (f i)) N P) =O[atTop] T := by
  let X := fun ω => intensity r B ω 0
  let M := lpNorm X N P
  have hA : (fun i => |A i|) =O[atTop] T :=
    (isBigO_of_le _ (fun i => by simp [Real.norm_eq_abs])).trans ha
  apply IsBigO.trans _ ((hA.const_mul_left M).add ((hf.const_mul_left 2).const_mul_left M))
  apply isBigO_of_le
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg lpNorm_nonneg,Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  rw [mul_comm M,mul_comm M]
  apply (lpNorm_add_le ((d.lpN d.start).const_mul (A i)) (order_one N)).trans
  rw [norm_scale]
  exact add_le_add le_rfl (pair_normN d _)

end

section
open Filters Asymptotics

variable {R : ℝ → ℝ} {r : Resolvent h R} {s e k b : ℝ} {T t : ℕ → ℝ}

variable [IsProbabilityMeasure P]

omit [Fact (2 ≤ N)] in
lemma pure_expectN (d : ModelN N P B r (k*e) b) (hs : RateTime P B s) (n : ℕ) :
    (∫ ω, Z B r s k e n ω ∂P) = b * pureMean r s k e n := by
  let f := pureSource r s k e n
  let w := pureState r s k e
  let X := intensity r B
  obtain ⟨hi,ha⟩ := d.mean.endpoint 0 d.start
  obtain ⟨hj,hc⟩ := d.mean.endpoint s hs
  obtain ⟨hf,hg⟩ := d.mean.test f
  change (∫ ω, w.early n * X ω 0 + w.late n * X ω s + pairOp X f ω ∂P) = _
  unfold X
  erw [integral_add ((hi.const_mul (w.early n)).add (hj.const_mul (w.late n)))
    (hf.congr (pairOp_ae d.bg.1 r f).symm),integral_add (hi.const_mul _) (hj.const_mul _),
    integral_const_mul,integral_const_mul,integral_congr_ae (pairOp_ae d.bg.1 r f)]
  rw [ha,hc,hg]
  unfold pureMean sumMass w f
  ring

variable {D : ℕ → ℝ}

lemma pure_nearN (d : ModelN N P B r (k*e) b) (hs : ∀ i, RateTime P B (t i))
    (ht : Tendsto t atTop (𝓝 0)) (hp : ∀ i, 0 < t i) (hk : 0 < k) (he : 0 < e)
    (ha : PureData r k e t T D) (n : ℕ) :
    Near P T N (fun i => Z B r (t i) k e n)
      (fun i => leader (intensity r B) (t i) k e n) := by
  refine ⟨fun i => exponent_lpN d (hs i) _ _ n,fun i => (d.increment_lp (hs i)).const_mul _,?_,?_⟩
  · simp only [leader,lpNorm_const_smul]
    simpa only [mul_zero] using (delta_smallN d hs ht).const_mul (‖Formal.w k n / e‖₊ : ℝ)
  simp_rw [fun i => pure_diff B r (hp i).le hk he n]
  exact pair_errorN d (ha.masses n) (ha.sources n)

end

section
open Filters Asymptotics Certificate
variable {R : ℝ → ℝ} {r : Resolvent h R} {s e k b : ℝ} {T t a : ℕ → ℝ}
variable [IsProbabilityMeasure P]

lemma moment_intN (d : ModelN N P B r (k*e) b) (hs : RateTime P B s)
    {j : ℕ} (hj : j ≤ N) :
    Integrable (fun ω => D (intensity r B) e s ω ^ j) P := by
  have hi : MemLp (D (intensity r B) e s) N P := by
    unfold D
    simp only [div_eq_mul_inv]
    exact (d.increment_lp hs).mul_const _
  have hh := hi.mono_exponent (p := (j:ENNReal)) (by exact_mod_cast hj)
  exact hh.integrable_norm_pow'.mono' (hi.aestronglyMeasurable.aemeasurable.pow_const j).aestronglyMeasurable
    (ae_of_all _ fun _ => (norm_pow _ _).le)

lemma pure_errorN (d : ModelN N P B r (k*e) b) (hs : ∀ i, RateTime P B (t i))
    (ht : Tendsto t atTop (𝓝 0)) (hp : ∀ i, 0 < t i) (hk : 0 < k) (he : 0 < e)
    (hT : Tendsto T atTop (𝓝 0)) (ha : PureData r k e t T a) {n : ℕ} (hn : 2 ≤ n)
    (hn' : n ≤ N) :
    (fun i => pulse k (t i) (a i) (higherMoments (profile P (intensity r B) R b e (t i))) n -
      n.factorial / b * coeff P B r (t i) (k*e) (-e⁻¹) e⁻¹ 0 n) =o[atTop] T := by
  let X := intensity r B
  let F i := -Z B r (t i) k e
  let G i := -leader X (t i) k e
  have H := near_tailN (P := P) (F := F) (G := G) hT
    (fun j => (pure_nearN d hs ht hp hk he ha j).neg) hn'
  have h1 := (H.integral le_rfl).const_mul_left (-(n.factorial:ℝ)/b)
  have h2 := (ha.mean n hn).const_mul_left (n.factorial:ℝ)
  apply (h1.add h2).congr' _ (EventuallyEq.rfl)
  refine Eventually.of_forall fun i => ?_
  have hc : coeff P B r (t i) (k*e) (-e⁻¹) e⁻¹ 0 n =
      (∫ ω, tail (· * ·) (F i) n ω ∂P) - b * pureMean r (t i) k e n := by
    rw [← pure_expectN d (hs i),Z,← integral_sub ((H.left i).integrable le_rfl)
      ((exponent_lpN d (hs i) 0 (pureState r (t i) k e) n).integrable (order_one N))]
    rfl
  dsimp only
  rw [hc,profile,Formal.pulse_eq _ _ _ _ _ hn
    (fun _ _ hj => moment_intN d (hs i) (hj.trans hn'))]
  simp only [G,X,leader_tail]
  have hb := d.mean.pos
  field_simp
  ring

end

namespace MatchN

variable {R Q : ℝ → ℝ} {e b p : ℝ} {t : ℕ → ℝ}
variable {r : Resolvent h R} {q : Resolvent g Q}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma pure_of_data (d : MatchN N P B P' B' r q p e b t)
    (ha : Jets.PureData r 1 e t (fun n => total P B P' B' r q b (t n)) (fun n => (1-h (t n)/e)/e))
    (hb : Jets.PureData q p e t (fun n => total P B P' B' r q b (t n)) (fun n => (1-h (t n)/e)/e)) :
    PureN N P B P' B' r q p e b t := by
  intro j hj hj'
  have h1 := pure_errorN (N := N) (k := 1) (e := e) (by simpa using d.larger)
    (fun i => (d.ends i).1.1) d.limit d.delays one_pos d.larger.height d.small ha
    (show 2 ≤ j by omega) (by omega)
  have h2 := pure_errorN d.smaller (fun i => (d.ends i).2.1) d.limit d.delays
    d.positive d.larger.height d.small hb (show 2 ≤ j by omega) (by omega)
  apply Tendsto.congr _ (h1.sub h2).tendsto_div_nhds_zero
  intro i
  rw [one_mul,d.equal_coefficients i _ _ _ _ (by omega) (by omega),sub_sub_sub_cancel_right]

end MatchN

namespace MatchN
open Asymptotics Jets
variable {R Q : ℝ → ℝ} {e b p : ℝ} {t : ℕ → ℝ}
variable {r : Resolvent h R} {q : Resolvent g Q}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma regimes (d : MatchN N P B P' B' r q p e b t) :
    let T n := total P B P' B' r q b (t n)
    let a n := (1-h (t n)/e)/e
    Regime R 1 e t T a ∧ Regime Q p e t T a := by
  intro T a
  have he := d.larger.height
  have hb := d.larger.mean.pos
  have hl i : t i ≤ T i := le_add_of_nonneg_right
    (add_nonneg (d.larger.energy_nn _) (d.smaller.energy_nn _))
  obtain ⟨K,hK,hc⟩ := d.height_bound
  have ha : a =O[atTop] T := by
    refine IsBigO.trans (IsBigO.of_norm_eventuallyLE ?_)
      ((isBigO_refl T atTop).const_mul_left (K / e^2))
    filter_upwards [hc] with i hi
    rw [Real.norm_eq_abs,show a i = (e-h (t i))/e^2 by unfold a; field_simp,
      abs_div,abs_of_pos (sq_pos_of_pos he),div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hi (sq_nonneg _)
  obtain ⟨C,_,hC⟩ := d.moduli
  have hr i : b * changeSq R (t i) ≤ energy P (intensity r B) R b (t i) :=
    le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)
  have hq i : b * changeSq Q (t i) ≤ energy P' (intensity q B') Q b (t i) :=
    le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)
  constructor
  · refine make_regime r one_pos he (by simpa using d.larger.initial) d.delays hl d.small ha
      (fun i => ?_) hb (fun i => ?_) ⟨C,fun i x hx => ?_⟩
    · unfold a; field_simp; ring
    · exact (hr i).trans ((le_add_of_nonneg_right (d.smaller.energy_nn _)).trans
        (le_add_of_nonneg_left (d.delays i).le))
    exact ((le_add_of_nonneg_right (abs_nonneg _)).trans
      (le_add_of_nonneg_right (abs_nonneg _))).trans (hC i x hx)
  refine make_regime q d.positive he d.smaller.initial d.delays hl d.small ha
    (fun i => ?_) hb (fun i => ?_) ⟨C,fun i x hx => ?_⟩
  · rw [d.factor _ (d.delays i)]
    unfold a; field_simp; ring
  · exact (hq i).trans ((le_add_of_nonneg_left (d.larger.energy_nn _)).trans
      (le_add_of_nonneg_left (d.delays i).le))
  exact ((le_add_of_nonneg_left (abs_nonneg _)).trans
    (le_add_of_nonneg_right (abs_nonneg _))).trans (hC i x hx)

end MatchN

end

open QuakeMoments.Jets QuakeMoments.Certificate

/-! ## Bounded variation and translation of the resolvent -/

lemma bv_scale {f : ℝ → ℝ} (hf : BoundedVariationOn f Set.univ) (c : ℝ) :
    BoundedVariationOn (fun x => c * f x) Set.univ := by
  have hc : BoundedVariationOn (fun _ : ℝ => c) Set.univ :=
    (monotone_const.monotoneOn Set.univ).boundedVariationOn (C := |c|) (fun _ _ => le_rfl)
  exact hc.mul hf

lemma antitone_bv (hh : IsCurve h)
    (hd : AntitoneOn h (Set.Ioi (0 : ℝ))) :
    BoundedVariationOn h Set.univ := by
  obtain ⟨M,hM⟩ := hh.2.2.2.1
  let f (x : ℝ) := if 0 < x then -h x else -M
  let u (x : ℝ) := if 0 < x then (1:ℝ) else 0
  have hf : Monotone f := by
    intro x y hxy
    unfold f
    split_ifs with hx hy
    · exact neg_le_neg (hd hx hy hxy)
    · exact (hy (hx.trans_le hxy)).elim
    · exact neg_le_neg (hM y)
    · exact le_rfl
  have hu : Monotone u := by
    intro x y hxy
    unfold u
    split_ifs <;> linarith
  have h1 := (hf.monotoneOn Set.univ).boundedVariationOn (C := M) (by
    intro x _
    unfold f
    split
    · rw [abs_neg,abs_of_nonneg (hh.nn _)]; exact hM _
    rw [abs_neg,abs_of_nonneg ((hh.nn x).trans (hM x))])
  have h2 := (hu.monotoneOn Set.univ).boundedVariationOn (C := 1) (by
    intro x _
    unfold u
    split <;> norm_num)
  have he : h = fun x => (-1) * (u*f) x := by
    funext x
    rcases lt_or_ge 0 x with hx|hx
    · simp [u,f,hx]
    simp [u,hx.not_gt,hh.2.2.1 x hx]
  rw [he]
  exact bv_scale (h2.mul h1) _

/- The signed variation primitive dominates all translated differences.
On a finite interval its integrated increment reduces to two end intervals. -/
open Density in
lemma mass_translate (f : Density) (hv : BoundedVariationOn f.val Set.univ)
    {s : ℝ} (hs : 0 < s) :
    mass (diff f s) ≤ 2 * (eVariationOn f.val Set.univ).toReal * s := by
  let V := (eVariationOn f.val Set.univ).toReal
  let F := variationOnFromTo f.val Set.univ 0
  have hl := hv.locallyBoundedVariationOn
  have hm : Monotone F :=
    monotoneOn_univ.mp (variationOnFromTo.monotoneOn hl (Set.mem_univ _))
  have hm' : Monotone (fun x => F (x+s)) := hm.comp (monotone_id.add_const _)
  have hi (a b) : IntervalIntegrable F volume a b := hm.intervalIntegrable
  have hb (x : ℝ) : |∫ y in x..x+s, F y| ≤ V * s := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := x+s)
      (C := V) (f := F) (fun y _ => by
        rw [Real.norm_eq_abs]; exact variationOnFromTo.abs_le_eVariationOn hv)
    rwa [Real.norm_eq_abs,add_sub_cancel_left,abs_of_pos hs] at h
  apply le_of_tendsto (intervalIntegral_tendsto_integral (int (diff f s)).abs
    tendsto_neg_atTop_atBot tendsto_id)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  apply (intervalIntegral.integral_mono_on (show -x ≤ x by linarith)
    (int (diff f s)).abs.intervalIntegrable
    (hm'.intervalIntegrable.sub (hi _ _)) (fun y _ =>
      variationOnFromTo.abs_sub_le_sub_of_le hl (Set.mem_univ 0) (Set.mem_univ y)
        (Set.mem_univ (y+s)) (by linarith))).trans
  rw [intervalIntegral.integral_sub hm'.intervalIntegrable (hi _ _),
    intervalIntegral.integral_comp_add_right]
  linarith [(abs_le.mp (hb x)).2,(abs_le.mp (hb (-x))).1,
    intervalIntegral.integral_add_adjacent_intervals (hi (-x) (-x+s)) (hi (-x+s) (x+s)),
    intervalIntegral.integral_add_adjacent_intervals (hi (-x) x) (hi x (x+s))]

open Density in
lemma convolution_mass (f g : Density) : mass (f*g) ≤ mass f * mass g := by
  have he : (∫ x, (magnitude f * magnitude g).val x) = mass f * mass g :=
    integral_convolution (ContinuousLinearMap.mul ℝ ℝ) (int f).abs (int g).abs
  apply le_trans _ he.le
  apply integral_mono (int (f*g)).abs (int _)
  intro x
  dsimp only
  rw [mul_apply,mul_apply]
  apply abs_integral_le_integral_abs.trans_eq
  simp only [abs_mul]
  rfl

open Density in
lemma echo_mass {R : ℝ → ℝ} (r : Resolvent h R) (hv : BoundedVariationOn h Set.univ) :
    ∃ C : ℝ, ∀ s : ℝ, 0 < s → mass (pin (echo r) s - pin (echo r) 0) ≤ C*s := by
  refine ⟨(1+mass (echo r)) * (2 * (eVariationOn h Set.univ).toReal), fun s hs => ?_⟩
  have he : mass (pin (echo r) s - pin (echo r) 0) = mass (diff (echo r) s) := by
    unfold Density.mass
    rw [← integral_neg_eq_self (fun x => |(diff (echo r) s).val x|) volume]
    simp only [diff_val]
    change (∫ x, |R (s-x)-R (0-x)|) = _
    simp only [zero_add,sub_eq_add_neg,add_comm s]
    rfl
  rw [he]
  have hd : diff (echo r) s = diff (curve r.curve) s + echo r * diff (curve r.curve) s := by
    conv => lhs; rw [density_identity r,mul_comm,diff_add,diff_mul]
  rw [hd]
  apply (mass_add _ _).trans
  apply (add_le_add le_rfl (convolution_mass _ _)).trans
  rw [← one_add_mul, mul_assoc (1 + mass (echo r))]
  exact mul_le_mul_of_nonneg_left (mass_translate (curve r.curve) hv hs) (by have := mass_nn (echo r); positivity)

open Asymptotics
section
variable {N : ℕ} [Fact (2 ≤ N)] {R Q : ℝ → ℝ} {r : Resolvent h R}
variable {q : Resolvent g Q} {e b p s : ℝ} {t T : ℕ → ℝ}
variable [IsProbabilityMeasure P]

/-- Filtering by A cancels the resolvent, so reflection negates the
unfiltered increment without changing its law. -/
lemma raw_odd (hB : IsBackground P B) (r : Resolvent h R)
    (h0 : Good P B 0) (hs : Good P B s) {j : ℕ} (ho : Odd j) :
    (∫ ω, delta B s ω ^ j ∂P) = 0 := by
  let F := A r.curve
  have hr : Ready P B F s 0 := .inr ⟨h0.1,by rw [zero_add]; exact hs.1⟩
  have h := filter_reflection hB r (fun _ : Fin 1 => F) s (fun _ => 0)
    (fun _ => hr) (fun _ => h0.back_ready hs _)
  have ha : (phase r).val * star F = F := phase_mul r
  simp only [ha,neg_zero] at h
  have hm : Measurable (fun v : Fin 1 → ℝ => v 0 ^ j) := by fun_prop
  have hx : Measurable (fun ω (_ : Fin 1) => inc B r F s 0 ω) :=
    Measurable.of_eval fun _ => measurable_inc hB.1 r F s 0
  have hy : Measurable (fun ω (_ : Fin 1) => -inc B r F s 0 ω) :=
    Measurable.of_eval fun _ => (measurable_inc hB.1 r _ s 0).neg
  have he := integral_map (μ := P) hx.aemeasurable hm.aestronglyMeasurable
  rw [h,integral_map hy.aemeasurable hm.aestronglyMeasurable] at he
  have hi : inc B r F s 0 = delta B s := by
    funext ω
    simp only [inc,F,inverse,action_one,zero_add,delta]
  simp only [hi,ho.neg_pow,integral_neg] at he
  linarith

lemma raw_norm (d : ModelN N P B r e b) (f : Density) :
    lpNorm (pairing B f.val) N P ≤
    2 * Density.mass f * lpNorm (fun ω => B ω 0) N P := by
  have hn := Density.mass_nn f
  apply le_of_pow_le_pow_left₀ (order_pos N).ne' (mul_nonneg (by positivity) lpNorm_nonneg)
  rw [normN (test_lp d.bg.1 (order_pos N) d.moment f),mul_pow,
    normN (rate_lp d.bg.1 (order_pos N) d.moment d.start)]
  apply pair_moment (order_pos N) d.bg.1.1
  filter_upwards [ae_rate_time d.bg.1,d.moment] with x hx hi
  simp only [abs_of_nonneg (d.bg.1.2.1 _ _)]
  refine ⟨hi,?_⟩
  have hf : Measurable (fun y : ℝ => y ^ N) := by fun_prop
  rw [← integral_map (rate_meas d.bg.1 x).aemeasurable hf.aestronglyMeasurable,
    ← integral_map (rate_meas d.bg.1 0).aemeasurable hf.aestronglyMeasurable,
    Transfer.rate_shift d.bg.1 hx d.start]

omit [IsProbabilityMeasure P] in
lemma close_power {F G : ℕ → Ω → ℝ} (ha : Near P T N F G)
    (ht : Tendsto T atTop (𝓝 0)) (j : ℕ) (hj : j+2 ≤ N) :
    Closer P T ((N:ENNReal)/(j+1+1))
      (fun i => F i ^ (j+2)) (fun i => G i ^ (j+2)) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hr : 1 ≤ (N:ENNReal)/(j+1+1) := by
      simpa only [Nat.cast_add,Nat.cast_one] using grade_geN (show j+1+1 ≤ N from hj)
    have hq : 1 ≤ (N:ENNReal)/(j+1) := by
      simpa only [Nat.cast_add,Nat.cast_one] using grade_geN (show j+1 ≤ N by omega)
    have hprev : Near P T ((N:ENNReal)/(j+1))
        (fun i => F i ^ (j+1)) (fun i => G i ^ (j+1)) := by
      cases j with
      | zero => simpa using ha
      | succ j =>
        rw [Nat.cast_succ]
        exact (ih j (by omega) (by omega)).toNear
    have := holder_degreeN (N := N) j
    simp only [show j+2 = j+1+1 by rfl,pow_succ' _ (j+1)]
    exact ha.mul hprev hq hr ht

lemma smooth_change (d : ModelN N P B r e b) (s : ℝ) :
    lpNorm (delta B s - delta (intensity r B) s) N P ≤
      2 * Density.mass (pin (echo r) s - pin (echo r) 0) * lpNorm (fun ω => B ω 0) N P := by
  let f := pin (echo r) s
  let g := pin (echo r) 0
  have he : delta (intensity r B) s - delta B s =ᵐ[P] pairing B (f-g).val := by
    filter_upwards [pair_add d.bg.1 (f-g) g] with ω hh
    rw [sub_add_cancel] at hh
    change B ω s + pairing B f.val ω - (B ω 0 + pairing B g.val ω) -
      (B ω s - B ω 0) = _
    linarith
  rw [lpNorm_sub_comm,norm_congr he]
  exact raw_norm d _

end

open Asymptotics
section
variable {N : ℕ} [Fact (2 ≤ N)] {R Q : ℝ → ℝ} {r : Resolvent h R}
variable {q : Resolvent g Q} {e b p s : ℝ} {t T : ℕ → ℝ}
variable [IsProbabilityMeasure P]

/-- Compare powers of intensity increments with powers of raw increments.
The pairing with the translated resolvent costs O(t), hence O(T). -/
lemma ModelN.odd (d : ModelN N P B r e b) (hv : BoundedVariationOn h Set.univ)
    (h0 : Good P B 0) (hs : ∀ i, Good P B (t i)) (ht : Tendsto t atTop (𝓝 0))
    (hp : ∀ i, 0 < t i) (hle : ∀ i, t i ≤ T i) (hT : Tendsto T atTop (𝓝 0)) :
    OddDecayN N P (intensity r B) t T := by
  have ha : Near P T N (fun i => delta B (t i)) (fun i => delta (intensity r B) (t i)) := by
    refine ⟨fun i => (rate_lp d.bg.1 (order_pos N) d.moment (hs i).1).sub
      (rate_lp d.bg.1 (order_pos N) d.moment d.start),
      fun i => d.increment_lp (hs i).1,delta_smallN d (fun i => (hs i).1) ht,?_⟩
    obtain ⟨C,hC⟩ := echo_mass r hv
    let M := lpNorm (fun ω => B ω 0) N P
    have ho : t =O[atTop] T := IsBigO.of_norm_le fun i => by
      rw [Real.norm_eq_abs,abs_of_pos (hp i)]; exact hle i
    apply IsBigO.trans _ (((ho.const_mul_left C).const_mul_left 2).const_mul_left M)
    apply isBigO_of_le
    intro i
    rw [Real.norm_eq_abs,abs_of_nonneg lpNorm_nonneg,Real.norm_eq_abs]
    apply (smooth_change d _).trans
    apply le_trans _ (le_abs_self _)
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC _ (hp i))
      (by norm_num)) lpNorm_nonneg
  intro j hj hj' ho
  obtain ⟨l,rfl⟩ : ∃ l, j = l+2 := ⟨j-2,by omega⟩
  have hh := (close_power ha hT l hj').integral (by
    simpa only [Nat.cast_add,Nat.cast_one] using grade_geN (show l+1+1 ≤ N from hj'))
  apply Tendsto.congr _ hh.neg_left.tendsto_div_nhds_zero
  intro i
  simp only [Pi.pow_apply,raw_odd d.bg r h0 (hs i) ho,zero_sub,neg_neg]

lemma bv_pair (hh : IsCurve h) (hg : IsCurve g)
    (hp : 0 < p) (he : ∀ x, 0 < x → g x = p*h x)
    (hv : BoundedVariationOn h Set.univ ∨ BoundedVariationOn g Set.univ) :
    BoundedVariationOn h Set.univ ∧ BoundedVariationOn g Set.univ := by
  have ha : g = fun x => p * h x := by
    funext x
    rcases lt_or_ge 0 x with hx|hx
    · exact he _ hx
    rw [hh.2.2.1 _ hx,hg.2.2.1 _ hx,mul_zero]
  rw [ha] at hv ⊢
  rcases hv with hv|hv
  · exact ⟨hv,bv_scale hv p⟩
  exact ⟨by simpa only [inv_mul_cancel_left₀ hp.ne'] using bv_scale hv p⁻¹,hv⟩

variable [IsProbabilityMeasure P']
namespace MatchN

/-- Removing the odd moments leaves exactly the certificate rows. -/
lemma rows (d : MatchN N P B P' B' r q p e b t)
    (hv : BoundedVariationOn h Set.univ ∨ BoundedVariationOn g Set.univ)
    (i : ℕ) (hi : 2 ≤ i) (hj : i ≤ N) (hk : i ≤ 11) :
    Vanishes atTop (fun n => discrepancy p e h
      (profile P (intensity r B) R b e) (profile P' (intensity q B') Q b e) (t n) i) := by
  rcases hi.eq_or_lt with hi|hi
  · subst i; exact d.second
  obtain ⟨ha,hb⟩ := d.regimes
  have hp := d.pure_of_data (ha.pure r) (hb.pure q)
  obtain ⟨hv,hu⟩ := bv_pair r.curve q.curve d.positive d.factor hv
  have h1 := d.larger.odd hv d.origin.1 (fun n => (d.ends n).1) d.limit d.delays ha.le d.small
  have h2 := d.smaller.odd hu d.origin.2 (fun n => (d.ends n).2) d.limit d.delays ha.le d.small
  let D n := (1-h (t n)/e)/e
  have H := ((hp i hi hj).sub (projectOdd h1 R b e 1 D hj)).add (projectOdd h2 Q b e p D hj)
  unfold discrepancy
  apply d.scale_transfer
  apply Tendsto.congr _ H
  intro n
  dsimp only [D]
  rw [residual_eq (by omega : 2 ≤ i) hk]
  ring

lemma exclude11 (d : MatchN 11 P B P' B' r q p e b t)
    (hv : BoundedVariationOn h Set.univ ∨ BoundedVariationOn g Set.univ) : False := by
  let _ : Fact (2 ≤ (11:ℕ)) := ⟨by decide⟩
  let V := profile P (intensity r B) R b e
  let U := profile P' (intensity q B') Q b e
  let S n := scale (t n) (V (t n)) (U (t n))
  have hb := d.larger.mean.pos
  refine moment_obstruction (l := atTop) (t := fun n => t n / S n)
    (v := fun n j => V (t n) j / S n) (u := fun n j => U (t n) j / S n)
    (d := fun n => ((1-h (t n)/e)/e) / S n) d.positive.le d.less ?_ ?_
  · refine Eventually.of_forall fun n => signs_normalized (d.delays n)
      (profile_nn _ _ _ hb _ _) (profile_nn _ _ _ hb _ _) ?_
    apply moments_positive (div_nonneg (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)) hb
    intro j hj
    exact moment_intN (k := 1) (N := 11) (e := e) (by simpa using d.larger) (d.ends n).1.1 (by omega)
  intro i hi hj
  simp_rw [residual_div hi hj]
  exact d.rows hv i hi hj hj

end MatchN
end

/-! ## Curve formulas and log-convexity -/

lemma curve_of_formula {f : ℝ → ℝ} {n M : ℝ}
    (hn : 0 < n) (hn' : n < 1)
    (he : ∀ x, h x = if 0 < x then f x else 0)
    (hm : Measurable f) (hc : ContinuousOn f (Set.Ioi 0))
    (hp : ∀ x, 0 < x → 0 < f x) (hb : ∀ x, 0 < x → f x ≤ M)
    (hi : (∫ x in Set.Ioi (0:ℝ), f x) = n) :
    IsCurve h ∧ area h = n ∧ (∀ x, 0 < x → 0 < h x) := by
  have hpos (x : ℝ) (hx : 0 < x) : h x = f x := by rw [he,ite_eq_left hx]
  have hneg (x : ℝ) (hx : x ≤ 0) : h x = 0 := by rw [he,ite_eq_right hx.not_gt]
  have hf : IntegrableOn f (Set.Ioi 0) volume := by
    by_contra bad
    exact hn.ne' (hi.symm.trans (integral_undef bad))
  have heq : h = (Set.Ioi (0:ℝ)).indicator f := funext he
  have ha : area h = n := (setIntegral_congr_fun measurableSet_Ioi
    (show Set.EqOn h f (Set.Ioi 0) from fun x hx => hpos x hx)).trans hi
  refine ⟨⟨heq.symm ▸ hm.indicator measurableSet_Ioi,?_,hneg,⟨M,?_⟩,
    hc.congr (fun x hx => hpos x hx),?_,ha.trans_lt hn'⟩,ha,
    fun x hx => (hp x hx).trans_eq (hpos x hx).symm⟩
  · intro x
    rcases lt_or_ge 0 x with hx|hx
    · rw [hpos x hx]; exact (hp _ hx).le
    exact (hneg x hx).symm.le
  · intro x
    rcases lt_or_ge 0 x with hx|hx
    · rw [hpos x hx]; exact hb _ hx
    rw [hneg x hx]
    exact (hp 1 one_pos).le.trans (hb 1 one_pos)
  rw [heq]
  exact (integrable_indicator_iff measurableSet_Ioi).mpr hf

lemma exp_area (n : ℝ) {b : ℝ} (hb : 0 < b) :
    (∫ x in Set.Ioi (0:ℝ), n * (b * Real.exp (-(b*x)))) = n := by
  rw [integral_const_mul,integral_const_mul,
    integral_comp_mul_left_Ioi (fun x => Real.exp (-x)) 0 hb,mul_zero,
    integral_exp_neg_Ioi_zero,smul_eq_mul,mul_one,mul_inv_cancel₀ hb.ne',mul_one]

lemma omori_area (n : ℝ) {a c : ℝ} (ha : 1 < a) (hc : 0 < c) :
    (∫ x in Set.Ioi (0:ℝ), n * ((a-1)/c * (1+x/c)^(-a))) = n := by
  have he : (∫ x in Set.Ioi (0:ℝ), (1+x)^(-a)) = ∫ x in Set.Ioi (1:ℝ), x^(-a) := by
    rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi,
      ← integral_add_left_eq_self ((Set.Ioi (1:ℝ)).indicator (fun x => x^(-a))) 1]
    apply integral_congr_ae
    filter_upwards with x
    simp [Set.indicator]
  simp only [div_eq_mul_inv]
  rw [integral_const_mul,integral_const_mul,
    integral_comp_mul_right_Ioi (fun x => (1+x)^(-a)) 0 (inv_pos.mpr hc),
    zero_mul,inv_inv,he,integral_Ioi_rpow_of_lt (by linarith) one_pos,Real.one_rpow,smul_eq_mul]
  have : -a+1 ≠ 0 := by linarith
  field_simp
  ring

lemma IsLogConvex.of_factor {p : ℝ} (hg : IsLogConvex g)
    (hp : 0 < p) (he : ∀ x, 0 < x → g x = p * h x) : IsLogConvex h := by
  have hpos (x : ℝ) (hx : 0 < x) : 0 < h x := by
    have hh := hg.1 x hx
    rw [he x hx] at hh
    exact pos_of_mul_pos_right hh hp.le
  refine ⟨hpos,convex_Ioi _,?_⟩
  intro x hx y hy u v hu hv huv
  have hlog (z : ℝ) (hz : 0 < z) : Real.log (g z) = Real.log p + Real.log (h z) := by
    rw [he _ hz,Real.log_mul hp.ne' (hpos z hz).ne']
  have H := hg.2.2 hx hy hu hv huv
  dsimp only at H ⊢
  rw [hlog _ (hg.2.1 hx hy hu hv huv),hlog _ hx,hlog _ hy] at H
  simp only [smul_eq_mul] at H ⊢
  linarith only [H,congrArg (fun z => z * Real.log p) huv]

lemma IsLogConvex.decreasing (hc : IsLogConvex h) (hh : IsCurve h) :
    AntitoneOn h (Set.Ioi (0:ℝ)) := by
  intro x hx y hy hxy
  by_contra! hlt
  have hxy' : x < y := hxy.lt_of_ne (by rintro rfl; exact lt_irrefl _ hlt)
  have hpos := hc.1 y hy
  have hb (z : ℝ) (hz : y < z) : h y ≤ h z := by
    have h1 := hc.2.secant_mono hy hx (show z ∈ Set.Ioi (0:ℝ) from lt_trans hy hz)
      hxy'.ne hz.ne' (hxy.trans hz.le)
    have h2 := Real.log_lt_log (hc.1 x hx) hlt
    have h3 := (div_pos_of_neg_of_neg (sub_neg.mpr h2) (sub_neg.mpr hxy')).trans_le h1
    have h4 := (lt_div_iff₀ (sub_pos.mpr hz)).mp h3
    apply le_of_not_gt
    intro hbad
    have h5 := Real.log_lt_log (hc.1 z (lt_trans hy hz)) hbad
    linarith
  have hi : IntegrableOn (fun _ => h y) (Set.Ioi y) volume := by
    apply hh.int.restrict.mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [Real.norm_eq_abs,abs_of_pos hpos]
    exact hb z hz
  have hu := (integrableOn_const_iff (by finiteness)).mp hi
  simp [Real.volume_Ioi,hpos.ne'] at hu

lemma IsLogConvex.chord (hc : IsLogConvex h) {e x y : ℝ}
    (he : 0 < e) (hl : Tendsto h (𝓝[>] 0) (𝓝 e)) (hx : 0 < x) (hy : x ≤ y) :
    (Real.log (h x) - Real.log e)/x ≤ (Real.log (h y) - Real.log e)/y := by
  have hy' := hx.trans_le hy
  have hs (z : ℝ) (hz : 0 < z) :
      Tendsto (fun a => (Real.log (h z) - Real.log (h a))/(z-a)) (𝓝[>] 0)
        (𝓝 ((Real.log (h z) - Real.log e)/z)) := by
    have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0))
    simpa using! ((hl.log he.ne').const_sub (Real.log (h z))).div
      (ht.const_sub z) (by simpa using hz.ne')
  apply le_of_tendsto_of_tendsto (hs x hx) (hs y hy')
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hx)] with a ha hax
  exact hc.2.secant_mono ha hx hy' hax.ne' (hax.trans_le hy).ne' hy

/-- The area is below one, so the curve dips below the exponential
of area one and height e somewhere. The chord to that point bounds
all shorter log slopes, giving the required height deficit near zero. -/
lemma IsLogConvex.drop (hc : IsLogConvex h) (hh : IsCurve h) {e : ℝ}
    (he : 0 < e) (hl : Tendsto h (𝓝[>] 0) (𝓝 e)) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), x ≤ (1-h x/e)/e := by
  have hex : ∃ y : ℝ, 0 < y ∧ h y < e * Real.exp (-(e*y)) := by
    by_contra! hbad
    have ha : (∫ x in Set.Ioi (0:ℝ), e * Real.exp (-(e*x))) = 1 := by
      simpa using exp_area 1 he
    have hi : IntegrableOn (fun x => e * Real.exp (-(e*x))) (Set.Ioi 0) volume := by
      by_contra bad
      exact one_ne_zero (ha.symm.trans (integral_undef bad))
    exact hh.subcrit.not_ge (ha.symm.le.trans
      (setIntegral_mono_on hi hh.int.integrableOn measurableSet_Ioi hbad))
  obtain ⟨y,hy,hbad⟩ := hex
  let k := (Real.log e - Real.log (h y))/y
  have hk : e < k := by
    have H := Real.log_lt_log (hc.1 y hy) hbad
    rw [Real.log_mul he.ne' (Real.exp_pos _).ne',Real.log_exp] at H
    exact (lt_div_iff₀ hy).mpr (by linarith)
  have hk' : e^2 < k*e := by rw [sq]; exact mul_lt_mul_of_pos_right hk he
  filter_upwards [self_mem_nhdsWithin,(hl.const_mul k).eventually (lt_mem_nhds hk'),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hy)] with x hx hke hxy
  change 0 < x at hx
  have hp := hc.1 x hx
  have h1 : k*x ≤ Real.log e - Real.log (h x) := by
    have h2 := hc.chord he hl hx hxy.le
    rw [show k = -((Real.log (h y) - Real.log e)/y) by unfold k; ring]
    exact (le_div_iff₀ hx).mp (by rw [← neg_sub (Real.log (h x)),neg_div]; exact neg_le_neg h2)
  have h3 := Real.log_le_sub_one_of_pos (div_pos he hp)
  rw [Real.log_div he.ne' hp.ne'] at h3
  have h4 := (le_div_iff₀ hp).mp (show k*x+1 ≤ e/h x by linarith)
  rw [le_div_iff₀ he,le_sub_iff_add_le,← le_sub_iff_add_le',div_le_iff₀ he]
  linarith only [h4,mul_lt_mul_of_pos_right hke hx]

/-- A linear combination of the second and third rows is uniformly
negative after normalization if the height deficit is at least the delay. -/
lemma row_gap {p s a : ℝ} {V U : ℕ → ℝ} (hp : 0 < p) (hp' : p < 1)
    (hs : 0 < s) (hd : s ≤ a) (hv : 0 ≤ V 2) (hu : 0 ≤ U 2) :
    (3+9*p) * (residual p s a V U 2 / scale s V U) +
      4 * (residual p s a V U 3 / scale s V U) ≤ -((1-p)^3) := by
  have hq := sub_pos.mpr hp'
  have hq' : (1-p)^3 ≤ 3*(1-p) := by
    have hh := pow_le_one₀ hq.le (show 1-p ≤ 1 by linarith) (n := 2)
    nlinarith [mul_le_mul_of_nonneg_left hh hq.le]
  have ht : 0 < scale s V U := add_pos_of_pos_of_nonneg hs (add_nonneg hv hu)
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_le_iff₀ ht]
  simp only [Certificate.residual,scale]
  linarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg (1-p)),
    mul_le_mul_of_nonneg_right hq' (add_nonneg hv hu),mul_nonneg hq.le hv]

lemma MatchN.exclude3 [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {R Q : ℝ → ℝ} {r : Resolvent h R} {q : Resolvent g Q} {e b p : ℝ} {t : ℕ → ℝ}
    (d : MatchN 3 P B P' B' r q p e b t) (hc : IsLogConvex h ∨ IsLogConvex g) : False := by
  let _ : Fact (2 ≤ (3 : ℕ)) := ⟨by decide⟩
  have hl : IsLogConvex h := hc.elim id fun hg => hg.of_factor d.positive d.factor
  have hv := antitone_bv r.curve (hl.decreasing r.curve)
  have h2 := d.second
  have h3 := d.rows (.inl hv) 3 (by decide) le_rfl (by decide)
  have H := (h2.scale (3+9*p)).add (h3.scale 4)
  have ht : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨d.limit,Eventually.of_forall d.delays⟩
  have hd := ht.eventually (hl.drop r.curve d.larger.height d.larger.initial)
  have hz : (0:ℝ) ≤ -((1-p)^3) := by
    apply le_of_tendsto H
    filter_upwards [hd] with i hi
    exact row_gap d.positive d.less (d.delays i) hi
      (profile_nn _ _ _ d.larger.mean.pos _ _) (profile_nn _ _ _ d.larger.mean.pos _ _)
  exact (neg_neg_of_pos (pow_pos (sub_pos.mpr d.less) 3)).not_ge hz

/-! ## Identification -/

def CurveCondition (m : ℕ) (f : ℝ → ℝ) : Prop :=
  (m = 11 ∧ BoundedVariationOn f Set.univ) ∨ (m = 3 ∧ IsLogConvex f)

section
variable {m : ℕ} [Fact (2 ≤ m)]
lemma exclude_proportional [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hB : IsBackground P B) (hB' : IsBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g) (hlaw : SameTiming P B h P' B' g)
    (hc : CurveCondition m h ∨ CurveCondition m g)
    (hm : FiniteMoment m P B ∨ FiniteMoment m P' B')
    (hn : ∃ t, 0 < t ∧ 0 < h t) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (heq : ∀ t, 0 < t → g t = p * h t) : False := by
  obtain ⟨e, he, ht⟩ := positive_height_of_scale hB.1 hB'.1 hh hg hlaw hn hp.le hp' heq
  have both : FiniteMoment m P B ∧ FiniteMoment m P' B' := by
    rcases hm with h1|h2
    · exact ⟨h1,Transfer.moment_transfer hB.1 hB'.1 hh hg hlaw (order_pos m) h1⟩
    · exact ⟨Transfer.moment_transfer hB'.1 hB.1 hg hh hlaw.swap (order_pos m) h2,h2⟩
  have hd n : 0 < Signed.width n := by unfold Signed.width; positivity
  obtain ⟨a,R,Q,r,q,b,d⟩ := make_matchN hB hB' hh hg hlaw both.1 both.2 hp hp' heq he ht
    hd tendsto_one_div_add_atTop_nhds_zero_nat

  rcases hc with (⟨rfl,hv⟩|⟨rfl,hl⟩)|(⟨rfl,hv⟩|⟨rfl,hl⟩)
  · exact d.exclude11 (.inl hv)
  · exact d.exclude3 (.inl hl)
  · exact d.exclude11 (.inr hv)
  · exact d.exclude3 (.inr hl)

lemma identify_regular [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hB : IsBackground P B) (hB' : IsBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g)
    (hlaw : SameTiming P B h P' B' g)
    (hc : CurveCondition m h ∨ CurveCondition m g)
    (hmoment : FiniteMoment m P B ∨ FiniteMoment m P' B') :
    (∀ t : ℝ, 0 < t → h t = g t) ∧ area h = area g ∧
      SameBackground P B P' B' := by
  apply identify_of_eq hB.1 hB'.1 hh hlaw
  have ha := triggering_iff hB hB' hh hg hlaw
  by_cases hn : ∃ t, 0 < t ∧ 0 < h t
  · obtain ⟨p,hp,heq⟩ := proportional_of_same_timing hB.1 hB'.1 hh hg hlaw hn (ha.mp hn)
    rcases lt_trichotomy p 1 with hl|he|hr
    · exact (exclude_proportional hB hB' hh hg hlaw hc hmoment hn hp hl heq).elim
    · exact hh.ext_pos hg fun t ht => by rw [heq t ht, he, one_mul]
    · have hi : ∀ t, 0 < t → h t = p⁻¹ * g t := by
        intro t ht
        rw [heq t ht, inv_mul_cancel_left₀ hp.ne']
      exact (exclude_proportional hB' hB hg hh hlaw.swap hc.symm hmoment.symm (ha.mp hn)
        (inv_pos.mpr hp) (inv_lt_one_of_one_lt₀ hr) hi).elim
  · rw [hh.zero_of_inactive hn, hg.zero_of_inactive (mt ha.mpr hn)]

end

/-- A. If one of the two curves has bounded variation, a finite eleventh rate
    moment in either model suffices for identification. -/
theorem identify_of_bounded_variation [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hB : IsBackground P B) (hB' : IsBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g)
    (hlaw : SameTiming P B h P' B' g)
    (hvar : BoundedVariationOn h Set.univ ∨ BoundedVariationOn g Set.univ)
    (hmoment : FiniteMoment 11 P B ∨ FiniteMoment 11 P' B') :
    (∀ t : ℝ, 0 < t → h t = g t) ∧ area h = area g ∧
      SameBackground P B P' B' := by
  let _ : Fact (2 ≤ (11:ℕ)) := ⟨by decide⟩
  apply identify_regular hB hB' hh hg hlaw _ hmoment
  exact hvar.imp (fun h => .inl ⟨rfl,h⟩) (fun h => .inl ⟨rfl,h⟩)

/-- B. Every curve that never increases at positive delays has bounded
    variation, so the previous theorem applies to it. -/
theorem bounded_variation_of_antitone (hh : IsCurve h)
    (hd : AntitoneOn h (Set.Ioi (0 : ℝ))) :
    BoundedVariationOn h Set.univ := by
  exact antitone_bv hh hd

/-- C. If one of the two curves is log-convex, a finite third rate moment in
    either model suffices for identification. -/
theorem identify_of_log_convex [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hB : IsBackground P B) (hB' : IsBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g)
    (hlaw : SameTiming P B h P' B' g)
    (hconvex : IsLogConvex h ∨ IsLogConvex g)
    (hmoment : FiniteMoment 3 P B ∨ FiniteMoment 3 P' B') :
    (∀ t : ℝ, 0 < t → h t = g t) ∧ area h = area g ∧
      SameBackground P B P' B' := by
  let _ : Fact (2 ≤ (3:ℕ)) := ⟨by decide⟩
  apply identify_regular hB hB' hh hg hlaw _ hmoment
  exact hconvex.imp (fun h => .inr ⟨rfl,h⟩) (fun h => .inr ⟨rfl,h⟩)

/-- D. Exponential and modified Omori triggering satisfy the assumptions on
    the curve in the previous theorem, and n is the triggered share. -/
theorem standard_curves :
    (∀ n b : ℝ, 0 < n → n < 1 → 0 < b →
      IsCurve (exponentialCurve n b) ∧ area (exponentialCurve n b) = n ∧
        IsLogConvex (exponentialCurve n b)) ∧
    (∀ n a c : ℝ, 0 < n → n < 1 → 1 < a → 0 < c →
      IsCurve (omoriCurve n a c) ∧ area (omoriCurve n a c) = n ∧
        IsLogConvex (omoriCurve n a c)) := by
  constructor
  · intro n b hn hn' hb
    obtain ⟨hh,he,hp⟩ := curve_of_formula (h := exponentialCurve n b)
      (f := fun x => n * (b * Real.exp (-(b*x)))) (M := n*b)
      hn hn' (fun _ => rfl) (by fun_prop) (by fun_prop) (by intros; positivity)
      (fun x hx => mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hb.le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hb hx).le))) hn.le) (exp_area n hb)
    refine ⟨hh,he,hp,convex_Ioi _,?_⟩
    have hl (x) (hx : 0 < x) : Real.log (exponentialCurve n b x) =
        Real.log n + (Real.log b + -(b*x)) := by
      rw [exponentialCurve,ite_eq_left hx,Real.log_mul hn.ne' (by positivity),
        Real.log_mul hb.ne' (by positivity),Real.log_exp]
    intro x hx y hy u v hu hv huv
    have hm := (convex_Ioi (0:ℝ) (𝕜 := ℝ)) hx hy hu hv huv
    dsimp only; rw [hl _ hm,hl _ hx,hl _ hy]
    simp only [smul_eq_mul]
    exact le_of_eq (by linear_combination -(Real.log n + Real.log b) * huv)
  intro n a c hn hn' ha hc
  have h1 := sub_pos.mpr ha
  have ha' : 0 < a := by linarith
  have hbase (x) (hx : 0 < x) : 0 < 1+x/c := by positivity
  obtain ⟨hh,he,hp⟩ := curve_of_formula (h := omoriCurve n a c)
    (f := fun x => n * ((a-1)/c * (1+x/c)^(-a))) (M := n*((a-1)/c))
    hn hn' (fun _ => rfl) (by fun_prop) (by
      refine continuousOn_const.mul (continuousOn_const.mul
        (ContinuousOn.rpow_const (by fun_prop) ?_))
      exact fun x hx => Or.inl (hbase x hx).ne') (by intros; positivity)
    (fun x hx => mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity))
        (by linarith))) hn.le) (omori_area n ha hc)
  refine ⟨hh,he,hp,convex_Ioi _,?_⟩
  have hl (x) (hx : 0 < x) : Real.log (omoriCurve n a c x) =
      Real.log n + (Real.log ((a-1)/c) + -a * Real.log (1+x/c)) := by
    rw [omoriCurve,ite_eq_left hx,Real.log_mul hn.ne' (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_rpow (hbase x hx)]
  intro x hx y hy u v hu hv huv
  have hm := (convex_Ioi (0:ℝ) (𝕜 := ℝ)) hx hy hu hv huv
  dsimp only; rw [hl _ hm,hl _ hx,hl _ hy]
  have H := strictConcaveOn_log_Ioi.concaveOn.2 (hbase x hx) (hbase y hy) hu hv huv
  simp only [smul_eq_mul] at *
  rw [show 1 + (u*x+v*y)/c = u*(1+x/c)+v*(1+y/c) by linear_combination -huv]
  linarith only [mul_le_mul_of_nonneg_left H ha'.le,
    congrArg (fun z => z * (Real.log n + Real.log ((a-1)/c))) huv]

/-- E. If one curve is nonzero and starts from zero, stationarity of the two
    backgrounds suffices. Neither reversal invariance nor a moment beyond the
    finite mean is assumed. -/
theorem identify_of_starts_from_zero [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g)
    (hlaw : SameTiming P B h P' B' g)
    (hstart : StartsFromZero h) (hn : ∃ t : ℝ, 0 < t ∧ 0 < h t) :
    (∀ t : ℝ, 0 < t → h t = g t) ∧ area h = area g ∧
      SameBackground P B P' B' := by
  exact identify_of_small_initial_average hB hB' hh hg hlaw hstart hn

/-- F. A curve that tends to zero as the delay decreases to zero satisfies the
    condition of the previous theorem. -/
theorem starts_from_zero_of_limit (hh : IsCurve h)
    (hlimit : Filter.Tendsto h (nhdsWithin 0 (Set.Ioi (0 : ℝ))) (nhds 0)) :
    StartsFromZero h := by
  exact hh.small_of_zero_limit hlimit

end QuakeCurves
