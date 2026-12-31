module
public import Mathlib
public import WeakFieldExpansion
@[expose] public section
noncomputable section

namespace WeakFieldMeans

open WeakFieldExpansion MeasureTheory

/-- The plain coordinate mean of a scalar over the unit torus at one time. The
fundamental cube has volume one, so no division is needed. -/
def coordinateMean (F : ScalarField) (t : ℝ) : ℝ := ∫ x in cell, F (t, x)

/-- The static part of the example: a smooth version of |sin(2πz)|, with a very
sharp minimum at zero when h is small. -/
def corner (h z : ℝ) : ℝ :=
  Real.sqrt ((h ^ 3) ^ 2 + Real.sin (2 * Real.pi * z) ^ 2)

/-- A standing wave of zero mean plus a static part of zero mean, both along the
first coordinate. -/
def standingWave (h : ℝ) (p : Event) : ℝ :=
  (h / 100) * (Real.sin ((p.1 - 3 / 2) / Real.sqrt h) * Real.cos (2 * Real.pi * p.2 0) +
    (corner h (p.2 0) - ∫ z in (0 : ℝ)..1, corner h z))

open Filter Topology
set_option maxHeartbeats 800000

/-! ## Coordinate derivatives and slice estimates -/
def factor (Ψ : ScalarField) (p : Event) := 1 - 2*Ψ p

lemma factorJet {Ψ : ScalarField} {p : Event} (d : DifferentiableAt ℝ Ψ p) (i : Axis) :
    Jet p i (factor Ψ) (-2 * coordD i Ψ p) := by
  have j : Jet p i Ψ (coordD i Ψ p) := ⟨d,rfl⟩
  convert (Jet.const p i 1).sub ((Jet.const p i 2).mul j) using 1
  · rfl
  ring

/-- Differentiate the squared spatial scale locally, where the radicand is positive. -/
lemma log_identity {a : ℝ → ℝ} {Ψ : ScalarField} {p : Event} {H : ℝ}
    (ap : 0 < a p.1) (ad : HasDerivAt a (H*a p.1) p.1)
    (d : DifferentiableAt ℝ Ψ p) (f : 0 < factor Ψ p)
    (b : Reg (spatialScale a Ψ) p) (i : Axis) :
    factor Ψ p * (ld (spatialScale a Ψ) p i - H*(axisVector i).1) =
      -coordD i Ψ p := by
  have j := ((Jet.time (p := p) ad i).sq.mul (factorJet d i)).2
  have e : (fun q => spatialScale a Ψ q ^ 2) =ᶠ[𝓝 p]
      (fun q => a q.1 ^ 2 * factor Ψ q) := by
    filter_upwards [((factorJet d i).1.continuousAt.eventually (lt_mem_nhds f))] with q hq
    exact (mul_pow _ _ 2).trans (congrArg (a q.1 ^ 2 * ·) (Real.sq_sqrt (le_of_lt hq)))
  have k := (b.jet i).sq.2
  rw [coord_congr e, j, show spatialScale a Ψ p = a p.1 * Real.sqrt (factor Ψ p) from rfl] at k
  have r := Real.sq_sqrt f.le
  apply mul_left_cancel₀ (show 2*a p.1^2 ≠ 0 by positivity)
  linear_combination -k - 2 * a p.1 ^ 2 * ld (spatialScale a Ψ) p i * r

lemma plain {V a : ℝ} {f : Space → ℝ} (m : Moment V f a) : Moment 1 f (a*V) :=
  ⟨m.int, by rw [m.eq,mul_one]⟩

lemma constM (a : ℝ) : Moment 1 (fun _ => a) a :=
  ⟨cell_int continuous_const, by rw [cell_const,mul_one]⟩

lemma meanD {Ψ : ScalarField} (s : SmoothPeriodic Ψ) (t : ℝ) :
    HasDerivAt (coordinateMean Ψ) (∫ x in cell, coordD none Ψ (t,x)) t :=
  time_integral (fun _ => (s.1 1).contDiffAt)

lemma meanM {Ψ : ScalarField} (s : SmoothPeriodic Ψ) (t : ℝ) :
    Moment 1 (fun x => coordD none Ψ (t,x)) (deriv (coordinateMean Ψ) t) := by
  refine ⟨cell_int (slice_cont fun x =>
    (coord_cd (m := 1) (by convert (s.1 2).contDiffAt (x := (t,x)) using 1; norm_num) none).continuousAt), ?_⟩
  rw [(meanD s t).deriv,mul_one]

/-- Both errors use the same majorant. Here B is the volume weight b³, V its
integral, f and g the two potentials, and d the time derivative of g. The factor
√h in the majorant allows direct integration against the mean-square estimate. -/
lemma pointwiseA {K h B V N f g d u H : ℝ}
    (kp : 2 ≤ K) (hh : 0 ≤ h) (he : h ≤ 1/4)
    (bp : 0 ≤ B) (bu : B ≤ K^3) (bl : 1 ≤ K^3*B)
    (vp : 0 < V) (vu : V ≤ K^3) (bc : |B-V| ≤ 12*K^3*h)
    (nc : |N-1| ≤ 2*h) (ns : N^2 = 1+2*f)
    (fc : |f| ≤ h) (gc : |g| ≤ h) (hc : |H| ≤ K)
    (de : (1-2*g)*(N*u-H) = -d) :
    let M := 60*K^4*Real.sqrt h*(2*h + K^3*((u-H)^2*B))
    |N*u*B-H*B+V*d| ≤ M ∧ |u*B-H*B+V*d+H*(V*f)| ≤ M := by
  have k : 0 < K := by linarith
  have a := abs_nonneg (u-H)
  have b : |N| ≤ 2 := by rw [abs_le]; constructor <;> linarith [abs_le.mp nc]
  have c : |N*u-H| ≤ 2*|u-H| + 2*h*K := by
    rw [show N*u-H = N*(u-H)+(N-1)*H by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul b le_rfl a (by norm_num)) (mul_le_mul nc hc (abs_nonneg _) (by positivity))
  have e : |B-V*(1-2*g)| ≤ 14*K^3*h := by
    rw [show B-V*(1-2*g) = B-V+2*V*g by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos (show 0 < 2*V by positivity)]
    linarith [mul_le_mul (mul_le_mul_of_nonneg_left vu (show (0:ℝ) ≤ 2 by norm_num)) gc
      (abs_nonneg g) (by positivity)]
  have v : |N*u*B-H*B+V*d| ≤ (2*|u-H| + 2*h*K)*(14*K^3*h) := by
    rw [show N*u*B-H*B+V*d = (N*u-H)*(B-V*(1-2*g)) by linear_combination V*de, abs_mul]
    exact mul_le_mul c e (abs_nonneg _) (by positivity)
  have err : |1-N+f| ≤ 2*h^2 := by
    rw [show 1-N+f = (N-1)^2/2 by linarith,abs_of_nonneg (by positivity)]
    nlinarith [sq_abs (N-1),pow_le_pow_left₀ (abs_nonneg _) nc 2]
  have w : |u*B-H*B+V*d+H*(V*f)| ≤ (2*|u-H| + 2*h*K)*(14*K^3*h) +
      2*h*|u-H| *K^3 + K*(2*h^2*K^3+h*(12*K^3*h)) := by
    rw [show u*B-H*B+V*d+H*(V*f) = N*u*B-H*B+V*d + (1-N)*(u-H)*B +
        H*((1-N+f)*B+f*(V-B)) by ring]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add v ?_)) ?_)
    · rw [abs_mul,abs_mul,abs_sub_comm 1,abs_of_nonneg bp]
      gcongr
    · rw [abs_mul]
      refine mul_le_mul hc ((abs_add_le _ _).trans ?_) (abs_nonneg _) k.le
      rw [abs_mul,abs_mul,abs_of_nonneg bp,abs_sub_comm V]
      gcongr
  have mid : h*(|u-H|+h) ≤ Real.sqrt h*(2*h + K^3*((u-H)^2*B)) := by
    have sq := Real.sq_sqrt hh
    have rs : h ≤ Real.sqrt h := by nlinarith [Real.sqrt_nonneg h]
    have y := mul_le_mul_of_nonneg_left (sq_nonneg (Real.sqrt h - |u-H|)) (Real.sqrt_nonneg h)
    rw [sub_sq,sq,sq_abs] at y
    nlinarith [mul_le_mul_of_nonneg_left bl (mul_nonneg (Real.sqrt_nonneg h) (sq_nonneg (u-H))),
      mul_le_mul_of_nonneg_left rs hh, mul_nonneg hh a, congrArg (· * |u-H|) sq]
  dsimp
  rw [mul_assoc (60*K^4)]
  have fin := mul_le_mul_of_nonneg_left mid (show 0 ≤ 60*K^4 by positivity)
  have l := mul_le_mul_of_nonneg_left kp (show 0 ≤ K^3*h*|u-H| by positivity)
  have o : 0 ≤ K^4*h^2 := by positivity
  have q : 0 ≤ K^3*h*|u-H| := by positivity
  constructor <;> apply le_trans _ fin <;> linarith only [v,w,l,o,q]

lemma finishA {K h C V I y : ℝ} (k : 0 < K) (hh : 0 ≤ h) (cp : 0 < C)
    (vp : 0 < V) (vl : 1 ≤ K^3*V) (eq : I ≤ C*h)
    (b : |y*V| ≤ 60*K^4*Real.sqrt h*(2*h + K^3*I)) :
    |y| ≤ 60*K^7*(2+K^3*C)*(h*Real.sqrt h) := by
  rw [abs_mul, abs_of_pos vp] at b
  apply (mul_le_mul_iff_left₀ vp).mp
  refine b.trans (le_trans (b := 60*K^4*Real.sqrt h*(2*h + K^3*(C*h))) (by gcongr) ?_)
  linarith only [mul_le_mul_of_nonneg_left vl
    (show 0 ≤ 60*K^4*Real.sqrt h*(2*h + K^3*(C*h)) by positivity)]

/-- A. Up to an error of order h^(3/2), both averaged rates differ from the background
rate only through the coordinate means of the two potentials. No mean is assumed to
vanish, and there is no cap on energy, density or derivatives. -/
theorem uniform_part (l r Λ : ℝ) (a : ℝ → ℝ) (ha : Background l r a) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧
      ∀ h : ℝ, 0 ≤ h → h ≤ δ → ∀ Φ Ψ : ScalarField,
        Admissible l r Λ h a Φ Ψ → ∀ t ∈ Set.Icc l r,
          |volumeRate a Ψ t - hubble a t + deriv (coordinateMean Ψ) t| ≤
            C * (h * Real.sqrt h) ∧
          |normalMean a Φ Ψ t - hubble a t + deriv (coordinateMean Ψ) t +
            hubble a t * coordinateMean Φ t| ≤ C * (h * Real.sqrt h) := by
  obtain ⟨K,bg⟩ := uniform_bg ha Λ
  obtain ⟨C,cp,δ,dp,ds,ms⟩ := mean_square l r Λ a ha
  have k : 0 < K := by linarith [bg.big]
  refine ⟨60*K^7*(2+K^3*C),by positivity,δ,dp,ds,?_⟩
  intro h hh he Φ Ψ adm t ht
  have cap := he.trans ds
  have u := slab_adm bg hh cap adm
  have m := data_of_adm ha cap adm ht
  let V := sliceVolume a Ψ t
  have vb := u.vol_bounds ht
  rw [show rawV (spatialScale a Ψ) t = V by simp [V,sliceVolume,sliceIntegral,rawV]] at vb
  obtain ⟨vp,vl,vu,vc⟩ := vb
  have pm : Moment 1 (fun x => Φ (t,x)) (coordinateMean Φ t) :=
    unnorm (slice_cont (F := Φ) fun _ => (adm.1.1 1).continuous.continuousAt)
  have em := plain m.error
  rw [div_mul_cancel₀ _ vp.ne'] at em
  have maj := ((constM (2*h)).add (em.scale (K^3))).scale (60*K^4*Real.sqrt h)
  have pt := fun (x : Space) => by
    obtain ⟨fc,gc,_⟩ := adm.2.2 t ht x
    have f : 0 < factor Ψ (t,x) := by unfold factor; linarith [abs_le.mp gc]
    have de := log_identity (p := (t,x)) (u.ap ht) (u.da ht)
      ((adm.2.1.1 1).differentiable (by norm_num) _) f (u.breg t ht x) none
    rw [expansion_eq (u.nreg t ht x) (u.breg t ht x)] at de
    simp only [axisVector,mul_one,factor] at de
    have bl := one_le_pow₀ (u.blower ht x) (n := 3)
    rw [mul_pow] at bl
    have bc : |spatialScale a Ψ (t,x)^3 - V| ≤ 12*K^3*h := by
      linarith [abs_sub_le (spatialScale a Ψ (t,x)^3) (a t^3) V, abs_sub_comm V (a t^3),u.cube_close ht x]
    exact pointwiseA bg.big hh cap (pow_pos (u.bp ht x) 3).le
      (pow_le_pow_left₀ (u.bp ht x).le (u.bupper ht x) 3) bl vp vu bc (u.nc t ht x)
      (Real.sq_sqrt (by linarith [abs_le.mp fc] : 0 ≤ 1+2*Φ (t,x))) fc gc (bg.rate t ht) de
  have dm := (meanM adm.2.1 t).scale V
  have hm := (plain m.vol).scale (hubble a t)
  constructor
  · apply finishA k hh cp vp vl (ms h hh he Φ Ψ adm t ht)
    convert (((plain m.deriv).sub hm).add dm).abs_le' maj zero_lt_one (fun x => (pt x).1) using 2
    unfold V
    ring
  · apply finishA k hh cp vp vl (ms h hh he Φ Ψ adm t ht)
    convert ((((plain m.first).sub hm).add dm).add ((pm.scale V).scale (hubble a t))).abs_le'
      maj zero_lt_one (fun x => (pt x).2) using 2
    unfold V
    ring

/-- B. If both potentials have zero coordinate mean on every slice of the closed
interval, both averaged rates are within a constant times h^(3/2) of the background. -/
theorem zero_mean_rates (l r Λ : ℝ) (a : ℝ → ℝ) (ha : Background l r a) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧
      ∀ h : ℝ, 0 ≤ h → h ≤ δ → ∀ Φ Ψ : ScalarField,
        Admissible l r Λ h a Φ Ψ →
        (∀ t ∈ Set.Icc l r, coordinateMean Φ t = 0 ∧ coordinateMean Ψ t = 0) →
        ∀ t ∈ Set.Icc l r,
          max |normalMean a Φ Ψ t - hubble a t| |volumeRate a Ψ t - hubble a t| ≤
            C * (h * Real.sqrt h) := by
  obtain ⟨C,cp,δ,dp,ds,b⟩ := uniform_part l r Λ a ha
  refine ⟨C,cp,δ,dp,ds,?_⟩
  intro h hh he Φ Ψ adm z t ht
  have q := b h hh he Φ Ψ adm t ht
  have d : HasDerivWithinAt (coordinateMean Ψ) 0 (Set.Icc l r) t :=
    (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt.congr (fun y hy => (z y hy).2) (z t ht).2
  have un := uniqueDiffOn_Icc ha.1 t ht
  have e := (meanD adm.2.1 t).differentiableAt.hasDerivAt.hasDerivWithinAt.derivWithin un
  rw [← e,d.derivWithin un,(z t ht).1,mul_zero,add_zero,add_zero,add_zero] at q
  exact max_le q.2 q.1

/-! ## First and second derivatives of the standing wave -/
def co (z : ℝ) := Real.cos (freq*z)
def coD (z : ℝ) := -sn z * freq
def wt (h t : ℝ) := Real.sqrt h/100 * Real.cos (phase h t)
def wtt (h t : ℝ) := -Real.sin (phase h t)/100
def centerR (h : ℝ) := ∫ z in (0:ℝ)..1, corner h z
def val (h t z : ℝ) := h/100*(Real.sin (phase h t)*co z+(corner h z-centerR h))
def root (h t z : ℝ) := Real.sqrt (1-2*val h t z)
def sizeF (h : ℝ) := spatialScale dustScale (standingWave h)
def T (i : Axis) := (axisVector i).1
def Z (i : Axis) := (axisVector i).2 0
def waveZ (h t z : ℝ) := wave h t * coD z - shapeD h z
def waveZZ (h t z : ℝ) := wave h t * (-freq^2*co z) - shapeDD h z
def waveD (h : ℝ) (i : Axis) (p : Event) :=
  wt h p.1*co (p.2 0)*T i + waveZ h p.1 (p.2 0)*Z i
def waveDD (h : ℝ) (i j : Axis) (p : Event) :=
  wtt h p.1*co (p.2 0)*T i*T j +
    wt h p.1*coD (p.2 0)*(T i*Z j + T j*Z i) +
    waveZZ h p.1 (p.2 0)*Z i*Z j

structure Small (h : ℝ) : Prop where
  pos : 0 < h
  le : h ≤ 1/10000

lemma co_der (z : ℝ) : HasDerivAt co (coD z) z := by
  unfold co; simpa [coD,sn] using ((hasDerivAt_id' z).const_mul freq).cos
lemma co_der2 (z : ℝ) : HasDerivAt coD (-freq^2*co z) z := by
  convert (sn_der z).neg.mul_const freq using 1 <;> try rfl
  unfold cs co
  ring
lemma wt_der {h : ℝ} (hp : 0 < h) (t : ℝ) : HasDerivAt (wave h) (wt h t) t := by
  have hs := Real.sqrt_pos.mpr hp
  convert (phase_der h t).sin.const_mul (h/100) using 1 <;> try rfl
  unfold wt
  field_simp
  linear_combination Real.cos (phase h t) * Real.sq_sqrt hp.le
lemma wtt_der {h : ℝ} (hp : 0 < h) (t : ℝ) : HasDerivAt (wt h) (wtt h t) t := by
  have hs := Real.sqrt_pos.mpr hp
  convert (phase_der h t).cos.const_mul (Real.sqrt h/100) using 1 <;> try rfl
  unfold wtt
  field_simp

lemma standing_jet {h : ℝ} (hp : 0 < h) (p : Event) (i : Axis) :
    Jet p i (standingWave h) (waveD h i p) := by
  have j := (((Jet.time (p := p) (wt_der hp p.1) i).mul
    (Jet.space (co_der (p.2 0)) i)).sub (Jet.space (shape_der hp (p.2 0)) i)).sub
      (Jet.const p i (h/100*centerR h))
  convert j using 1
  · funext q
    unfold standingWave wave spatialProfile phase co freq centerR corner
    ring
  · unfold waveD T Z waveZ
    ring

lemma standing_jet2 {h : ℝ} (hp : 0 < h) (p : Event) (i j : Axis) :
    Jet p i (waveD h j) (waveDD h i j p) := by
  have a := ((Jet.time (p := p) (wtt_der hp p.1) i).mul
    (Jet.space (co_der (p.2 0)) i)).mul (Jet.const p i (T j))
  have b := (((Jet.time (p := p) (wt_der hp p.1) i).mul
    (Jet.space (co_der2 (p.2 0)) i)).sub (Jet.space (shape_der2 hp (p.2 0)) i)).mul
      (Jet.const p i (Z j))
  convert a.add b using 1 <;> try rfl
  unfold waveDD T Z waveZZ
  ring

lemma dustBG : Background 1 2 dustScale := by
  refine ⟨by norm_num,fun t ht => ⟨dust_pos _,?_⟩⟩
  have h : t ≠ 0 := by linarith [ht.1]
  unfold dustScale
  fun_prop

namespace Small
variable {h : ℝ} (s : Small h)
include s
lemma smooth : SmoothPeriodic (standingWave h) := by
  have hp := s.pos
  constructor
  · intro n
    unfold standingWave corner
    have a : ContDiff ℝ n (fun p : Event =>
        Real.sqrt ((h^3)^2 + Real.sin (2 * Real.pi * p.2 0)^2)) :=
      ContDiff.sqrt (by fun_prop) (by intro; dsimp; positivity)
    exact contDiff_const.mul ((by fun_prop : ContDiff ℝ n (fun p : Event =>
      Real.sin ((p.1-3/2)/Real.sqrt h)*Real.cos (2 * Real.pi * p.2 0))).add (a.sub contDiff_const))
  · intro t x i
    by_cases hi : i = 0 <;> simp [standingWave,corner,hi,Ne.symm,mul_add,
      Real.sin_add_two_pi,Real.cos_add_two_pi]

lemma cornerC : Continuous (corner h) := continuous_iff_continuousAt.mpr fun z => (rad_der s.pos z).continuousAt
lemma centerB : 0 ≤ centerR h ∧ centerR h ≤ 2 := by
  have q := s.cornerC.intervalIntegrable (μ := volume) 0 1
  constructor
  · exact intervalIntegral.integral_nonneg zero_le_one (fun x _ => (rad_pos s.pos _).le)
  · have v := intervalIntegral.integral_mono_on zero_le_one q
      (intervalIntegrable_const (c := (2:ℝ))) (fun x _ => (rad_bd s.pos s.le x).2)
    simpa [centerR] using v

lemma cap (t z : ℝ) : |val h t z| ≤ h := by
  have b : |Real.sin (phase h t)*co z| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans (by norm_num)
  have c : |corner h z-centerR h| ≤ 2 := by
    have v : corner h z ≤ 2 := (rad_bd s.pos s.le z).2
    have u : 0 < corner h z := rad_pos s.pos z
    rw [abs_le]; constructor <;> linarith [s.centerB]
  rw [val,abs_mul,abs_of_pos (div_pos s.pos (by norm_num))]
  nlinarith [s.pos,abs_add_le (Real.sin (phase h t)*co z) (corner h z-centerR h)]

lemma bounds (p : Event) : 999/1000 ≤ factor (standingWave h) p ∧
    factor (standingWave h) p ≤ 1001/1000 := by
  have a : |standingWave h p| ≤ h := s.cap _ _
  unfold factor
  constructor <;> linarith [abs_le.mp a,s.le]
lemma fp (p : Event) : 0 < factor (standingWave h) p := by linarith [s.bounds p]
lemma reg {p : Event} (ht : 0 < p.1) : Reg (sizeF h) p := by
  have d : ContDiffAt ℝ 2 dustScale p.1 := by
    have := ht.ne'
    unfold dustScale
    fun_prop
  exact ⟨mul_pos (dust_pos _) (Real.sqrt_pos.mpr (s.fp _)),
    (d.comp p contDiffAt_fst).mul (ContDiffAt.sqrt
      (contDiffAt_const.sub (contDiffAt_const.mul (s.smooth.1 2).contDiffAt)) (s.fp _).ne')⟩

lemma first {p : Event} (ht : 0 < p.1) (i : Axis) :
    ld (sizeF h) p i = baseH p.1*T i - waveD h i p / factor (standingWave h) p := by
  have d := standing_jet s.pos p i
  have a := log_identity (dust_pos _) (dust_der ht) d.1 (s.fp p) (s.reg ht) i
  rw [d.2] at a
  have f := s.fp p
  unfold sizeF T
  field_simp
  linarith

/-- Differentiate the product identity for the log derivative in a neighborhood. -/
lemma second {p : Event} (ht : 0 < p.1) (i j : Axis) :
    ld2 (sizeF h) p i j = -(3/2)*baseH p.1^2*T i*T j -
      waveDD h i j p / factor (standingWave h) p -
      2*(waveD h i p / factor (standingWave h) p)*(waveD h j p / factor (standingWave h) p) := by
  have hd : HasDerivAt baseH (-(3/2)*baseH p.1^2) p.1 := by
    convert (hasDerivAt_const p.1 (2 : ℝ)).div ((hasDerivAt_id' p.1).const_mul 3)
      (by simp; positivity) using 1 <;> try rfl
    unfold baseH
    field_simp
    ring
  have a := (Jet.time (p := p) hd i).mul (Jet.const p i (T j))
  have b := ((s.reg ht).jet2 i j).sub a
  have d := standing_jet s.pos p i
  have c := ((factorJet d.1 i).mul b).add (standing_jet2 s.pos p i j)
  have e : (fun q => factor (standingWave h) q * (ld (sizeF h) q j - baseH q.1*T j) +
      waveD h j q) =ᶠ[𝓝 p] (fun _ => 0) := by
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds ht)] with q hq
    rw [s.first hq]
    have := s.fp q
    field_simp
    ring
  have v := c.2.symm.trans ((coord_congr e i).trans (Jet.const p i 0).2)
  rw [d.2,s.first ht] at v
  have f := s.fp p
  unfold T at *
  field_simp at v ⊢
  linarith
end Small

set_option maxHeartbeats 1000000

/-! ## Matter tensor of the standing wave

The normalized potential derivatives dx and dy correspond to time and the
first spatial coordinate. Thus the expansion is H − dx. The second log
derivatives dzz and dtz enter the density, transverse pressures and momentum. -/
def dx (h : ℝ) (p : Event) := wt h p.1*co (p.2 0) / factor (standingWave h) p
def dy (h : ℝ) (p : Event) := waveZ h p.1 (p.2 0) / factor (standingWave h) p
def dzz (h : ℝ) (p : Event) :=
  -waveZZ h p.1 (p.2 0) / factor (standingWave h) p - 2*dy h p^2
def dtz (h : ℝ) (p : Event) :=
  -(wt h p.1*coD (p.2 0)) / factor (standingWave h) p - 2*dx h p*dy h p
def stress0 (h : ℝ) (p : Event) :=
  2*(wtt h p.1*co (p.2 0) / factor (standingWave h) p) + 6*baseH p.1*dx h p + dx h p^2
def dens (h : ℝ) := normalDensity 0 dustScale (fun _ => 0) (standingWave h)
def speed (h : ℝ) := localRate dustScale (fun _ => 0) (standingWave h)
def source (h : ℝ) := matter 0 (metric dustScale (fun _ => 0) (standingWave h))
def unitN : ScalarField := fun _ => 1

lemma unitReg (p : Event) : Reg unitN p := ⟨zero_lt_one,contDiffAt_const⟩
lemma unitEq : lapse (fun _ => 0) = unitN := by ext; simp [lapse,unitN]
lemma unitD (p : Event) (i : Axis) : ld unitN p i = 0 := (Jet.const p i (Real.log 1)).2
lemma unitDD (p : Event) (i j : Axis) : ld2 unitN p i j = 0 := by
  simp only [ld2,unitD]
  exact (Jet.const p i 0).2

namespace Small
variable {h : ℝ} (s : Small h)
include s

lemma speed_eq {p : Event} (ht : 0 < p.1) : speed h p = baseH p.1 - dx h p := by
  have e := s.first ht none
  rw [expansion_eq (unitReg p) (s.reg ht)] at e
  unfold speed localRate
  rw [unitEq]
  simpa [expansion,unitN,T,Z,axisVector,waveD,dx,sizeF] using e

lemma spatial {p : Event} (ht : 0 < p.1) (i : Fin 3) :
    ld (sizeF h) p (some i) = if i = 0 then -dy h p else 0 := by
  rw [s.first ht]
  by_cases e : i = 0 <;> simp [T,Z,axisVector,waveD,dy,e,Ne.symm]
lemma spatial2 {p : Event} (ht : 0 < p.1) (i j : Fin 3) :
    ld2 (sizeF h) p (some i) (some j) = if i = 0 ∧ j = 0 then dzz h p else 0 := by
  rw [s.second ht]
  by_cases e : i = 0 <;> by_cases f : j = 0 <;>
    simp [T,Z,axisVector,waveD,waveDD,dy,dzz,e,f,Ne.symm]; ring
lemma spatial_sum {p : Event} (ht : 0 < p.1) :
    lap (sizeF h) p = dzz h p ∧ gradSq (sizeF h) p = dy h p^2 := by
  simp [lap,gradSq,s.spatial ht,s.spatial2 ht]

lemma density {p : Event} (ht : 0 < p.1) :
    sizeF h p^2 * (dens h p - 3*speed h p^2) = -(2*dzz h p+dy h p^2) := by
  have a := hamiltonian (unitReg p) (s.reg ht) 0
  rw [curvature_split,(s.spatial_sum ht).1,(s.spatial_sum ht).2,add_zero] at a
  unfold dens normalDensity speed localRate metric
  rw [unitEq]
  exact a

lemma mix {p : Event} (ht : 0 < p.1) (i : Fin 3) :
    source h p none (some i) = (if i = 0 then -2*dtz h p else 0) ∧
    source h p (some i) none = (if i = 0 then -2*dtz h p else 0) := by
  have a := momentum (unitReg p) (s.reg ht) 0 i
  have e := s.second ht (some i) none
  rw [expansion_d (unitReg p) (s.reg ht),unitD,zero_mul,zero_add] at e
  rw [mul_assoc, e] at a
  unfold source metric
  rw [unitEq]
  change matter 0 (chart unitN (sizeF h)) p none (some i) = _ ∧
    matter 0 (chart unitN (sizeF h)) p (some i) none = _
  rw [a.1,a.2]
  by_cases f : i = 0 <;> simp [waveD,waveDD,T,Z,axisVector,f,Ne.symm,dtz,dx,dy]; ring

lemma pressure0 {p : Event} (ht : 0 < p.1) :
    pressN 0 unitN (sizeF h) p = stress0 h p := by
  have d := s.second ht none none
  rw [expansion_d (unitReg p) (s.reg ht),unitD,zero_mul,zero_add] at d
  have e := s.first ht none
  rw [expansion_eq (unitReg p) (s.reg ht)] at e
  simp only [show unitN p = 1 from rfl,one_mul] at e d
  rw [pressN,d,e]
  simp [unitN,waveD,waveDD,T,Z,axisVector,stress0,dx]
  ring

lemma spaceT {p : Event} (ht : 0 < p.1) (i j : Fin 3) :
    source h p (some i) (some j) =
      if i = j then sizeF h p^2*stress0 h p + (if i = 0 then dy h p^2 else dzz h p) else 0 := by
  have a := pressure (unitReg p) (s.reg ht) 0 i j
  rw [s.pressure0 ht] at a
  simp only [show unitN p = 1 from rfl,one_mul,diagPart,lapEntry,offPart,spatialRem,unitD,
    unitDD,s.spatial ht,s.spatial2 ht,Fin.sum_univ_succ] at a
  unfold source metric
  rw [unitEq]
  change matter 0 (chart unitN (sizeF h)) p (some i) (some j) = _
  rw [a]
  by_cases e : i = j
  · subst j
    by_cases f : i = 0 <;> simp [f]; ring
  · by_cases f : i = 0
    · have g : j ≠ 0 := by grind
      simp [e,g]
    · simp [e,f]
end Small

/-! ## Dominant energy condition -/
lemma axis_bd {B : ScalarField} {p : Event} {X : Axis → ℝ}
    (hx : FutureCausal (flatG B p) X) {b : ℝ} (e : B p = b^2) (i : Fin 3) :
    b*|X (some i)| ≤ X none := by
  apply le_of_sq_le_sq _ hx.1
  rw [mul_pow,← e]
  exact le_trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun j : Fin 3 => |X (some j)|^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
    (by rw [e]; positivity)) (causal_bd hx)

lemma mixed_dom {b r P Q F : ℝ} {M : Form} {X Y : Axis → ℝ}
    (x : 0 ≤ X none) (y : 0 ≤ Y none)
    (ex : ∀ i, b*|X (some i)| ≤ X none) (ey : ∀ i, b*|Y (some i)| ≤ Y none)
    (bp : 0 < b) (bd : |P|+2*|Q|+2*b*|F| ≤ b^2*r)
    (tt : M none none = r)
    (mix : ∀ i : Fin 3, M none (some i) = (if i = 0 then F else 0) ∧
      M (some i) none = (if i = 0 then F else 0))
    (sp : ∀ i j : Fin 3, M (some i) (some j) =
      (if i = j then (if i = 0 then P else Q) else 0)) :
    0 ≤ pairing M X Y := by
  have a (i : Fin 3) (c : ℝ) : -(|c| *(X none*Y none)) ≤ b^2*(c*X (some i)*Y (some i)) := by
    apply (abs_le.mp (show |b^2*(c*X (some i)*Y (some i))| ≤ |c| *(X none*Y none) from ?_)).1
    rw [abs_mul,abs_of_pos (pow_pos bp 2),abs_mul,abs_mul]
    convert mul_le_mul_of_nonneg_left (mul_le_mul (ex i) (ey i) (by positivity) x)
      (abs_nonneg c) using 1
    ring
  have u : |b^2*(F*X none*Y (some 0))| ≤ b*|F| *(X none*Y none) := by
    rw [abs_mul,abs_of_pos (pow_pos bp 2),abs_mul,abs_mul,abs_of_nonneg x]
    convert mul_le_mul_of_nonneg_left (ey 0) (show 0 ≤ b*|F| *X none by positivity) using 1 <;> ring
  have v : |b^2*(F*X (some 0)*Y none)| ≤ b*|F| *(X none*Y none) := by
    rw [abs_mul,abs_of_pos (pow_pos bp 2),abs_mul,abs_mul,abs_of_nonneg y]
    convert mul_le_mul_of_nonneg_left (ex 0) (show 0 ≤ b*|F| *Y none by positivity) using 1 <;> ring
  apply (mul_nonneg_iff_of_pos_left (pow_pos bp 2)).mp
  simp [pairing,Fintype.sum_option,Fin.sum_univ_succ,tt,fun i => (mix i).1,fun i => (mix i).2,sp]
  linarith only [a 0 P,a 1 Q,a 2 Q,(abs_le.mp u).1,(abs_le.mp v).1,
    mul_le_mul_of_nonneg_right bd (mul_nonneg x y)]

/-- The two transverse pressures cost at most twice the absolute spatial
second derivative plus bounded terms. The density identity absorbs that cost
even where d is very negative. -/
lemma budget {b r u y d a f : ℝ} (bp : 99/100 ≤ b) (up : 33/100 ≤ u)
    (yb : |y| ≤ 1/1000) (db : d ≤ 1/1000) (ab : |a| ≤ 1/25) (fb : |f| ≤ 1/100)
    (en : b^2*(r-3*u^2) = -(2*d+y^2)) :
    1/4 ≤ r ∧ |b^2*a+y^2|+2*|b^2*a+d|+2*b*|-2*f| ≤ b^2*r := by
  have b0 : 0 < b := by linarith
  have y2 : y^2 ≤ 1/1000000 := by nlinarith [sq_abs y,abs_nonneg y]
  have m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) up 2) (sq_nonneg b)
  have c : 9/10 ≤ b^2 := by nlinarith
  constructor
  · apply (mul_le_mul_iff_right₀ (pow_pos b0 2)).mp
    linarith
  · have p : |b^2*a| ≤ b^2*(1/25) := by
      rw [abs_mul,abs_of_pos (pow_pos b0 2)]; gcongr
    have g : |d| ≤ 2/1000-d := by rw [abs_le]; constructor <;> linarith
    have h := abs_add_le (b^2*a) (y^2)
    rw [abs_of_nonneg (sq_nonneg y)] at h
    rw [abs_mul (-2),abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    nlinarith [abs_add_le (b^2*a) d,mul_le_mul_of_nonneg_left fb b0.le]

namespace Small
variable {h : ℝ} (s : Small h)
include s

lemma root_bd (t z : ℝ) : 999/1000 ≤ root h t z ∧ root h t z ≤ 1001/1000 := by
  have a := abs_le.mp (s.cap t z)
  unfold root
  constructor
  · rw [Real.le_sqrt (by norm_num) (by linarith [s.le])]
    linarith [s.le]
  · rw [Real.sqrt_le_left (by norm_num)]
    linarith [s.le]

lemma b_bd {p : Event} (ht : p.1 ∈ Set.Icc (1:ℝ) 2) :
    99/100 ≤ sizeF h p ∧ sizeF h p ≤ 3 := by
  change _ ≤ dustScale p.1*root h p.1 (p.2 0) ∧ dustScale p.1*root h p.1 (p.2 0) ≤ _
  obtain ⟨a,b⟩ := dust_bd ht
  obtain ⟨c,d⟩ := s.root_bd p.1 (p.2 0)
  constructor <;> nlinarith

lemma wt_bd (t : ℝ) : |wt h t| ≤ 1/10000 := by
  have b : Real.sqrt h ≤ 1/100 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [s.le]⟩
  rw [wt,abs_mul,abs_of_nonneg (by positivity : 0 ≤ Real.sqrt h/100)]
  nlinarith [Real.abs_cos_le_one (phase h t),Real.sqrt_nonneg h]

lemma dx_bd (p : Event) : |dx h p| ≤ 1/5000 := by
  rw [dx,abs_div,abs_of_pos (s.fp p),div_le_iff₀ (s.fp p),abs_mul]
  have c : |co (p.2 0)| ≤ 1 := Real.abs_cos_le_one _
  nlinarith [s.bounds p,s.wt_bd p.1,abs_nonneg (wt h p.1)]

lemma dy_bd (p : Event) : |dy h p| ≤ 1/1000 := by
  have c : |coD (p.2 0)| ≤ 8 := by
    rw [coD,abs_mul,abs_neg,abs_of_pos (show 0 < freq by linarith [freq_bd])]
    nlinarith [freq_bd,show |sn (p.2 0)| ≤ 1 from Real.abs_sin_le_one _]
  rw [dy,abs_div,abs_of_pos (s.fp p),div_le_iff₀ (s.fp p),waveZ]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  nlinarith [s.bounds p,s.le,(shape_bd s.pos s.le (p.2 0)).1,wave_bd s.pos p.1,
    abs_nonneg (wave h p.1)]

lemma dzz_bd (p : Event) : dzz h p ≤ 1/1000 := by
  have c : |-freq^2*co (p.2 0)| ≤ 64 := by
    rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg freq)]
    nlinarith [freq_bd,show |co (p.2 0)| ≤ 1 from Real.abs_cos_le_one _,
      mul_le_of_le_one_right (sq_nonneg freq) (show |co (p.2 0)| ≤ 1 from Real.abs_cos_le_one _)]
  unfold dzz
  refine le_trans (sub_le_self _ (by positivity)) ?_
  rw [div_le_iff₀ (s.fp p),waveZZ]
  have b := abs_le.mp ((abs_mul (wave h p.1) (-freq^2*co (p.2 0))).le.trans
    (mul_le_mul (wave_bd s.pos p.1) c (abs_nonneg _) (div_nonneg s.pos.le (by norm_num))))
  linarith [s.bounds p,s.le,(shape_bd s.pos s.le (p.2 0)).2]

lemma dtz_bd (p : Event) : |dtz h p| ≤ 1/100 := by
  have c : |coD (p.2 0)| ≤ 8 := by
    rw [coD,abs_mul,abs_neg,abs_of_pos (show 0 < freq by linarith [freq_bd])]
    nlinarith [freq_bd,show |sn (p.2 0)| ≤ 1 from Real.abs_sin_le_one _]
  unfold dtz
  refine (abs_sub _ _).trans (add_le_add (b := 1/200) (d := 1/200) ?_ ?_ |>.trans (by norm_num))
  · rw [abs_div,abs_neg,abs_mul,abs_of_pos (s.fp p),div_le_iff₀ (s.fp p)]
    nlinarith [s.bounds p,s.wt_bd p.1,abs_nonneg (wt h p.1)]
  · rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [s.dx_bd p,s.dy_bd p,abs_nonneg (dx h p),abs_nonneg (dy h p)]

lemma stress_bd {p : Event} (ht : p.1 ∈ Set.Icc (1:ℝ) 2) : |stress0 h p| ≤ 1/25 := by
  have a : |wtt h p.1*co (p.2 0) / factor (standingWave h) p| ≤ 1/80 := by
    rw [abs_div,abs_mul,abs_of_pos (s.fp p),div_le_iff₀ (s.fp p)]
    have c : |co (p.2 0)| ≤ 1 := Real.abs_cos_le_one _
    have d : |wtt h p.1| ≤ 1/100 := by
      rw [wtt,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<100)]
      linarith [Real.abs_sin_le_one (phase h p.1)]
    nlinarith [s.bounds p,abs_nonneg (wtt h p.1)]
  have b := abs_le.mp (s.dx_bd p)
  unfold stress0
  rw [abs_le]
  constructor <;> nlinarith [base_bd ht,abs_le.mp a]

lemma speed_bd {p : Event} (ht : p.1 ∈ Set.Icc (1:ℝ) 2) :
    33/100 ≤ speed h p ∧ speed h p ≤ baseH p.1*(1+6/10000) := by
  rw [s.speed_eq (by linarith [ht.1])]
  constructor <;> linarith [base_bd ht,abs_le.mp (s.dx_bd p)]

lemma point {p : Event} (ht : p.1 ∈ Set.Icc (1:ℝ) 2) :
    1/4 ≤ dens h p ∧ Dominant 0 (metric dustScale (fun _ => 0) (standingWave h)) p := by
  have tp : 0 < p.1 := by linarith [ht.1]
  have a := budget (s.b_bd ht).1 (s.speed_bd ht).1 (s.dy_bd p) (s.dzz_bd p)
    (s.stress_bd ht) (s.dtz_bd p) (s.density tp)
  refine ⟨a.1,?_⟩
  intro X Y hx hy
  have e : metric dustScale (fun _ => 0) (standingWave h) = flatG (fun q => sizeF h q^2) := by
    funext q
    simp [metric,unitEq,unitN,flatG,sizeF]
  rw [e] at hx hy
  apply mixed_dom hx.1 hy.1 (axis_bd hx rfl) (axis_bd hy rfl) (s.reg tp).pos a.2
  · simp [dens,normalDensity,unitEq,unitN]
  · exact s.mix tp
  · intro i j
    rw [← show source h = matter 0 (metric dustScale (fun _ => 0) (standingWave h)) from rfl,
      s.spaceT tp]
    split_ifs <;> rfl

lemma adm : Admissible 1 2 0 h dustScale (fun _ => 0) (standingWave h) := by
  refine ⟨⟨fun _ => contDiff_const,fun _ _ _ => rfl⟩,s.smooth,fun t ht x =>
    ⟨by simpa using s.pos.le,s.cap t (x 0),(s.point (p := (t,x)) ht).2⟩⟩
end Small

/-! ## Integrated energy and density at the origin -/
def vol (h : ℝ) := sliceVolume dustScale (standingWave h)
def avg (h : ℝ) := normalMean dustScale (fun _ => 0) (standingWave h)
def mass (h : ℝ) := totalEnergy 0 dustScale (fun _ => 0) (standingWave h)
def md (h : ℝ) := meanDensity 0 dustScale (fun _ => 0) (standingWave h)

namespace Small
variable {h t : ℝ} (s : Small h)
include s

lemma cube (t : ℝ) (x : Space) :
    sizeF h (t,x)^3 ≤ dustScale t^3 * (1001/1000)^3 := by
  change (dustScale t*root h t (x 0))^3 ≤ _
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold root; positivity)
    (s.root_bd _ _).2 _) (pow_pos (dust_pos t) _).le

lemma volume (ht : t ∈ Set.Icc (1:ℝ) 2) :
    1/2 ≤ vol h t ∧ vol h t ≤ dustScale t^3 * (1001/1000)^3 := by
  have m := data_of_adm dustBG (by linarith [s.le]) s.adm ht
  have v : Moment 1 (fun x => sizeF h (t,x)^3) (vol h t) := by
    simpa only [one_mul,sizeF,vol] using plain m.vol
  refine ⟨(constM _).le v zero_lt_one ?_,v.le (constM _) zero_lt_one (s.cube t)⟩
  intro x
  exact le_trans (by norm_num : (1:ℝ)/2 ≤ (99/100)^3)
    (pow_le_pow_left₀ (by norm_num) (s.b_bd (p := (t,x)) ht).1 3)

lemma vp (ht : t ∈ Set.Icc (1:ℝ) 2) : 0 < vol h t :=
  lt_of_lt_of_le (by norm_num) (s.volume ht).1

lemma energy_pt (ht : t ∈ Set.Icc (1:ℝ) 2) (x : Space) :
    3*speed h (t,x)^2*sizeF h (t,x)^3 + sizeF h (t,x)*dy h (t,x)^2 ≤ 67/50 := by
  have hp : 0 < t := by linarith [ht.1]
  have e : 3 * baseH t^2 * dustScale t^3 = 4/3 := by
    rw [dust_cube hp,baseH]
    field_simp
    ring
  obtain ⟨u,v⟩ := s.speed_bd (p := (t,x)) ht
  change speed h (t,x) ≤ baseH t*(1+6/10000) at v
  have f := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) v 2)
    (by norm_num : (0:ℝ) ≤ 3)) (s.cube t x) (pow_pos (s.reg (p := (t,x)) hp).pos _).le
    (by positivity)
  have b := pow_le_pow_left₀ (abs_nonneg _) (s.dy_bd (t,x)) 2
  rw [sq_abs] at b
  have c := mul_le_mul (s.b_bd (p := (t,x)) ht).2 b (sq_nonneg _) (by norm_num)
  linarith only [e,f,c]

lemma energy (ht : t ∈ Set.Icc (1:ℝ) 2) :
    mass h t ≤ 67/50 ∧ 0 < md h t ∧ md h t ≤ 3 := by
  have m := data_of_adm dustBG (by linarith [s.le]) s.adm ht
  have v := s.vp ht
  have lo : 1/4 ≤ md h t := by
    have e := (m.vol.scale (1/4)).le m.density v fun x =>
      mul_le_mul_of_nonneg_right (s.point (p := (t,x)) ht).1 (pow_pos (m.bpos x) _).le
    rwa [mul_one] at e
  have u : mass h t ≤ 67/50 := by
    have e := (plain (m.density.add (m.div0.scale 2))).le (constM (67/50)) zero_lt_one
    unfold vol at v
    simp only [mul_zero,add_zero,meanDensity,div_mul_cancel₀ _ v.ne'] at e
    apply e
    intro x
    have hp : 0 < (t,x).1 := by simp; linarith [ht.1]
    change dens h (t,x)*sizeF h (t,x)^3+2*(sizeF h (t,x)*
      (lap (sizeF h) (t,x)+gradSq (sizeF h) (t,x))) ≤ _
    rw [(s.spatial_sum hp).1,(s.spatial_sum hp).2]
    linarith only [s.energy_pt ht x,congrArg (sizeF h (t,x) * ·) (s.density hp)]
  refine ⟨u,by linarith,?_⟩
  change mass h t / vol h t ≤ 3
  rw [div_le_iff₀ v]
  linarith [(s.volume ht).1]

lemma peak (ht : t ∈ Set.Icc (1:ℝ) 2) : 3/h ≤ dens h (t,0) := by
  have tp : 0 < (t,(0:Space)).1 := by simp; linarith [ht.1]
  have hp := s.pos
  have a : 30/h ≤ waveZZ h t 0 := by
    simp only [waveZZ,(shape_origin hp).2,co,mul_zero,Real.cos_zero,mul_one]
    have v : |wave h t * -freq^2| ≤ 1 := by
      rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg freq)]
      have b : freq^2 ≤ 64 := by nlinarith [freq_bd]
      nlinarith [wave_bd hp t,s.le,abs_nonneg (wave h t)]
    have b : 30/h + 1 ≤ freq^2/(100*h^2) := by
      field_simp
      nlinarith [s.le,freq_bd.1]
    linarith [abs_le.mp v]
  have f := s.fp (t,0)
  have j : 15/h ≤ waveZZ h t 0 / factor (standingWave h) (t,0) := by
    rw [le_div_iff₀ f]
    exact le_trans (by rw [div_mul_eq_mul_div]; gcongr; linarith [s.bounds (t,0)]) a
  have b := (s.reg tp).pos
  have k : sizeF h (t,0)^2 ≤ 9 := by nlinarith [(s.b_bd (p := (t,0)) ht).2]
  have e := s.density tp
  simp only [dzz,Pi.zero_apply,neg_div] at e
  apply (mul_le_mul_iff_right₀ (pow_pos b 2)).mp
  have u := mul_le_mul_of_nonneg_right k (show 0 ≤ 3/h by positivity)
  simp only [div_eq_mul_inv] at j u e ⊢
  linarith only [e,j,u,sq_nonneg (dy h (t,0)),mul_nonneg (sq_nonneg (sizeF h (t,0)))
    (sq_nonneg (speed h (t,0))),inv_pos.mpr hp]
end Small

/-! ## Half-period cancellation and the two observation times -/
lemma oneD {f : ℝ → ℝ} (c : Continuous f) :
    Moment 1 (fun x => f (x 0)) (∫ z in (0:ℝ)..1, f z) := by
  exact ⟨cell_int (c.comp (continuous_apply _)),by
    rw [cell_eval f c,integral_Ico_eq_integral_Ioc,intervalIntegral.integral_of_le zero_le_one,mul_one]⟩

lemma coC : Continuous co := continuous_iff_continuousAt.mpr fun z => (co_der z).continuousAt

lemma coMean : Moment 1 (fun x => co (x 0)) 0 := by
  have k : freq ≠ 0 := by linarith [freq_bd]
  have e := oneD coC
  unfold co at *
  rw [intervalIntegral.integral_comp_mul_left Real.cos k,integral_cos] at e
  simpa [freq] using e

lemma coSecond : Moment 1 (fun x => co (x 0)^2) (1/2) := by
  have k : freq ≠ 0 := by linarith [freq_bd]
  have e := oneD (f := fun z => co z^2) (coC.pow 2)
  unfold co at *
  rw [intervalIntegral.integral_comp_mul_left (fun y => Real.cos y^2) k,integral_cos_sq] at e
  have n : Real.sin freq = 0 := Real.sin_two_pi
  simp only [mul_zero,mul_one,n,Real.sin_zero,sub_zero,zero_add,smul_eq_mul] at e
  rwa [show freq⁻¹*(freq/2) = 1/2 by field_simp] at e

def drift (h t z : ℝ) := -(wt h t*co z)*root h t z
def gain (h t : ℝ) := ∫ z in (0:ℝ)..1, drift h t z

lemma driftPer (h t : ℝ) : Function.Periodic (drift h t) 1 := by
  intro z
  simp [drift,root,val,co,freq,corner,mul_add,Real.sin_add_two_pi,Real.cos_add_two_pi]

lemma shiftCo (z : ℝ) : co (z+1/2) = -co z := by
  unfold co freq
  rw [show 2*Real.pi*(z+1/2) = 2*Real.pi*z+Real.pi by ring,Real.cos_add_pi]

lemma shiftR (h z : ℝ) : corner h (z+1/2) = corner h z := by
  unfold corner
  rw [show 2*Real.pi*(z+1/2) = 2*Real.pi*z+Real.pi by ring,Real.sin_add_pi,neg_sq]

namespace Small
variable {h t : ℝ} (s : Small h)
include s

lemma zero (t : ℝ) : coordinateMean (standingWave h) t = 0 := by
  have j := (((coMean.scale (Real.sin (phase h t))).add
    ((oneD s.cornerC).sub (constM (centerR h)))).scale (h/100)).eq
  change coordinateMean (standingWave h) t =
    (h/100*(Real.sin (phase h t)*0+(centerR h-centerR h)))*1 at j
  simpa using j

lemma driftC (t : ℝ) : Continuous (drift h t) := by
  have := s.cornerC
  have := coC
  unfold drift root val
  fun_prop

lemma shifted (t : ℝ) : Moment 1 (fun x => drift h t (x 0+1/2)) (gain h t) := by
  have j := oneD (f := fun z => drift h t (z+1/2)) ((s.driftC t).comp (continuous_id.add continuous_const))
  rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm (1:ℝ),
    (driftPer h t).intervalIntegral_add_eq _ 0,zero_add] at j
  exact j

lemma rootSq (t z : ℝ) : root h t z^2 = 1-2*val h t z :=
  Real.sq_sqrt (by linarith [abs_le.mp (s.cap t z),s.le])

/-- Multiplication by the sum of the two roots cancels the static profile
exactly, leaving the square of the spatial cosine. -/
lemma pair (t z : ℝ) :
    (drift h t z + drift h t (z+1/2))*(root h t z + root h t (z+1/2)) =
      4*(wt h t*wave h t)*co z^2 := by
  unfold drift
  rw [shiftCo]
  have a := s.rootSq t (z+1/2)
  have b := s.rootSq t z
  unfold val at a b
  rw [shiftCo,shiftR] at a
  unfold wave
  linear_combination wt h t * co z * (a - b)

lemma rates (ht : t ∈ Set.Icc (1:ℝ) 2) :
    volumeRate dustScale (standingWave h) t = avg h t ∧
    (avg h t - hubble dustScale t)*vol h t = dustScale t^3*gain h t := by
  have tp : 0 < t := by linarith [ht.1]
  have m := data_of_adm dustBG (by linarith [s.le]) s.adm ht
  have v := s.vp ht
  constructor
  · have d := m.deriv.eq
    simp only [unitEq,unitN,one_mul,m.first.eq] at d
    exact mul_right_cancel₀ v.ne' d.symm
  have j := (m.first.sub (m.vol.scale (hubble dustScale t))).eq
  rw [mul_one] at j
  refine j.symm.trans ?_
  have k := ((oneD (s.driftC t)).scale (dustScale t^3)).eq
  rw [mul_one] at k
  refine Eq.trans ?_ k
  apply setIntegral_congr_fun (by rw [cell_pi]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ico)
  intro x _
  change speed h (t,x) * sizeF h (t,x)^3 - hubble dustScale t * sizeF h (t,x)^3 = _
  rw [s.speed_eq (p := (t,x)) tp,hub_eq tp]
  change (baseH t - wt h t*co (x 0)/(1-2*val h t (x 0))) * (dustScale t*root h t (x 0))^3 -
    baseH t*(dustScale t*root h t (x 0))^3 = dustScale t^3 * drift h t (x 0)
  have rp : 0 < root h t (x 0) := by linarith [s.root_bd t (x 0)]
  rw [← s.rootSq,drift]
  field_simp
  ring

lemma middle : avg h (3/2) = hubble dustScale (3/2) := by
  have z (x : ℝ) : drift h (3/2) x + drift h (3/2) (x+1/2) = 0 := by
    have e := s.pair (3/2) x
    rw [show wave h (3/2) = 0 by simp [wave,phase],mul_zero,mul_zero,zero_mul] at e
    exact (mul_eq_zero.mp e).resolve_right (by linarith [s.root_bd (3/2) x,s.root_bd (3/2) (x+1/2)])
  have a := ((oneD (s.driftC (3/2))).add (s.shifted (3/2))).eq
  simp only [z,cell_const,mul_one] at a
  have g : gain h (3/2) = 0 := by unfold gain at *; linarith
  have ht : (3:ℝ)/2 ∈ Set.Icc (1:ℝ) 2 := by constructor <;> norm_num
  have b := (s.rates ht).2
  rw [g,mul_zero] at b
  exact sub_eq_zero.mp ((mul_eq_zero.mp b).resolve_right (s.vp ht).ne')

lemma later {m : ℝ} (ht : t ∈ Set.Icc (1:ℝ) 2)
    (sc : m^3*(wt h t*wave h t) = 1/20000) :
    1/50000 ≤ m^3 * (avg h t - hubble dustScale t) := by
  have pt (z : ℝ) : 1/11000 * co z^2 ≤
      m^3 * (drift h t z + drift h t (z+1/2)) := by
    have r := s.root_bd t z
    have q := s.root_bd t (z+1/2)
    apply (mul_le_mul_iff_left₀ (show 0 < root h t z + root h t (z+1/2) by linarith)).mp
    rw [mul_assoc (m^3),s.pair]
    linarith only [congrArg (· * co z^2) sc,mul_le_mul_of_nonneg_left
      (show root h t z + root h t (z+1/2) ≤ 22/10 by linarith) (sq_nonneg (co z))]
  have a : 1/11000 * (1/2) ≤ m^3*(gain h t+gain h t) :=
    (coSecond.scale (1/11000)).le (((oneD (s.driftC t)).add (s.shifted t)).scale (m^3))
      zero_lt_one (fun x => pt (x 0))
  apply (mul_le_mul_iff_left₀ (s.vp ht)).mp
  rw [mul_assoc,(s.rates ht).2]
  linarith only [mul_le_mul_of_nonneg_left a (pow_pos (dust_pos t) 3).le,
    (s.volume ht).2,pow_pos (dust_pos t) 3]

lemma variance_pt {m : ℝ} (sc : m*Real.sqrt h = 1)
    (e : t = 3/2) (x : Space) :
    (dustScale t^3/11000)*co (x 0)^2 ≤
      m^2*((speed h (t,x)-hubble dustScale t)^2*sizeF h (t,x)^3) := by
  have tp : 0 < t := by linarith [e]
  have d : m*wt h t = 1/100 := by
    simp [wt,phase,e]
    linarith
  rw [s.speed_eq (p := (t,x)) tp,hub_eq tp]
  change _ ≤ m^2*((baseH t-wt h t*co (x 0)/(1-2*val h t (x 0))-baseH t)^2*
    (dustScale t*root h t (x 0))^3)
  rw [← s.rootSq]
  have rp : 0 < root h t (x 0) := by linarith [s.root_bd t (x 0)]
  have ap := dust_pos t
  have v : m^2*((baseH t-wt h t*co (x 0)/root h t (x 0)^2-baseH t)^2*
      (dustScale t*root h t (x 0))^3) =
      dustScale t^3*co (x 0)^2*(m*wt h t)^2 / root h t (x 0) := by
    field_simp
    ring
  rw [v,d,le_div_iff₀ rp]
  linarith only [mul_le_mul_of_nonneg_left (s.root_bd t (x 0)).2
    (show 0 ≤ dustScale t^3*co (x 0)^2 by positivity),show 0 ≤ dustScale t^3*co (x 0)^2 by positivity]

lemma variance {m : ℝ} (sc : m*Real.sqrt h = 1) (ht : t ∈ Set.Icc (1:ℝ) 2)
    (e : t = 3/2) :
    1/25000 ≤ m^2 * (sliceIntegral dustScale (standingWave h) t
      (fun p => (speed h p - avg h t)^2) / vol h t) := by
  have q := data_of_adm dustBG (by linarith [s.le]) s.adm ht
  have a := (coSecond.scale (dustScale t^3/11000)).le ((plain q.error).scale (m^2))
    zero_lt_one (s.variance_pt sc e)
  rw [show avg h t = hubble dustScale t by rw [e,s.middle]]
  apply (mul_le_mul_iff_left₀ (s.vp ht)).mp
  rw [mul_assoc (m^2)]
  change dustScale t^3/11000*(1/2) ≤ m^2*((sliceIntegral dustScale (standingWave h) t
    (fun p => (speed h p - hubble dustScale t)^2) / vol h t)*vol h t) at a
  linarith only [a,(s.volume ht).2,pow_pos (dust_pos t) 3]
end Small

lemma later_phase {m h t : ℝ} (mp : 0 < m) (hp : 0 < h) (hs : m*Real.sqrt h = 1)
    (hm : h = 1/m^2) (ts : t = 3/2 + Real.pi/(4*m)) :
    m^3*(wt h t*wave h t) = 1/20000 := by
  have rp := Real.sqrt_pos.mpr hp
  have e : phase h t = Real.pi/4 := by
    rw [phase,ts,add_sub_cancel_left]
    field_simp
    linarith only [hs]
  rw [wt,wave,e,Real.cos_pi_div_four,Real.sin_pi_div_four,
    show Real.sqrt h = 1/m from (eq_div_iff mp.ne').mpr (by rw [mul_comm,hs]),hm]
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

/-- C. The power 3/2 in B is best possible, also with bounded total energy and
diverging density contrast. With h = 1/m², both means vanish at all times, and shortly
after t = 3/2 both rate errors are at least h^(3/2)/50000. At t = 3/2 itself both averaged
rates equal the background rate, while the proper-volume variance of the local rate is
still at least h/25000. -/
theorem zero_mean_sharpness :
    ∀ m : ℕ, 100 ≤ m →
      let h : ℝ := 1 / (m : ℝ) ^ 2
      let Ψ := standingWave h
      let s : ℝ := 3 / 2 + Real.pi / (4 * m)
      Admissible 1 2 0 h dustScale (fun _ => 0) Ψ ∧
      (∀ t : ℝ, coordinateMean Ψ t = 0) ∧
      (∀ t ∈ Set.Icc (1 : ℝ) 2,
        totalEnergy 0 dustScale (fun _ => 0) Ψ t ≤ 67 / 50 ∧
        0 < meanDensity 0 dustScale (fun _ => 0) Ψ t ∧
        (m : ℝ) ^ 2 * meanDensity 0 dustScale (fun _ => 0) Ψ t ≤
          normalDensity 0 dustScale (fun _ => 0) Ψ (t, 0)) ∧
      s ∈ Set.Icc (1 : ℝ) 2 ∧
      1 / 50000 ≤ (m : ℝ) ^ 3 * (normalMean dustScale (fun _ => 0) Ψ s - hubble dustScale s) ∧
      1 / 50000 ≤ (m : ℝ) ^ 3 * (volumeRate dustScale Ψ s - hubble dustScale s) ∧
      normalMean dustScale (fun _ => 0) Ψ (3 / 2) = hubble dustScale (3 / 2) ∧
      volumeRate dustScale Ψ (3 / 2) = hubble dustScale (3 / 2) ∧
      1 / 25000 ≤ (m : ℝ) ^ 2 *
        (sliceIntegral dustScale Ψ (3 / 2) (fun p =>
          (localRate dustScale (fun _ => 0) Ψ p -
            normalMean dustScale (fun _ => 0) Ψ (3 / 2)) ^ 2) /
          sliceVolume dustScale Ψ (3 / 2)) := by
  intro m hm h Ψ s
  have mc : (100:ℝ) ≤ m := by exact_mod_cast hm
  have mp : 0 < (m:ℝ) := by linarith
  have sm : Small h := by
    unfold h
    exact ⟨by positivity,by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith⟩
  have hs : (m:ℝ)*Real.sqrt h = 1 := by
    rw [show h = 1/(m:ℝ)^2 from rfl,Real.sqrt_div (by norm_num),Real.sqrt_one,
      Real.sqrt_sq mp.le]
    field_simp
  have st : s ∈ Set.Icc (1:ℝ) 2 := by
    have v : Real.pi/(4*m) ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [Real.pi_le_four]
    unfold s
    constructor <;> linarith [show 0 < Real.pi/(4*m) by positivity]
  have ct : (3:ℝ)/2 ∈ Set.Icc (1:ℝ) 2 := by constructor <;> norm_num
  have late := sm.later st (later_phase mp sm.pos hs rfl rfl)
  refine ⟨sm.adm,sm.zero,?_,st,late,?_,sm.middle,?_,sm.variance hs ct rfl⟩
  · intro t ht
    obtain ⟨a,b,c⟩ := sm.energy ht
    refine ⟨a,b,le_trans (mul_le_mul_of_nonneg_left c (sq_nonneg (m:ℝ))) ?_⟩
    refine le_trans ?_ (sm.peak ht)
    unfold h
    field_simp
    exact le_rfl
  · unfold Ψ
    rw [(sm.rates st).1]
    exact late
  · exact (sm.rates ct).1.trans sm.middle

end WeakFieldMeans
