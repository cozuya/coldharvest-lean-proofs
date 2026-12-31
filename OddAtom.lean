module
public import Mathlib
@[expose] public section
noncomputable section

namespace OddAtom

open MeasureTheory ProbabilityTheory Filter
open scoped ContDiff Topology

/-- Three Cartesian coordinates, with ordinary vector addition. -/
abbrev Vec := Fin 3 → ℝ

/-- There are N = n + 2 atoms. Atom zero is the tag. -/
abbrev Atom (n : ℕ) := Fin (n + 2)

/-- A scalar coordinate is specified by an atom and a Cartesian direction. -/
abbrev Coord (n : ℕ) := Atom n × Fin 3

/-- Unwrapped positions, or velocities, of all the atoms. -/
abbrev Config (n : ℕ) := Coord n → ℝ

/-- A phase point consists of positions and velocities, in that order. -/
abbrev Phase (n : ℕ) := Config n × Config n

/-- Integer indices for the reciprocal lattice. -/
abbrev Wave := Fin 3 → ℤ

/-- Lebesgue measure on one closed fundamental box in configuration space. -/
def box (n : ℕ) (L : ℝ) : Measure (Config n) :=
  Measure.pi fun _ : Coord n => (volume : Measure ℝ).restrict (Set.Icc 0 L)

/-- Differentiation along one Cartesian coordinate. -/
def pd {ι : Type} [Fintype ι] [DecidableEq ι] (c : ι)
    (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single c 1)

/-- Independent integer multiples of L may be added to all scalar coordinates. -/
def BoxPeriodic {ι : Type} (L : ℝ) (f : (ι → ℝ) → ℝ) : Prop :=
  ∀ (x : ι → ℝ) (z : ι → ℤ), f (fun c => x c + (z c : ℝ) * L) = f x

variable {n : ℕ}

/-- The three coordinates belonging to atom i. -/
def point (x : Config n) (i : Atom n) : Vec := fun a => x (i, a)

/-- Smooth periodic energy, invariant under relabelling and common translations. -/
def IsEnergy (L : ℝ) (U : Config n → ℝ) : Prop :=
  ContDiff ℝ ∞ U ∧ BoxPeriodic L U ∧
    (∀ (σ : Equiv.Perm (Atom n)) (x : Config n),
      U (fun c => x (σ c.1, c.2)) = U x) ∧
    (∀ (x : Config n) (s : Vec), U (fun c => x c + s c.2) = U x)

/-- An even smooth periodic function of the separation vector. -/
def IsPair (L : ℝ) (p : Vec → ℝ) : Prop :=
  ContDiff ℝ ∞ p ∧ BoxPeriodic L p ∧ ∀ r : Vec, p (-r) = p r

/-- Half the ordered distinct-pair sum, counting each unordered pair once for even p. -/
def pairEnergy (p : Vec → ℝ) (x : Config n) : ℝ :=
  (∑ i : Atom n, ∑ j ∈ Finset.univ.erase i, p (point x i - point x j)) / 2

/-- The tag has mass μ and all other atoms have mass m. -/
def masses (m μ : ℝ) (i : Atom n) : ℝ := if i = 0 then μ else m

/-- Newton's vector field on unwrapped phase space. -/
def newtonField (U : Config n → ℝ) (M : Atom n → ℝ) (z : Phase n) : Phase n :=
  (z.2, fun c => -(pd c U z.1) / M c.1)

/-- A trajectory starting at z and satisfying Newton's equations at every real time. -/
def Solves (U : Config n → ℝ) (M : Atom n → ℝ) (z : Phase n)
    (q : ℝ → Phase n) : Prop :=
  q 0 = z ∧ ∀ t : ℝ, HasDerivAt q (newtonField U M (q t)) t

/-- The solution selected from the trajectory equation. Theorem A proves uniqueness. -/
def motion (U : Config n → ℝ) (M : Atom n → ℝ) (z : Phase n) : ℝ → Phase n :=
  Classical.epsilon (Solves U M z)

/-- The unnormalized configurational Gibbs weight, with temperature in energy units. -/
def boltzmann (T : ℝ) (U : Config n → ℝ) (x : Config n) : ℝ :=
  Real.exp (-U x / T)

/-- The configurational partition function. -/
def partition (L T : ℝ) (U : Config n → ℝ) : ℝ :=
  ∫ x, boltzmann T U x ∂(box n L)

/-- The Gibbs position law on one fundamental box. -/
def positions (L T : ℝ) (U : Config n → ℝ) : Measure (Config n) :=
  (box n L).withDensity (fun x => ENNReal.ofReal (boltzmann T U x / partition L T U))

/-- Independent centered Maxwell velocity components with variance T divided by mass. -/
def velocities (T : ℝ) (M : Atom n → ℝ) : Measure (Config n) :=
  Measure.pi fun c : Coord n => gaussianReal 0 (Real.toNNReal (T / M c.1))

/-- The independent product of the configurational and velocity laws. -/
def initial (L T : ℝ) (U : Config n → ℝ) (M : Atom n → ℝ) : Measure (Phase n) :=
  (positions L T U).prod (velocities T M)

/-- The phase of the reciprocal wave vector (2π/L)k at r. -/
def wavePhase (L : ℝ) (k : Wave) (r : Vec) : ℝ :=
  (2 * Real.pi / L) * ∑ a : Fin 3, (k a : ℝ) * r a

/-- Real coherent scattering in one realization, or its diagonal part when selfOnly is true. -/
def scatterSample (L m : ℝ) (U : Config n → ℝ) (selfOnly : Bool) (k : Wave)
    (t : ℝ) (z : Phase n) : ℝ :=
  let y := (motion U (masses m m) z t).1
  (∑ i : Atom n, ∑ j : Atom n,
    if selfOnly = true ∧ i ≠ j then 0
    else Real.cos (wavePhase L k (point y i - point z.1 j))) / ((n + 2 : ℕ) : ℝ)

/-- Real coherent or self intermediate scattering in the ordinary liquid. -/
def scattering (L T m : ℝ) (U : Config n → ℝ) (selfOnly : Bool) (k : Wave)
    (t : ℝ) : ℝ :=
  ∫ z, scatterSample L m U selfOnly k t z ∂(initial L T U (masses m m))

/-- Squared Euclidean displacement of the tag along its unwrapped trajectory. -/
def displacementSample (m μ : ℝ) (U : Config n → ℝ) (t : ℝ) (z : Phase n) : ℝ :=
  let y := (motion U (masses m μ) z t).1
  ∑ a : Fin 3, (y (0, a) - z.1 (0, a)) ^ 2

/-- The mean-square displacement with the specified mass of the tag. -/
def msd (L T m μ : ℝ) (U : Config n → ℝ) (t : ℝ) : ℝ :=
  ∫ z, displacementSample m μ U t z ∂(initial L T U (masses m μ))

/-- The two reciprocal-lattice records and the two scalar sixth derivatives. -/
structure Readings where
  statics : Wave → ℝ
  distinctFourth : Wave → ℝ
  ordinarySixth : ℝ
  taggedSixth : ℝ

/-- Four measurements from the actual Newtonian motions at one temperature and volume. -/
def readings (L T m μ : ℝ) (U : Config n → ℝ) : Readings where
  statics := fun k => scattering L T m U false k 0
  distinctFourth := fun k => iteratedDeriv 4
    (fun t => scattering L T m U false k t - scattering L T m U true k t) 0
  ordinarySixth := iteratedDeriv 6 (msd L T m m U) 0
  taggedSixth := iteratedDeriv 6 (msd L T m μ U) 0

/-- Entry (a,b) of the energy Hessian block with row atom i and column atom j. -/
def hEntry (U : Config n → ℝ) (i j : Atom n) (a b : Fin 3) (x : Config n) : ℝ :=
  pd (j, b) (pd (i, a) U) x

/-- Entry (a,b) of the Hessian of the trial pair potential. -/
def pEntry (p : Vec → ℝ) (a b : Fin 3) (r : Vec) : ℝ :=
  pd b (pd a p) r

/-- Squared Frobenius norm of the pair Hessian. -/
def curvatureSq (p : Vec → ℝ) (r : Vec) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, (pEntry p a b r) ^ 2

/-- Sum of squared errors in the derivatives of the tagged force with respect to other atoms. -/
def errorSq (U : Config n → ℝ) (p : Vec → ℝ) (x : Config n) : ℝ :=
  ∑ j ∈ Finset.univ.erase (0 : Atom n), ∑ a : Fin 3, ∑ b : Fin 3,
    (hEntry U 0 j a b x + pEntry p a b (point x 0 - point x j)) ^ 2

/-- Mean squared force-gradient error under the true position law. -/
def meanError (L T : ℝ) (U : Config n → ℝ) (p : Vec → ℝ) : ℝ :=
  ∫ x, errorSq U p x ∂(positions L T U)

/-- Finitely supported real coefficients indexed by reciprocal-lattice modes. -/
abbrev Coeff := Wave →₀ ℝ

/-- A finite linear combination of a record on reciprocal-lattice modes. -/
def combine (c : Coeff) (f : Wave → ℝ) : ℝ :=
  c.sum fun k a => a * f k

/-- Uniform approximation on all separations by finite cosine sums of period L. -/
def Approximates (L : ℝ) (f : Vec → ℝ) (c : ℕ → Coeff) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ l : ℕ, N ≤ l → ∀ r : Vec,
    |combine (c l) (fun k => Real.cos (wavePhase L k r)) - f r| < ε

/-- Finite-sum reconstruction using coefficients for p and for its squared Hessian norm. -/
def estimate (T m μ : ℝ) (r : Readings) (c d : Coeff) : ℝ :=
  let D := (m ^ 2 * r.ordinarySixth - μ ^ 2 * r.taggedSixth) /
    (2 * T * (1 / m - 1 / μ))
  let O := m ^ 3 * r.ordinarySixth / (2 * T) - D
  O - (2 * m ^ 2 / T) * combine c r.distinctFourth +
    combine d (fun k => r.statics k - 1)

open scoped NNReal Nat
open Set Function

section Flow
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {K : ℝ≥0} {F : E → E}

/-- Picard iteration on the full space of continuous curves. The factorial estimate
adapts Mathlib's Analysis.ODE.PicardLindelof argument to a global Lipschitz bound.
An iterate is contractive for every finite radius R. -/
lemma intervalFlow (h : LipschitzWith K F) (z : E) (R : ℝ) (hR : 0 < R) :
    ∃ q : ℝ → E, q 0 = z ∧ ∀ t ∈ Ioo (-R) R, HasDerivAt q (F (q t)) t := by
  have hr : -R ≤ R := by linarith
  let D := Icc (-R) R
  let P := projIcc (-R) R hr
  let B (u : C(D,E)) (s : ℝ) := F (u (P s))
  have hc (u : C(D,E)) : Continuous (B u) :=
    h.continuous.comp (u.continuous.comp (by unfold P; fun_prop))
  let Q (u : C(D,E)) (t : ℝ) := z + ∫ s in (0:ℝ)..t, B u s
  have hd (u : C(D,E)) (t : ℝ) : HasDerivAt (Q u) (B u t) t :=
    (intervalIntegral.integral_hasDerivAt_right ((hc u).intervalIntegrable 0 t)
      (hc u).stronglyMeasurable.stronglyMeasurableAtFilter (hc u).continuousAt).const_add z
  let A (u : C(D,E)) : C(D,E) := ⟨fun t => Q u t,
    (continuous_iff_continuousAt.mpr fun t => (hd u t).continuousAt).comp continuous_subtype_val⟩
  have step (u v : C(D,E)) (n : ℕ) (t : D) :
      dist (A^[n] u t) (A^[n] v t) ≤
        (K * |t.1 - 0|) ^ n / n.factorial * dist u v := by
    induction n generalizing t with
    | zero => simpa using ContinuousMap.dist_apply_le_dist (f := u) (g := v) t
    | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply', dist_eq_norm]
      change ‖(z + ∫ s in (0:ℝ)..t.val, B (A^[n] u) s) -
        (z + ∫ s in (0:ℝ)..t.val, B (A^[n] v) s)‖ ≤ _
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
        ((hc _).intervalIntegrable _ _) ((hc _).intervalIntegrable _ _)]
      calc
        _ ≤ ∫ s in uIoc (0:ℝ) t.val, (K:ℝ) ^ (n+1) * |s - 0| ^ n /
              n.factorial * dist u v := by
          rw [intervalIntegral.norm_intervalIntegral_eq]
          apply norm_integral_le_of_norm_le (Continuous.integrableOn_uIoc (by fun_prop))
          apply (ae_restrict_mem measurableSet_Ioc).mono
          intro s hs
          have hs' : s ∈ D := uIcc_subset_Icc (show (0:ℝ) ∈ D from
            ⟨by linarith, hR.le⟩) t.2 (uIoc_subset_uIcc hs)
          simp only [B, P, projIcc_of_mem hr hs', ← dist_eq_norm]
          apply (h.dist_le_mul _ _).trans
          rw [pow_succ', mul_assoc, mul_div_assoc, mul_assoc]
          gcongr
          simpa [mul_pow] using ih ⟨s, hs'⟩
        _ ≤ _ := by
          apply le_of_abs_le
          rw [← intervalIntegral.abs_intervalIntegral_eq, intervalIntegral.integral_mul_const,
            intervalIntegral.integral_div, intervalIntegral.integral_const_mul, abs_mul, abs_div,
            abs_mul, intervalIntegral.abs_intervalIntegral_eq, integral_pow_abs_sub_uIoc, abs_div,
            abs_pow, abs_pow, abs_dist, NNReal.abs_eq, abs_abs, mul_div, div_div, ← abs_mul,
            ← Nat.cast_succ, ← Nat.cast_mul, ← Nat.factorial_succ, Nat.abs_cast, ← mul_pow]
  obtain ⟨n, hn⟩ := ((FloorSemiring.tendsto_pow_div_factorial_atTop ((K:ℝ) * R)).eventually
    (gt_mem_nhds zero_lt_one)).exists
  have hcon : ContractingWith ⟨((K:ℝ) * R)^n / n.factorial, by positivity⟩ A^[n] := by
    refine ⟨hn, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    change _ ≤ ((K:ℝ) * R)^n / n.factorial * dist u v
    rw [ContinuousMap.dist_le (by positivity)]
    intro t
    apply (step u v n t).trans
    gcongr
    simpa using abs_le.mpr t.property
  obtain ⟨u, hu⟩ : ∃ u, IsFixedPt A u := ⟨_, hcon.isFixedPt_fixedPoint_iterate⟩
  refine ⟨Q u, by simp [Q], fun t ht => ?_⟩
  have he : B u t = F (Q u t) := by
    unfold B P
    rw [projIcc_of_mem hr (Ioo_subset_Icc_self ht)]
    exact congrArg F (congrArg (fun w : C(D,E) => w ⟨t,Ioo_subset_Icc_self ht⟩) hu.symm)
  rw [← he]
  exact hd u t

/-- Choose a solution out to radius |t| + 1. Uniqueness on intersections gives local
agreement with one fixed differentiable curve around each t. -/
lemma wholeFlow (h : LipschitzWith K F) (z : E) :
    ∃ q : ℝ → E, q 0 = z ∧ ∀ t, HasDerivAt q (F (q t)) t := by
  choose q hz hd using intervalFlow h z
  let r (t : ℝ) := |t| + 1
  have hp (t : ℝ) : 0 < r t := by unfold r; positivity
  have hm (t : ℝ) : t ∈ Ioo (-r t) (r t) :=
    abs_lt.mp (by unfold r; linarith)
  refine ⟨fun t => q (r t) (hp t) t, hz _ _, fun t => ?_⟩
  apply (hd _ (hp t) t (hm t)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (hm t)] with s hs
  let a := min (r t) (r s)
  have ha : 0 < a := lt_min (hp t) (hp s)
  have sub (b : ℝ) (hb : a ≤ b) : Ioo (-a) a ⊆ Ioo (-b) b :=
    Ioo_subset_Ioo (neg_le_neg hb) hb
  apply ODE_solution_unique_of_mem_Ioo (v := fun _ => F) (s := fun _ => univ)
    (f := q _ (hp s)) (g := q _ (hp t)) (fun _ _ => h.lipschitzOnWith)
    (show (0:ℝ) ∈ Ioo (-a) a from ⟨neg_neg_of_pos ha, ha⟩)
    (fun x hx => ⟨hd _ _ x (sub _ (min_le_right _ _) hx), trivial⟩)
    (fun x hx => ⟨hd _ _ x (sub _ (min_le_left _ _) hx), trivial⟩)
    ((hz _ _).trans (hz _ _).symm)
  exact abs_lt.mp (lt_min (abs_lt.mpr hs) (abs_lt.mpr (hm s)))

end Flow

lemma flow_cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℝ≥0} {F : E → E} (h : LipschitzWith K F) (q : E → ℝ → E)
    (hq : ∀ z, q z 0 = z ∧ ∀ t, HasDerivAt (q z) (F (q z t)) t) (t : ℝ) :
    Continuous fun z => q z t := by
  let g (x : E) (s : ℝ) := q x (s * t)
  have hd (x : E) (s : ℝ) : HasDerivAt (g x) (t • F (g x s)) s := by
    simpa [g, Function.comp_def] using ((hq x).2 (s*t)).scomp s
      ((hasDerivAt_id' s).mul_const t)
  have hl : LipschitzWith (‖t‖₊ * K) (fun z => t • F z) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, ← smul_sub, norm_smul, ← dist_eq_norm, NNReal.coe_mul,
      coe_nnnorm, mul_assoc]
    gcongr
    exact h.dist_le_mul _ _
  apply LipschitzWith.continuous (K := (Real.exp ((‖t‖₊ * K : ℝ≥0) : ℝ)).toNNReal)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have H := dist_le_of_trajectories_ODE (v := fun _ => fun z => t • F z)
    (a := 0) (b := 1) (f := g x) (g := g y) (fun _ => hl)
    (continuous_iff_continuousAt.mpr fun s => (hd x s).continuousAt).continuousOn
    (fun s _ => (hd x s).hasDerivWithinAt)
    (continuous_iff_continuousAt.mpr fun s => (hd y s).continuousAt).continuousOn
    (fun s _ => (hd y s).hasDerivWithinAt) (le_refl _) 1 (by simp)
  simpa [g, (hq x).1, (hq y).1, Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm] using H

lemma smooth_flow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} (hc : ContDiff ℝ ∞ F) {q : ℝ → E}
    (hd : ∀ t, HasDerivAt q (F (q t)) t) : ContDiff ℝ ∞ q := by
  have hq : Differentiable ℝ q := fun t => (hd t).differentiableAt
  rw [contDiff_infty]
  intro k
  induction k with
  | zero => simpa using hq.continuous
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, show deriv q = F ∘ q from
      funext fun t => (hd t).deriv]
    exact ⟨hq, by simp, ((contDiff_infty.mp hc) k).comp ih⟩

section Period
variable {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : ℝ}

omit [Fintype ι] in
lemma wrap (hL : 0 < L) (x : ι → ℝ) :
    ∃ z : ι → ℤ, (fun i => x i + (z i:ℝ)*L) ∈ Icc (0:ι → ℝ) (fun _ => L) := by
  refine ⟨fun i => -⌊x i / L⌋, ?_, ?_⟩
  · intro i
    simp only [Pi.zero_apply, Int.cast_neg]
    linarith [(le_div_iff₀ hL).mp (Int.floor_le (x i / L))]
  · intro i
    simp only [Int.cast_neg]
    linarith [(div_lt_iff₀ hL).mp (Int.lt_floor_add_one (x i / L))]

omit [NormedSpace ℝ E] [Fintype ι] in
lemma periodic_bound (hL : 0 < L) {f : (ι → ℝ) → E} (hc : Continuous f)
    (hp : ∀ x (z : ι → ℤ), f (fun i => x i + (z i:ℝ)*L) = f x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ι → ℝ)) (b := fun _ => L)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, (norm_nonneg _).trans (hC 0 ⟨le_rfl, fun _ => hL.le⟩), fun x => ?_⟩
  obtain ⟨z,hz⟩ := wrap hL x
  rw [← hp x z]
  exact hC _ hz

lemma shift_df {f : (ι → ℝ) → E} (a : ι → ℝ) (h : ∀ x, f (x+a) = f x) (x : ι → ℝ) :
    fderiv ℝ f (x+a) = fderiv ℝ f x := by
  rw [← fderiv_comp_add_right, show (fun x => f (x+a)) = f from funext h]

variable [DecidableEq ι] {f : (ι → ℝ) → ℝ}

lemma smooth_pd (hc : ContDiff ℝ ∞ f) (i : ι) : ContDiff ℝ ∞ (pd i f) :=
  (hc.fderiv_right (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).clm_apply contDiff_const

lemma period_pd (hp : BoxPeriodic L f) (i : ι) : BoxPeriodic L (pd i f) := by
  intro x z
  exact congrArg (fun D : (ι → ℝ) →L[ℝ] ℝ => D (Pi.single i 1))
    (shift_df (f := f) (fun j => (z j:ℝ)*L) (fun y => hp y z) x)

end Period

def acc (U : Config n → ℝ) (M : Atom n → ℝ) (x : Config n) : Config n :=
  fun c => -pd c U x / M c.1

lemma acc_reg {L : ℝ} {U : Config n → ℝ} (hU : IsEnergy L U) (M : Atom n → ℝ) :
    ContDiff ℝ ∞ (acc U M) ∧
    ∀ x (z : Coord n → ℤ), acc U M (fun i => x i + (z i:ℝ)*L) = acc U M x := by
  constructor
  · exact contDiff_pi.mpr fun i => (smooth_pd hU.1 i).neg.div_const _
  · intro x z
    funext i
    simp only [acc, period_pd hU.2.1 i x z]

lemma field_reg {L : ℝ} (hL : 0 < L) {U : Config n → ℝ} (hU : IsEnergy L U)
    (M : Atom n → ℝ) :
    ContDiff ℝ ∞ (newtonField U M) ∧ ∃ K, LipschitzWith K (newtonField U M) := by
  obtain ⟨hc,hp⟩ := acc_reg hU M
  refine ⟨contDiff_snd.prodMk (hc.comp contDiff_fst), ?_⟩
  obtain ⟨C,hC,hb⟩ := periodic_bound hL
    (hc.fderiv_right (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).continuous
    (fun x z => shift_df (fun i => (z i:ℝ)*L) (fun y => hp y z) x)
  have ha : LipschitzWith ⟨C,hC⟩ (acc U M) :=
    lipschitzWith_of_nnnorm_fderiv_le (hc.differentiable (by simp)) (fun x => hb x)
  have h₁ : LipschitzWith 1 (@Prod.fst (Config n) (Config n)) :=
    LipschitzWith.of_dist_le_mul fun x y => by simp [Prod.dist_eq]
  have h₂ : LipschitzWith 1 (@Prod.snd (Config n) (Config n)) :=
    LipschitzWith.of_dist_le_mul fun x y => by simp [Prod.dist_eq]
  exact ⟨_, h₂.prodMk (ha.comp h₁)⟩

/-- A. Global existence and uniqueness, smoothness in time and continuity in the initial state. -/
theorem global_motion (L : ℝ) (hL : 0 < L) (U : Config n → ℝ) (hU : IsEnergy L U)
    (M : Atom n → ℝ) (hM : ∀ i, 0 < M i) :
    (∀ z : Phase n, Solves U M z (motion U M z) ∧
      (∀ q : ℝ → Phase n, Solves U M z q → q = motion U M z) ∧
      ContDiff ℝ ∞ (motion U M z)) ∧
    (∀ t : ℝ, Continuous (fun z : Phase n => motion U M z t)) := by
  -- The Lipschitz estimate works for every fixed mass assignment.
  obtain ⟨hc,K,h⟩ := field_reg hL hU M
  have hs (z : Phase n) : Solves U M z (motion U M z) :=
    Classical.epsilon_spec (show ∃ q, Solves U M z q from wholeFlow h z)
  refine ⟨fun z => ⟨hs z, ?_, smooth_flow hc (hs z).2⟩, flow_cont h _ hs⟩
  intro q hq
  exact ODE_solution_unique_univ (v := fun _ => newtonField U M) (s := fun _ => univ)
    (fun _ => h.lipschitzOnWith) (fun t => ⟨hq.2 t, trivial⟩)
    (fun t => ⟨(hs z).2 t, trivial⟩) (hq.1.trans (hs z).1.symm)

section Laws
variable {L T : ℝ} {U : Config n → ℝ} {M : Atom n → ℝ}

instance boxFinite (L : ℝ) : IsFiniteMeasure (box n L) := by
  unfold box
  infer_instance

instance velProb (T : ℝ) (M : Atom n → ℝ) : IsProbabilityMeasure (velocities T M) := by
  unfold velocities
  infer_instance

lemma boundedInt {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] {f : α → ℝ} (hf : Continuous f)
    {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) : Integrable f ν :=
  (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ hb)

lemma laws (hL : 0 < L) (T : ℝ) (hU : IsEnergy L U) :
    Integrable (boltzmann T U) (box n L) ∧
    0 < partition L T U ∧ IsProbabilityMeasure (positions L T U) := by
  have hc : Continuous (boltzmann T U) := Real.continuous_exp.comp (hU.1.continuous.neg.div_const T)
  obtain ⟨C,_,hb⟩ := periodic_bound hL hc (fun x z => by simp [boltzmann, hU.2.1 x z])
  have hi : Integrable (boltzmann T U) (box n L) := boundedInt hc hb
  have hp (x : Config n) : 0 < boltzmann T U x := Real.exp_pos _
  have hz : 0 < partition L T U := by
    apply (integral_pos_iff_support_of_nonneg (fun x => (hp x).le) hi).mpr
    rw [show support (boltzmann T U) = univ from Set.eq_univ_of_forall
      (fun x => (hp x).ne'), box, Measure.pi_univ]
    simp only [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, Finset.prod_const]
    exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hL).ne')
  refine ⟨hi, hz, ⟨?_⟩⟩
  rw [positions, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hi.div_const (partition L T U))
      (ae_of_all _ fun x => div_nonneg (hp x).le hz.le), integral_div]
  change ENNReal.ofReal (partition L T U / partition L T U) = 1
  rw [div_self hz.ne', ENNReal.ofReal_one]

lemma initProb (hL : 0 < L) (T : ℝ) (hU : IsEnergy L U) (M : Atom n → ℝ) :
    IsProbabilityMeasure (initial L T U M) := by
  have := (laws hL T hU).2.2
  unfold initial
  infer_instance

/-- Finite moments of all orders. Products are controlled by doubling the exponent. -/
def Moments {α : Type} [MeasurableSpace α] (ν : Measure α) (f : α → ℝ) :=
  ∀ p : ENNReal, p ≠ ⊤ → MemLp f p ν

variable {α : Type} [MeasurableSpace α] {ν : Measure α} {f g : α → ℝ}

lemma Moments.add (hf : Moments ν f) (hg : Moments ν g) : Moments ν (fun x => f x + g x) :=
  fun p hp => (hf p hp).add (hg p hp)

lemma Moments.mul (hf : Moments ν f) (hg : Moments ν g) : Moments ν (fun x => f x * g x) := by
  intro p hp
  let q := (p⁻¹ / 2)⁻¹
  have hq : q ≠ ⊤ := by simp [q, ENNReal.div_eq_zero_iff, hp]
  have : ENNReal.HolderTriple q q p := ⟨by rw [show q⁻¹ = p⁻¹ / 2 from inv_inv _, ENNReal.add_halves]⟩
  exact (hf q hq).fun_mul (hg q hq)

lemma constMom [IsFiniteMeasure ν] (c : ℝ) : Moments ν (fun _ => c) :=
  fun _ _ => memLp_const _

lemma velMom (hL : 0 < L) (hU : IsEnergy L U) (c : Coord n) :
    Moments (initial L T U M) (fun z => |z.2 c|) := by
  have := (laws hL T hU).2.2
  intro p hp
  have he : MeasurePreserving (fun v : Config n => v c) (velocities T M)
      (gaussianReal 0 (Real.toNNReal (T / M c.1))) :=
    measurePreserving_eval (fun i : Coord n => gaussianReal 0 (Real.toNNReal (T / M i.1))) c
  exact ((memLp_id_gaussianReal' p hp).comp_measurePreserving
    (he.comp (measurePreserving_snd (μ := positions L T U)))).abs

end Laws

section Trajectories
variable {L T : ℝ} {U : Config n → ℝ} {M : Atom n → ℝ}

lemma sol (hL : 0 < L) (hU : IsEnergy L U) (M : Atom n → ℝ) (z : Phase n) :
    Solves U M z (motion U M z) := by
  obtain ⟨_,K,h⟩ := field_reg hL hU M
  exact Classical.epsilon_spec (show ∃ q, Solves U M z q from wholeFlow h z)

lemma fixedTime (hL : 0 < L) (hU : IsEnergy L U) (M : Atom n → ℝ) (t : ℝ) :
    Continuous (fun z => motion U M z t) := by
  obtain ⟨_,K,h⟩ := field_reg hL hU M
  exact flow_cont h _ (sol hL hU M) t

lemma posD (hL : 0 < L) (hU : IsEnergy L U) (M : Atom n → ℝ) (z : Phase n) (t : ℝ) :
    HasDerivAt (fun s => (motion U M z s).1) (motion U M z t).2 t :=
  (ContinuousLinearMap.fst ℝ (Config n) (Config n)).hasFDerivAt.comp_hasDerivAt t
    ((sol hL hU M z).2 t)

lemma velD (hL : 0 < L) (hU : IsEnergy L U) (M : Atom n → ℝ) (z : Phase n) (t : ℝ) :
    HasDerivAt (fun s => (motion U M z s).2) (acc U M (motion U M z t).1) t :=
  (ContinuousLinearMap.snd ℝ (Config n) (Config n)).hasFDerivAt.comp_hasDerivAt t
    ((sol hL hU M z).2 t)

lemma travel {f g : ℝ → ℝ} {R C : ℝ} (hR : 0 ≤ R) (hd : ∀ t, HasDerivAt f (g t) t)
    (hb : ∀ t, |t| ≤ R → |g t| ≤ C) (t : ℝ) (ht : |t| ≤ R) :
    |f t - f 0| ≤ C * R := by
  have hc := (abs_nonneg _).trans (hb t ht)
  have H := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (hd s).differentiableAt) (C := C)
    (fun s hs => by rw [(hd s).deriv, Real.norm_eq_abs]; exact hb s (abs_le.mpr hs))
    (convex_Icc (-R) R) (show (0:ℝ) ∈ Icc (-R) R from ⟨by linarith,hR⟩) (abs_le.mp ht)
  simpa using H.trans (mul_le_mul_of_nonneg_left (by simpa using ht : ‖t-0‖ ≤ R) hc)

lemma velBound (hL : 0 < L) (hU : IsEnergy L U) (M : Atom n → ℝ) (c : Coord n)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ b, Moments (initial L T U M) b ∧
      ∀ z t, |t| ≤ R → |(motion U M z t).2 c| ≤ b z := by
  have := initProb hL T hU M
  obtain ⟨hc,hp⟩ := acc_reg hU M
  obtain ⟨C,_,hb⟩ := periodic_bound hL hc.continuous hp
  refine ⟨_, (velMom hL hU c).add (constMom (C*R)), fun z t ht => ?_⟩
  have hh := travel (C := C) hR (fun s => hasDerivAt_pi.mp (velD hL hU M z s) c)
    (fun s _ => by simpa using (norm_le_pi_norm (acc U M (motion U M z s).1) c).trans (hb _)) t ht
  rw [(sol hL hU M z).1] at hh
  exact (abs_le.mpr (by constructor <;> linarith [(abs_le.mp hh).1, (abs_le.mp hh).2, neg_le_abs (z.2 c), le_abs_self (z.2 c)]))

lemma df_coords {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ)
    (x v : ι → ℝ) :
    fderiv ℝ f x v = ∑ i, pd i f x * v i := by
  have h : ∑ i, v i • (Pi.single i 1 : ι → ℝ) = v := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv => lhs; arg 2; rw [← h]
  simp [map_sum, pd, mul_comm]

/-- Time-dependent observables closed under differentiation. The shift w encodes
the initial position in a two-time separation. -/
inductive Obs (L : ℝ) (U : Config n → ℝ) (M : Atom n → ℝ) :
    (ℝ → Phase n → ℝ) → Prop where
  | frozen (f : Phase n → ℝ) (hc : Continuous f) (b : ℝ) (hb : ∀ z, |f z| ≤ b) :
      Obs L U M (fun _ z => f z)
  | const (a : ℝ) : Obs L U M (fun _ _ => a)
  | vel (c : Coord n) : Obs L U M (fun t z => (motion U M z t).2 c)
  | delta (c : Coord n) : Obs L U M (fun t z => (motion U M z t).1 c - z.1 c)
  | pos (f : Config n → ℝ) (hc : ContDiff ℝ ∞ f) (hp : BoxPeriodic L f)
      (w : Phase n → Config n) (hw : Continuous w) :
      Obs L U M (fun t z => f ((motion U M z t).1 + w z))
  | add {f g} (hf : Obs L U M f) (hg : Obs L U M g) :
      Obs L U M (fun t z => f t z + g t z)
  | mul {f g} (hf : Obs L U M f) (hg : Obs L U M g) :
      Obs L U M (fun t z => f t z * g t z)

variable {f g : ℝ → Phase n → ℝ}

lemma Obs.sum {ι : Type} (s : Finset ι) (F : ι → ℝ → Phase n → ℝ)
    (h : ∀ i, Obs L U M (F i)) : Obs L U M (fun t z => ∑ i ∈ s, F i t z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Obs.const (n := n) (M := M) (U := U) (L := L) 0
  | @insert a s ha ih => simp only [Finset.sum_insert ha]; exact (h a).add ih

lemma Obs.plain (f : Config n → ℝ) (hc : ContDiff ℝ ∞ f) (hp : BoxPeriodic L f) :
    Obs L U M (fun t z => f (motion U M z t).1) := by
  simpa using Obs.pos (M := M) (U := U) f hc hp (fun _ => 0) continuous_const

lemma Obs.next (hf : Obs L U M f) (hL : 0 < L) (hU : IsEnergy L U) :
    ∃ g, Obs L U M g ∧ ∀ z t, HasDerivAt (fun s => f s z) (g t z) t := by
  induction hf with
  | frozen F _ _ _ => exact ⟨_, .const 0, fun z t => hasDerivAt_const t (F z)⟩
  | const a => exact ⟨_, .const 0, fun _ t => hasDerivAt_const t a⟩
  | vel c =>
    obtain ⟨hc,hp⟩ := acc_reg hU M
    exact ⟨_, .plain (fun x => acc U M x c) (contDiff_pi.mp hc c)
      (fun x z => congrFun (hp x z) c), fun z t => hasDerivAt_pi.mp (velD hL hU M z t) c⟩
  | delta c => exact ⟨_, .vel c, fun z t =>
      (hasDerivAt_pi.mp (posD hL hU M z t) c).sub_const _⟩
  | pos F hc hp w hw =>
    refine ⟨_, Obs.sum Finset.univ _ (fun c =>
      (Obs.pos (pd c F) (smooth_pd hc c) (period_pd hp c) w hw).mul (.vel c)), fun z t => ?_⟩
    rw [← df_coords]
    exact ((hc.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((posD hL hU M z t).add_const (w z)))
  | add _ _ ih jh =>
    obtain ⟨_, ha, da⟩ := ih
    obtain ⟨_, hb, db⟩ := jh
    exact ⟨_, ha.add hb, fun z t => (da z t).add (db z t)⟩
  | mul hf hg ih jh =>
    obtain ⟨_, ha, da⟩ := ih
    obtain ⟨_, hb, db⟩ := jh
    exact ⟨_, (ha.mul hg).add (hf.mul hb), fun z t => (da z t).mul (db z t)⟩

lemma Obs.cts (hf : Obs L U M f) (hL : 0 < L) (hU : IsEnergy L U) (t : ℝ) :
    Continuous (f t) := by
  have hm := fixedTime hL hU M t
  induction hf with
  | frozen _ hc _ _ => exact hc
  | const => exact continuous_const
  | vel c => exact (continuous_apply c).comp hm.snd
  | delta c =>
    exact ((continuous_apply c).comp hm.fst).sub
      ((continuous_apply c).comp continuous_fst)
  | pos _ hc _ _ hw => exact hc.continuous.comp (hm.fst.add hw)
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh

lemma Obs.bound (hf : Obs L U M f) (hL : 0 < L) (hU : IsEnergy L U) (T R : ℝ)
    (hR : 0 ≤ R) :
    ∃ b, Moments (initial L T U M) b ∧ ∀ z t, |t| ≤ R → |f t z| ≤ b z := by
  have := initProb hL T hU M
  induction hf with
  | frozen F _ b hb => exact ⟨_, constMom b, fun z _ _ => hb z⟩
  | const a => exact ⟨_, constMom |a|, fun _ _ _ => le_rfl⟩
  | vel c => exact velBound hL hU M c R hR
  | delta c =>
    obtain ⟨b,hb,h⟩ := velBound (T := T) hL hU M c R hR
    refine ⟨_, hb.mul (constMom R), fun z t ht => ?_⟩
    have he := travel hR (fun s => hasDerivAt_pi.mp (posD hL hU M z s) c) (h z) t ht
    rwa [(sol hL hU M z).1] at he
  | pos F hc hp w _ =>
    obtain ⟨C,_,hb⟩ := periodic_bound hL hc.continuous hp
    exact ⟨_, constMom C, fun z t _ => by simpa using hb ((motion U M z t).1 + w z)⟩
  | add _ _ ih jh =>
    obtain ⟨_,ha,h⟩ := ih
    obtain ⟨_,hb,k⟩ := jh
    exact ⟨_, ha.add hb, fun z t ht => (abs_add_le _ _).trans (add_le_add (h z t ht) (k z t ht))⟩
  | mul _ _ ih jh =>
    obtain ⟨_,ha,h⟩ := ih
    obtain ⟨_,hb,k⟩ := jh
    refine ⟨_, ha.mul hb, fun z t ht => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (h z t ht) (k z t ht) (abs_nonneg _) ((abs_nonneg _).trans (h z t ht))

lemma Obs.int (hf : Obs L U M f) (hL : 0 < L) (hU : IsEnergy L U) (T t : ℝ) :
    Integrable (f t) (initial L T U M) := by
  have := initProb hL T hU M
  obtain ⟨b,hb,h⟩ := hf.bound hL hU T |t| (abs_nonneg _)
  apply ((hb 1 ENNReal.one_ne_top).integrable le_rfl).mono' (hf.cts hL hU t).aestronglyMeasurable
  exact ae_of_all _ fun z => by simpa using h z t le_rfl

lemma Obs.diffInt (hf : Obs L U M f) (hg : Obs L U M g)
    (hd : ∀ z t, HasDerivAt (fun s => f s z) (g t z) t)
    (hL : 0 < L) (hU : IsEnergy L U) (T t : ℝ) :
    HasDerivAt (fun s => ∫ z, f s z ∂initial L T U M) (∫ z, g t z ∂initial L T U M) t := by
  have := initProb hL T hU M
  let R := |t|+1
  obtain ⟨b,hb,h⟩ := hg.bound hL hU T R (by unfold R; positivity)
  have hs : Ioo (-R) R ∈ 𝓝 t := Ioo_mem_nhds (abs_lt.mp (by unfold R; linarith : |t| < R)).1
    (abs_lt.mp (by unfold R; linarith : |t| < R)).2
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := g) hs
    (Eventually.of_forall fun s => (hf.cts hL hU s).aestronglyMeasurable)
    (hf.int hL hU T t) (hg.cts hL hU t).aestronglyMeasurable
    (ae_of_all _ fun z s hs => by simpa using h z s (abs_lt.mpr hs).le)
    ((hb 1 ENNReal.one_ne_top).integrable le_rfl) (ae_of_all _ fun z s _ => hd z s)).2

lemma Obs.smooth (hf : Obs L U M f) (hL : 0 < L) (hU : IsEnergy L U) (T : ℝ) :
    ContDiff ℝ ∞ (fun t => ∫ z, f t z ∂initial L T U M) := by
  rw [contDiff_infty]
  intro k
  induction k generalizing f with
  | zero =>
    obtain ⟨_,hg,d⟩ := hf.next hL hU
    simpa using continuous_iff_continuousAt.mpr
      (fun t => (hf.diffInt hg d hL hU T t).continuousAt)
  | succ k ih =>
    obtain ⟨g,hg,d⟩ := hf.next hL hU
    have hd := hf.diffInt hg d hL hU T
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, funext (fun t => (hd t).deriv)]
    exact ⟨fun t => (hd t).differentiableAt, by simp, ih hg⟩

lemma wave_add_period (hL : 0 < L) (k : Wave) (x : Vec) (z : Wave) :
    wavePhase L k (fun a => x a + (z a : ℝ) * L) =
    wavePhase L k x + ((∑ a, k a * z a : ℤ) : ℝ) * (2 * Real.pi) := by
  unfold wavePhase
  push_cast
  simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
  field_simp

lemma waveObs (hL : 0 < L) (k : Wave) (i j : Atom n) :
    Obs L U M (fun t z => Real.cos (wavePhase L k
      (point (motion U M z t).1 i - point z.1 j))) := by
  let F := fun x : Config n => Real.cos (wavePhase L k (point x i))
  let w := fun (z : Phase n) (c : Coord n) => -z.1 (j,c.2)
  have hc : ContDiff ℝ ∞ F := by unfold F wavePhase point; fun_prop
  have hp : BoxPeriodic L F := by
    intro x z
    exact congrArg Real.cos (wave_add_period hL k (point x i) (fun a => z (i,a))) |>.trans
      (Real.cos_add_int_mul_two_pi _ _)
  simpa only [F, w, point, sub_eq_add_neg, Pi.add_def, Pi.neg_def] using!
    (Obs.pos (U := U) (M := M) F hc hp w (by unfold w; fun_prop))

lemma scatterObs (hL : 0 < L) (m : ℝ) (s : Bool) (k : Wave) :
    Obs L U (masses m m) (scatterSample L m U s k) := by
  unfold scatterSample
  simp only [div_eq_mul_inv]
  apply Obs.mul _ (.const _)
  apply Obs.sum
  intro i
  apply Obs.sum
  intro j
  by_cases h : s = true ∧ i ≠ j
  · simp only [ite_eq_left h]; exact .const _
  · simp only [ite_eq_right h]; exact waveObs hL k i j

lemma dispObs (m μ : ℝ) :
    Obs L U (masses m μ) (displacementSample m μ U) := by
  unfold displacementSample
  simp only [sq]
  exact Obs.sum _ _ (fun a => (Obs.delta (0,a)).mul (.delta (0,a)))

end Trajectories

/-- B. The canonical laws and all trajectory averages used in the data are well defined and smooth. -/
theorem smooth_data (L T m μ : ℝ) (hL : 0 < L) (hT : 0 < T)
    (hm : 0 < m) (hμ : 0 < μ) (U : Config n → ℝ) (hU : IsEnergy L U) :
    Integrable (boltzmann T U) (box n L) ∧
    0 < partition L T U ∧
    IsProbabilityMeasure (positions L T U) ∧
    IsProbabilityMeasure (initial L T U (masses m μ)) ∧
    (∀ (s : Bool) (k : Wave),
      (∀ t : ℝ, Integrable (scatterSample L m U s k t) (initial L T U (masses m m))) ∧
      ContDiff ℝ ∞ (scattering L T m U s k)) ∧
    (∀ t : ℝ, Integrable (displacementSample m μ U t) (initial L T U (masses m μ))) ∧
    ContDiff ℝ ∞ (msd L T m μ U) := by
  -- Positivity is needed later for the moment identities.
  obtain ⟨hi,hz,hp⟩ := laws hL T hU
  exact ⟨hi,hz,hp,initProb hL T hU _, fun s k =>
    ⟨(scatterObs hL m s k).int hL hU T, (scatterObs hL m s k).smooth hL hU T⟩,
    (dispObs m μ).int hL hU T, (dispObs m μ).smooth hL hU T⟩

section PartialDerivatives
variable {ι : Type} [Fintype ι] [DecidableEq ι] {f g : (ι → ℝ) → ℝ}

omit [DecidableEq ι] in
lemma pd_line (hf : ContDiff ℝ ∞ f) (x v : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • v)) (fderiv ℝ f (x + t • v) v) t := by
  apply ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t)
  simpa using ((hasDerivAt_id' t).smul_const v).const_add x

lemma pd_at (hf : ContDiff ℝ ∞ f) (x : ι → ℝ) (i : ι) :
    HasDerivAt (fun s : ℝ => f (x + s • Pi.single i 1)) (pd i f x) 0 := by
  simpa [pd] using pd_line hf x (Pi.single i 1) 0

lemma pd_mul_const (hf : ContDiff ℝ ∞ f) (c : ℝ) (i : ι) :
    pd i (fun x => c * f x) = fun x => c * pd i f x := by
  funext x
  exact (pd_at (contDiff_const.mul hf) x i).unique ((pd_at hf x i).const_mul c)

lemma pd_sum {κ : Type} {s : Finset κ} {F : κ → (ι → ℝ) → ℝ}
    (h : ∀ j ∈ s, ContDiff ℝ ∞ (F j)) (i : ι) :
    pd i (fun x => ∑ j ∈ s, F j x) = fun x => ∑ j ∈ s, pd i (F j) x := by
  funext x
  simp only [pd, fderiv_fun_sum (fun j hj => (h j hj).differentiable (by simp) x),
    sum_apply]

lemma pd_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : ι) :
    pd i (fun x => f x - g x) = fun x => pd i f x - pd i g x := by
  funext x
  exact (pd_at (hf.sub hg) x i).unique ((pd_at hf x i).sub (pd_at hg x i))

lemma pd_neg_arg (hf : ContDiff ℝ ∞ f) (i : ι) :
    pd i (fun x => f (-x)) = fun x => (-1:ℝ) * pd i f (-x) := by
  funext x
  have h := pd_line hf (-x) (-(Pi.single i 1)) 0
  simp only [zero_smul, add_zero, map_neg, smul_neg, ← neg_add] at h
  rw [neg_one_mul]
  exact (pd_at (hf.comp contDiff_id.neg) x i).unique h
end PartialDerivatives

section Pairs
variable {L : ℝ} {p : Vec → ℝ} {U : Config n → ℝ}

def sep (i j : Atom n) (x : Config n) : Vec := point x i - point x j

lemma sep_cd (i j : Atom n) : ContDiff ℝ ∞ (sep i j) := by
  unfold sep point
  fun_prop

lemma sep_per (hp : BoxPeriodic L p) (i j : Atom n) :
    BoxPeriodic L (fun x => p (sep i j x)) := by
  intro x z
  convert hp (sep i j x) (fun a => z (i,a) - z (j,a)) using 2
  ext a
  simp [sep, point]
  ring

lemma pair_reg (hp : IsPair L p) : IsEnergy L (pairEnergy (n := n) p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      hp.1.comp (sep_cd i j)).div_const _
  · intro x z
    unfold pairEnergy
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      sep_per hp.2.1 i j x z
  · intro σ x
    unfold pairEnergy
    congr 1
    apply Fintype.sum_equiv σ
    intro i
    exact Finset.sum_equiv σ (by simp) (fun _ _ => rfl)
  · intro x v
    have e (i : Atom n) : point (fun c => x c + v c.2) i = point x i + v := rfl
    simp only [pairEnergy, e, add_sub_add_right_eq_sub]

lemma pd_sep (hp : ContDiff ℝ ∞ p) (i j l : Atom n) (a : Fin 3) :
    pd (l,a) (fun x => p (sep i j x)) = fun x =>
      ((if i = l then 1 else 0) - (if j = l then 1 else 0) : ℝ) * pd a p (sep i j x) := by
  funext x
  let d : ℝ := (if i = l then 1 else 0) - (if j = l then 1 else 0)
  have he (s : ℝ) : sep i j (x + s • Pi.single (l,a) 1) =
      sep i j x + s • (d • Pi.single a 1) := by
    ext b
    simp [sep, point, Pi.single_apply, d]
    split_ifs <;> simp_all only [and_true, and_false] <;> first | ring1 | grind
  have h := pd_at (hp.comp (sep_cd i j)) x (l,a)
  simp only [Function.comp_def, he] at h
  have h' := pd_line hp (sep i j x) (d • Pi.single a 1) 0
  simp only [zero_smul, add_zero, map_smul, smul_eq_mul] at h'
  exact h.unique h'

lemma p_even (hp : IsPair L p) (a b : Fin 3) (r : Vec) :
    pEntry p a b (-r) = pEntry p a b r := by
  have h := congrFun (congrArg (pd b) (pd_neg_arg hp.1 a)) r
  rw [show (fun x => p (-x)) = p from funext hp.2.2,
    pd_mul_const (f := fun x => pd a p (-x)) ((smooth_pd hp.1 a).comp contDiff_id.neg),
    pd_neg_arg (smooth_pd hp.1 a)] at h
  simpa [pEntry] using h.symm

lemma curv_pair (hp : IsPair L p) : IsPair L (curvatureSq p) := by
  refine ⟨ContDiff.sum fun a _ => ContDiff.sum fun b _ =>
    (smooth_pd (smooth_pd hp.1 a) b).pow _, ?_, ?_⟩
  · intro x z
    unfold curvatureSq pEntry
    simp only [period_pd (period_pd hp.2.1 _) _ x z]
  · intro x
    simp only [curvatureSq, p_even hp]

lemma hsum {κ : Type} {s : Finset κ} {F : κ → Config n → ℝ}
    (h : ∀ j ∈ s, ContDiff ℝ ∞ (F j)) (i j : Atom n) (a b : Fin 3) (x : Config n) :
    hEntry (fun y => ∑ k ∈ s, F k y) i j a b x = ∑ k ∈ s, hEntry (F k) i j a b x := by
  rw [hEntry, pd_sum h, pd_sum (fun k hk => smooth_pd (h k hk) (i,a))]
  rfl

lemma hsep (hp : IsPair L p) {i j : Atom n} (hij : i ≠ j) (a b : Fin 3)
    (x : Config n) (u v : Atom n) :
    hEntry (fun y => p (sep u v y)) i j a b x =
      (if u = i ∧ v = j then -pEntry p a b (sep i j x) else 0) +
      (if u = j ∧ v = i then -pEntry p a b (sep i j x) else 0) := by
  have hc : ContDiff ℝ ∞ (fun y => pd a p (sep u v y)) :=
    (smooth_pd hp.1 a).comp (sep_cd u v)
  rw [hEntry, pd_sep hp.1, pd_mul_const hc, pd_sep (smooth_pd hp.1 a)]
  have he : pd b (pd a p) (sep j i x) = pd b (pd a p) (sep i j x) := by
    simpa [pEntry, sep] using p_even hp a b (sep i j x)
  unfold pEntry
  split_ifs <;> simp_all

lemma pair_hess (hp : IsPair L p) {i j : Atom n} (hij : i ≠ j) (a b : Fin 3)
    (x : Config n) :
    hEntry (pairEnergy p) i j a b x = -pEntry p a b (sep i j x) := by
  let F (u v : Atom n) (y : Config n) := p (sep u v y)
  let G (u : Atom n) (y : Config n) := ∑ v ∈ Finset.univ.erase u, F u v y
  have hf (u v : Atom n) : ContDiff ℝ ∞ (F u v) := hp.1.comp (sep_cd u v)
  have hg (u : Atom n) : ContDiff ℝ ∞ (G u) := ContDiff.sum fun v _ => hf u v
  have hs : ContDiff ℝ ∞ (fun y => ∑ u, G u y) := ContDiff.sum fun u _ => hg u
  have he : pairEnergy (n := n) p = fun y => (2:ℝ)⁻¹ * ∑ u, G u y := by
    ext y
    rw [pairEnergy, div_eq_inv_mul]
    rfl
  rw [he, hEntry, pd_mul_const hs, pd_mul_const (smooth_pd hs _)]
  change (2:ℝ)⁻¹ * hEntry (fun y => ∑ u, G u y) i j a b x = _
  rw [hsum (fun u _ => hg u)]
  have hrow (u : Atom n) :
      hEntry (G u) i j a b x =
        (if u = i then -pEntry p a b (sep i j x) else 0) +
        (if u = j then -pEntry p a b (sep i j x) else 0) := by
    unfold G
    rw [hsum (fun v _ => hf u v)]
    simp only [F, hsep hp hij, Finset.sum_add_distrib, ite_and]
    by_cases hi : u = i
    · simp [hi,hij,Ne.symm hij]
    by_cases hj : u = j
    · simp [hj,hij,Ne.symm hij]
    simp [hi,hj]
  simp only [hrow, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

lemma hcd (hU : ContDiff ℝ ∞ U) (i j : Atom n) (a b : Fin 3) :
    ContDiff ℝ ∞ (hEntry U i j a b) := smooth_pd (smooth_pd hU _) _

lemma hper (hU : BoxPeriodic L U) (i j : Atom n) (a b : Fin 3) :
    BoxPeriodic L (hEntry U i j a b) := period_pd (period_pd hU _) _

lemma error_reg (hU : IsEnergy L U) (hp : IsPair L p) :
    ContDiff ℝ ∞ (errorSq U p) ∧ BoxPeriodic L (errorSq U p) := by
  constructor
  · exact ContDiff.sum fun j _ => ContDiff.sum fun a _ => ContDiff.sum fun b _ =>
      ((hcd hU.1 0 j a b).add ((smooth_pd (smooth_pd hp.1 a) b).comp (sep_cd 0 j))).pow _
  · intro x z
    unfold errorSq
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    rw [hper hU.2.1 _ _ _ _ x z]
    exact congrArg (fun t => (hEntry U 0 j a b x + t)^2)
      (sep_per (period_pd (period_pd hp.2.1 a) b) 0 j x z)

lemma pos_int {f : Config n → ℝ} (hL : 0 < L) (hU : IsEnergy L U) (T : ℝ)
    (hc : Continuous f) (hp : BoxPeriodic L f) : Integrable f (positions L T U) := by
  have := (laws hL T hU).2.2
  obtain ⟨_,_,hb⟩ := periodic_bound hL hc hp
  exact boundedInt hc hb

lemma error_int (hL : 0 < L) (hU : IsEnergy L U) (hp : IsPair L p) (T : ℝ) :
    Integrable (errorSq U p) (positions L T U) :=
  pos_int hL hU T (error_reg hU hp).1.continuous (error_reg hU hp).2

/-- A continuous nonnegative periodic observable with zero Gibbs integral vanishes
everywhere. The positive density gives equality almost everywhere on the box,
and the closed box is the closure of its interior. -/
lemma pos_zero {T : ℝ} {f : Config n → ℝ} (hL : 0 < L) (hU : IsEnergy L U)
    (hc : Continuous f) (hp : BoxPeriodic L f) (hn : 0 ≤ f)
    (hz : ∫ x, f x ∂positions L T U = 0) (x : Config n) : f x = 0 := by
  have ha := (integral_eq_zero_iff_of_nonneg hn (pos_int hL hU T hc hp)).mp hz
  have hd : box n L ≪ positions L T U := by
    apply withDensity_absolutelyContinuous'
    · have hb : Continuous (boltzmann T U) := Real.continuous_exp.comp
        (hU.1.continuous.neg.div_const T)
      exact (hb.div_const _).measurable.ennreal_ofReal.aemeasurable
    · exact ae_of_all _ fun y =>
        (ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) (laws hL T hU).2.1)).ne'
  have he : f =ᵐ[box n L] 0 := ha.filter_mono hd.ae_le
  rw [box, ← Measure.restrict_pi_pi] at he
  have heq := Measure.eqOn_of_ae_eq he hc.continuousOn continuous_const.continuousOn
    (by rw [interior_pi_set (finite_univ), closure_pi_set]; simp only [closure_interior_Icc hL.ne, Subset.rfl])
  obtain ⟨z,hz'⟩ := wrap hL x
  rw [← hp x z]
  apply heq
  exact fun i _ => ⟨hz'.1 i,hz'.2 i⟩

lemma zero_error_hess {T : ℝ} (hL : 0 < L) (hU : IsEnergy L U) (hp : IsPair L p)
    (hz : meanError L T U p = 0) (j : Atom n) (hj : j ≠ 0)
    (a b : Fin 3) (x : Config n) :
    hEntry (fun y => U y - pairEnergy p y) 0 j a b x = 0 := by
  have he := pos_zero hL hU (error_reg hU hp).1.continuous (error_reg hU hp).2
    (fun y => by change 0 ≤ errorSq U p y; unfold errorSq; positivity) hz x
  unfold errorSq at he
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp he j
    (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp h1 a
    (Finset.mem_univ _)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h2 b
    (Finset.mem_univ _)
  have hc := (pair_reg (n := n) hp).1
  rw [hEntry, pd_sub hU.1 hc, pd_sub (smooth_pd hU.1 _) (smooth_pd hc _)]
  change hEntry U 0 j a b x - hEntry (pairEnergy p) 0 j a b x = 0
  rw [pair_hess hp hj.symm, sub_neg_eq_add]
  exact sq_eq_zero_iff.mp h3

lemma trial_zero (hp : IsPair L p) (L' T : ℝ) : meanError (n := n) L' T (pairEnergy p) p = 0 := by
  apply integral_eq_zero_of_ae
  apply ae_of_all
  intro x
  unfold errorSq
  apply Finset.sum_eq_zero
  intro j hj
  have hij := (Finset.mem_erase.mp hj).1.symm
  simp [pair_hess hp hij, sep]

def relabel (σ : Equiv.Perm (Atom n)) (x : Config n) : Config n :=
  fun c => x (σ c.1, c.2)

lemma pd_perm {f g : Config n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (σ : Equiv.Perm (Atom n)) (he : ∀ x, f (relabel σ x) = g x)
    (i : Atom n) (a : Fin 3) (x : Config n) :
    pd (i,a) f (relabel σ x) = pd (σ i,a) g x := by
  have h := pd_at hg x (σ i,a)
  have eq (s : ℝ) : g (x + s • Pi.single (σ i,a) 1) =
      f (relabel σ x + s • Pi.single (i,a) 1) := by
    rw [← he]
    congr 1
    ext ⟨j,b⟩
    simp [relabel, Pi.single_apply]
  simp_rw [eq] at h
  exact (pd_at hf _ _).unique h

lemma h_perm (hU : IsEnergy L U) (σ : Equiv.Perm (Atom n))
    (i j : Atom n) (a b : Fin 3) (x : Config n) :
    hEntry U i j a b (relabel σ x) = hEntry U (σ i) (σ j) a b x :=
  pd_perm (smooth_pd hU.1 _) (smooth_pd hU.1 _) σ
    (pd_perm hU.1 hU.1 σ (hU.2.2.1 σ) i a) j b x

lemma same_value {f : Config n → ℝ} (hf : ContDiff ℝ ∞ f)
    (x y : Config n) (h : ∀ u c, pd c f u * (y - x) c = 0) : f y = f x := by
  have hd (s : ℝ) := pd_line hf x (y-x) s
  have hz (s : ℝ) : fderiv ℝ f (x + s • (y-x)) (y-x) = 0 := by
    rw [df_coords]
    exact Finset.sum_eq_zero fun i _ => h _ _
  simpa using is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv.trans (hz s)) 1 0

/-- Use common translations to fix atom zero. Vanishing mixed entries then make
each tagged force component constant, and periodicity makes it zero. -/
lemma rigid (hL : 0 < L) (hU : IsEnergy L U)
    (h : ∀ j : Atom n, j ≠ 0 → ∀ a b x, hEntry U 0 j a b x = 0)
    (x : Config n) : U x = U 0 := by
  have hc (a : Fin 3) (y : Config n) : pd (0,a) U y = pd (0,a) U 0 := by
    let v : Config n := fun c => -y (0,c.2)
    have he (u : Config n) : U (u+v) = U u := hU.2.2.2 u (fun b => -y (0,b))
    have hd : pd (0,a) U (y+v) = pd (0,a) U y := by
      unfold pd
      rw [shift_df v he y]
    rw [← hd]
    apply same_value (smooth_pd hU.1 _)
    rintro u ⟨j,b⟩
    by_cases hj : j = 0
    · simp [hj,v]
    · exact mul_eq_zero_of_left (h j hj a b u) _
  have hz (a : Fin 3) : pd (0,a) U 0 = 0 := by
    let d := pd (0,a) U 0
    let e : Config n := Pi.single (0,a) 1
    have hd (s : ℝ) : HasDerivAt (fun t : ℝ => U (t • e) - t*d) 0 s := by
      have ht := pd_line hU.1 0 e s
      simp only [zero_add] at ht
      change HasDerivAt _ (pd (0,a) U (s • e)) s at ht
      rw [hc] at ht
      simpa [d] using! ht.sub ((hasDerivAt_id' s).mul_const d)
    have hv := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) L 0
    have he : U (L • e) = U 0 := by
      convert hU.2.1 0 (Pi.single (0,a) 1) using 2
      ext c
      simp [e, Pi.single_apply]
    simp only [he, zero_smul, zero_mul, sub_zero] at hv
    exact (mul_eq_zero.mp (show L*d = 0 by linarith)).resolve_left hL.ne'
  apply same_value hU.1
  rintro u ⟨i,a⟩
  have hh := pd_perm hU.1 hU.1 (Equiv.swap 0 i) (hU.2.2.1 _) 0 a u
  rw [hc, hz, Equiv.swap_apply_left] at hh
  rw [← hh, zero_mul]

lemma error_rigid {T : ℝ} (hL : 0 < L) (hU : IsEnergy L U) (hp : IsPair L p)
    (hz : meanError L T U p = 0) : ∃ C, ∀ x, U x = pairEnergy p x + C := by
  have hv := pair_reg (n := n) hp
  have hw : IsEnergy L (fun x => U x - pairEnergy p x) :=
    ⟨hU.1.sub hv.1, fun x z => by simp only [hU.2.1 x z, hv.2.1 x z],
      fun σ x => by simp only [hU.2.2.1 σ x, hv.2.2.1 σ x],
      fun x s => by simp only [hU.2.2.2 x s, hv.2.2.2 x s]⟩
  refine ⟨U 0 - pairEnergy p (0:Config n), fun x => ?_⟩
  have := rigid hL hw (zero_error_hess hL hU hp hz) x
  linarith

lemma readings_const {V : Config n → ℝ} {C : ℝ} (h : ∀ x, U x = V x + C)
    (L T m μ : ℝ) : readings L T m μ U = readings L T m μ V := by
  have hpd (c : Coord n) : pd c U = pd c V := by
    rw [show U = fun x => V x + C from funext h]
    ext x
    rw [pd, fderiv_add_const]
    rfl
  have hf (M : Atom n → ℝ) : newtonField U M = newtonField V M := by
    funext z
    simp only [newtonField, hpd]
  have hq (M : Atom n → ℝ) : motion U M = motion V M := by
    funext z
    unfold motion
    congr 1
    funext q
    simp only [Solves, hf]
  let d := Real.exp (-C / T)
  have hd : d ≠ 0 := (Real.exp_pos _).ne'
  have hb : boltzmann T U = fun x => d * boltzmann T V x := by
    funext x
    simp only [boltzmann, h, d, ← Real.exp_add]
    congr 1
    ring
  have hz : partition L T U = d * partition L T V := by
    rw [partition, hb, integral_const_mul]
    rfl
  have he (M : Atom n → ℝ) : initial L T U M = initial L T V M := by
    simp only [initial, positions, hb, hz, mul_div_mul_left _ _ hd]
  have hs (u : ℝ) : msd L T m u U = msd L T m u V := by
    funext t
    simp only [msd, displacementSample, he, hq]
  simp only [readings, scattering, scatterSample, hs, he, hq]

end Pairs

section Approximation

def mode (L : ℝ) (k : Wave) (x : Vec) := Real.cos (wavePhase L k x)

lemma phase_add (L : ℝ) (k l : Wave) (x : Vec) :
    wavePhase L (k+l) x = wavePhase L k x + wavePhase L l x := by
  simp [wavePhase, add_mul, Finset.sum_add_distrib, mul_add]

lemma phase_sub (L : ℝ) (k l : Wave) (x : Vec) :
    wavePhase L (k-l) x = wavePhase L k x - wavePhase L l x := by
  simp [wavePhase, sub_mul, Finset.sum_sub_distrib, mul_sub]

lemma mode_per {L : ℝ} (hL : 0 < L) (k : Wave) : BoxPeriodic L (mode L k) := by
  intro x z
  rw [mode, wave_add_period hL, Real.cos_add_int_mul_two_pi]
  rfl

lemma mode_fiber_aux {L : ℝ} (hL : 0 < L) {p : Vec → ℝ} (hp : BoxPeriodic L p)
    (x y : Vec) (h : ∀ k, mode L k x = mode L k y)
    (hs : ∀ k, Real.sin (wavePhase L k x) = Real.sin (wavePhase L k y)) : p x = p y := by
  have hw (a : Fin 3) : ∃ n : ℤ, x a = y a + (n:ℝ)*L := by
    let k : Wave := Pi.single a 1
    have hc : Real.cos (wavePhase L k x - wavePhase L k y) = 1 := by
      rw [Real.cos_sub, hs, show Real.cos (wavePhase L k x) = _ from h k]
      simpa [mode, sq, add_comm] using Real.sin_sq_add_cos_sq (wavePhase L k y)
    obtain ⟨m,hm⟩ := (Real.cos_eq_one_iff _).mp hc
    simp [wavePhase, k, Pi.single_apply] at hm
    refine ⟨m, ?_⟩
    have := Real.pi_pos
    field_simp at hm
    linarith
  choose z hz using hw
  exact (congrArg p (funext hz)).trans (hp y z)

/-- The cosine at k + l determines the product of the sines at k and l.
Consequently a single choice of sign works simultaneously for all frequencies. -/
lemma mode_fiber {L : ℝ} (hL : 0 < L) {p : Vec → ℝ} (hp : IsPair L p)
    (x y : Vec) (h : ∀ k, mode L k x = mode L k y) : p x = p y := by
  have he (k l : Wave) : Real.sin (wavePhase L k x) * Real.sin (wavePhase L l x) =
      Real.sin (wavePhase L k y) * Real.sin (wavePhase L l y) := by
    have hh := h (k+l)
    unfold mode at *
    rw [phase_add, phase_add, Real.cos_add, Real.cos_add, h k, h l] at hh
    linarith
  by_cases hs : ∀ k, Real.sin (wavePhase L k x) = Real.sin (wavePhase L k y)
  · exact mode_fiber_aux hL hp.2.1 x y h hs
  push Not at hs
  obtain ⟨k,hk⟩ := hs
  have hn : Real.sin (wavePhase L k x) = -Real.sin (wavePhase L k y) :=
    (eq_or_eq_neg_of_sq_eq_sq _ _ (by simpa [sq] using he k k)).resolve_left hk
  have hnz : Real.sin (wavePhase L k y) ≠ 0 := by intro e; rw [e,neg_zero] at hn; exact hk (hn.trans e.symm)
  have hy (l : Wave) : wavePhase L l (-y) = -wavePhase L l y := by simp [wavePhase, Finset.sum_neg_distrib]
  refine (mode_fiber_aux hL hp.2.1 x (-y) (fun l => ?_) (fun l => ?_)).trans (hp.2.2 y)
  · simp only [mode, hy, Real.cos_neg]; exact h l
  · rw [hy, Real.sin_neg]
    apply mul_left_cancel₀ hnz
    have hh := he k l
    rw [hn] at hh
    linarith

inductive Trig (L : ℝ) : (Vec → ℝ) → Prop where
  | atom (a : ℝ) (k : Wave) : Trig L (fun x => a * mode L k x)
  | add {f g} : Trig L f → Trig L g → Trig L (fun x => f x + g x)

variable {L : ℝ} {f g : Vec → ℝ}

lemma Trig.mul (hf : Trig L f) (hg : Trig L g) : Trig L (fun x => f x * g x) := by
  induction hf with
  | add _ _ ih jh => simp only [add_mul]; exact ih.add jh
  | atom a k =>
    induction hg with
    | add _ _ ih jh => simp only [mul_add]; exact ih.add jh
    | atom b l =>
      convert (Trig.atom (L := L) (a*b/2) (k+l)).add (.atom (a*b/2) (k-l)) using 1
      ext x
      simp only [mode, phase_add, phase_sub, Real.cos_add, Real.cos_sub]
      ring

lemma Trig.coeff (hf : Trig L f) : ∃ c : Coeff, ∀ x,
    combine c (fun k => mode L k x) = f x := by
  induction hf with
  | atom a k =>
    exact ⟨Finsupp.single k a, fun x => Finsupp.sum_single_index (by simp)⟩
  | add _ _ ih jh =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨d,hd⟩ := jh
    refine ⟨c+d,fun x => ?_⟩
    simp only [← hc, ← hd]
    exact Finsupp.sum_add_index' (by simp) (by intros; rw [add_mul])

lemma approx_single (hL : 0 < L) (hf : IsPair L f) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : Coeff, ∀ x, |combine c (fun k => mode L k x) - f x| < ε := by
  let K := Icc (0:Vec) (fun _ => L)
  have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  have : Nonempty K := ⟨⟨0,le_rfl,fun _ => hL.le⟩⟩
  let e : K → Wave → ℝ := fun x k => mode L k x
  have ce : Continuous e := by
    apply continuous_pi
    intro k
    have cm : ContDiff ℝ ∞ (mode L k) := by unfold mode wavePhase; fun_prop
    exact cm.continuous.comp continuous_subtype_val
  let Y := Set.range e
  have : CompactSpace Y := isCompact_iff_compactSpace.mp (isCompact_range ce)
  let E : K → Y := rangeFactorization e
  have hq : Topology.IsQuotientMap E :=
    ce.rangeFactorization.isClosedMap.isQuotientMap ce.rangeFactorization
      Set.rangeFactorization_surjective
  let F : Y → ℝ := fun y => f (invFun E y).val
  have hF (x : K) : F (E x) = f x := by
    exact mode_fiber hL hf _ _ (congrFun (congrArg Subtype.val
      (invFun_eq (hq.surjective (E x)))))
  have cF : Continuous F := hq.continuous_iff.mpr (by
    rw [show F ∘ E = fun x : K => f x from funext hF]
    exact hf.1.continuous.comp continuous_subtype_val)
  let P (k : Wave) : C(Y,ℝ) := ⟨fun y => y.val k, (continuous_apply k).comp continuous_subtype_val⟩
  let A := Algebra.adjoin ℝ (range P)
  have hs : A.SeparatesPoints := by
    intro x y hne
    obtain ⟨k,hk⟩ : ∃ k, x.val k ≠ y.val k := by
      by_contra! h
      exact hne (Subtype.ext (funext h))
    exact ⟨_, ⟨P k, Algebra.subset_adjoin (mem_range_self k), rfl⟩, hk⟩
  obtain ⟨g,hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    A hs F cF ε hε
  have ha (v : C(Y,ℝ)) (hv : v ∈ A) :
      ∃ w, Trig L w ∧ ∀ x : K, w x = v (E x) := by
    induction hv using Algebra.adjoin_induction with
    | mem v h =>
      obtain ⟨k,rfl⟩ := h
      exact ⟨_, .atom 1 k, fun x => one_mul _⟩
    | algebraMap r => exact ⟨_, .atom r 0, fun x => by simp [mode,wavePhase]⟩
    | add _ _ _ _ ih jh =>
      obtain ⟨_,ha,ea⟩ := ih
      obtain ⟨_,hb,eb⟩ := jh
      exact ⟨_,ha.add hb,fun x => congrArg₂ (·+·) (ea x) (eb x)⟩
    | mul _ _ _ _ ih jh =>
      obtain ⟨_,ha,ea⟩ := ih
      obtain ⟨_,hb,eb⟩ := jh
      exact ⟨_,ha.mul hb,fun x => congrArg₂ (·*·) (ea x) (eb x)⟩
  obtain ⟨w,hw,ew⟩ := ha _ g.property
  obtain ⟨c,hc⟩ := hw.coeff
  refine ⟨c,fun x => ?_⟩
  obtain ⟨z,hz⟩ := wrap hL x
  let y : K := ⟨_,hz⟩
  have ht := hg (E y)
  rw [hF, ← ew, ← hc, Real.norm_eq_abs] at ht
  simpa only [y, mode_per hL _ x z, hf.2.1 x z] using ht

lemma approx_exists (hL : 0 < L) (hf : IsPair L f) : ∃ c, Approximates L f c := by
  choose c hc using fun l : ℕ => approx_single hL hf (1/((l:ℝ)+1)) (by positivity)
  refine ⟨c,fun ε hε => ?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε))
  exact ⟨N,fun l hl x => (hc l x).trans (hN l hl)⟩
end Approximation

section IntegrationParts

/-- Split off coordinate c with a measure-preserving equivalence. Fubini supplies
integrability on almost every line for both the primitive and its derivative. -/
lemma slice_zero {ι : Type} [Fintype ι] [DecidableEq ι] (μ : ι → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] (c : ι) {f g : (ι → ℝ) → ℝ}
    (hf : Integrable f (Measure.pi μ)) (hg : Integrable g (Measure.pi μ))
    (hs : ∀ x : ι → ℝ, x c = 0 →
      Integrable (fun t : ℝ => f (x + t • Pi.single c 1)) (μ c) →
      Integrable (fun t : ℝ => g (x + t • Pi.single c 1)) (μ c) →
      (∫ t : ℝ, g (x + t • Pi.single c 1) ∂μ c) = 0) :
    ∫ x, g x ∂Measure.pi μ = 0 := by
  let p (i : ι) := i = c
  let : DecidablePred p := fun i => inferInstanceAs (Decidable (i = c))
  let : Unique (Subtype p) := ⟨⟨⟨c,rfl⟩⟩,fun i => Subtype.ext i.property⟩
  let : Fintype (Subtype p) := Subtype.fintype p
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p
  let ν := Measure.pi (fun i : {i // ¬p i} => μ i)
  let d := MeasurableEquiv.funUnique (Subtype p) ℝ
  have hm : MeasurePreserving e.symm ((Measure.pi fun i : Subtype p => μ i).prod ν)
      (Measure.pi μ) := (measurePreserving_piEquivPiSubtypeProd μ p).symm
  have hu : MeasurePreserving d.symm (μ c) (Measure.pi fun i : Subtype p => μ i) := by
    rw [show (fun i : Subtype p => μ i.val) = (fun _ => μ c) from
      funext fun i => congrArg μ i.property]
    convert (measurePreserving_funUnique (μ c) (Subtype p)).symm using 3
  have hi := (hm.integrable_comp hf.aestronglyMeasurable).mpr hf
  have hj := (hm.integrable_comp hg.aestronglyMeasurable).mpr hg
  rw [← hm.integral_comp' g, integral_prod_symm (fun z => g (e.symm z)) hj]
  apply integral_eq_zero_of_ae
  filter_upwards [hi.prod_left_ae,hj.prod_left_ae] with y hy hy'
  rw [← hu.integral_comp']
  let x := e.symm (d.symm 0,y)
  have hx : x c = 0 := congrFun (congrArg Prod.fst (e.apply_symm_apply (d.symm 0,y))) ⟨c,rfl⟩
  have he (t : ℝ) : e.symm (d.symm t,y) = x + t • Pi.single c 1 := by
    apply e.injective
    rw [e.apply_symm_apply]
    ext i
    · change t = x i + t * (Pi.single c 1 : ι → ℝ) i
      rw [show i.val = c from i.property, hx]
      simp
    · change y i = x i + t * (Pi.single c 1 : ι → ℝ) i
      have hne : i.val ≠ c := i.property
      rw [Pi.single_eq_of_ne hne, mul_zero, add_zero]
      exact (congrFun (congrArg Prod.snd (e.apply_symm_apply (d.symm 0,y))) i).symm
  have ia := (hu.integrable_comp hy.aestronglyMeasurable).mpr hy
  have ib := (hu.integrable_comp hy'.aestronglyMeasurable).mpr hy'
  simp only [Function.comp_def, he] at ia ib ⊢
  exact hs x hx ia ib

variable {L T : ℝ} {U : Config n → ℝ} {M : Atom n → ℝ}

lemma box_pd (hL : 0 < L) (hf : ContDiff ℝ ∞ U) (hp : BoxPeriodic L U) (c : Coord n) :
    ∫ x, pd c U x ∂box n L = 0 := by
  obtain ⟨_,_,hb⟩ := periodic_bound hL hf.continuous hp
  obtain ⟨_,_,hb'⟩ := periodic_bound hL (smooth_pd hf c).continuous (period_pd hp c)
  apply slice_zero _ c (boundedInt (ν := box n L) hf.continuous hb)
    (boundedInt (ν := box n L) (smooth_pd hf c).continuous hb')
  intro x _ _ _
  have he : U (x + L • Pi.single c 1) = U x := by
    convert hp x (Pi.single c 1) using 2
    ext j
    simp [Pi.single_apply]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun t => pd c U (x+t • Pi.single c 1)) (fun t _ => pd_line hf x (Pi.single c 1) t)
      (((smooth_pd hf c).continuous.comp (by fun_prop :
        Continuous fun t : ℝ => x + t • Pi.single c 1)).intervalIntegrable _ _)]
  simp [he]

lemma gauss_zero {v : ℝ≥0} (hv : v ≠ 0) {f g : ℝ → ℝ}
    (hf : Integrable f (gaussianReal 0 v)) (hg : Integrable g (gaussianReal 0 v))
    (hd : ∀ t, HasDerivAt f (g t + t / (v:ℝ) * f t) t) :
    ∫ t, g t ∂gaussianReal 0 v = 0 := by
  have hi (F : ℝ → ℝ) (h : Integrable F (gaussianReal 0 v)) :
      Integrable (fun t => gaussianPDFReal 0 v t * F t) := by
    rw [gaussianReal_of_var_ne_zero _ hv, gaussianPDF_def,
      integrable_withDensity_iff_integrable_smul₀'] at h
    · simpa [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)] using h
    · exact (measurable_gaussianPDF _ _).aemeasurable
    · exact ae_of_all _ fun _ => gaussianPDF_lt_top
  rw [integral_gaussianReal_eq_integral_smul hv]
  apply integral_eq_zero_of_hasDerivAt_of_integrable _ (hi g hg) (hi f hf)
  intro t
  have hD : HasDerivAt (gaussianPDFReal 0 v)
      (-(t / (v:ℝ)) * gaussianPDFReal 0 v t) t := by
    unfold gaussianPDFReal
    simp only [sub_zero]
    convert ((((hasDerivAt_id' t).pow 2).neg.div_const (2*(v:ℝ))).exp.const_mul _) using 1
    simp
    ring
  convert hD.mul (hd t) using 1
  ring

def rho (T : ℝ) (U : Config n → ℝ) (L : ℝ) (x : Config n) :=
  boltzmann T U x / partition L T U

lemma rho_cd (hU : IsEnergy L U) (T : ℝ) : ContDiff ℝ ∞ (rho T U L) :=
  ((hU.1.neg.div_const T).exp).div_const _

lemma rho_per (hU : IsEnergy L U) (T : ℝ) : BoxPeriodic L (rho T U L) := by
  intro x z
  simp only [rho, boltzmann, hU.2.1 x z]

lemma rho_pd (hU : IsEnergy L U) (T : ℝ) (c : Coord n) (x : Config n) :
    pd c (rho T U L) x = rho T U L x * (-pd c U x / T) := by
  have h := (((pd_at hU.1 x c).neg.div_const T).exp).div_const (partition L T U)
  rw [(pd_at (rho_cd hU T) x c).unique h]
  simp [rho,boltzmann]
  ring

lemma pos_eq (hL : 0 < L) (hU : IsEnergy L U) (T : ℝ) (f : Config n → ℝ) :
    ∫ x, f x ∂positions L T U = ∫ x, rho T U L x * f x ∂box n L := by
  change ∫ x, f x ∂(box n L).withDensity (fun x => ENNReal.ofReal (rho T U L x)) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (rho_cd hU T).continuous.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hn (x) : 0 ≤ rho T U L x := div_nonneg (Real.exp_pos _).le (laws hL T hU).2.1.le
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul]

lemma pd_product {ι : Type} [Fintype ι] [DecidableEq ι] {f g : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (c : ι) (x : ι → ℝ) :
    pd c (fun y => f y * g y) x = pd c f x * g x + f x * pd c g x :=
  (pd_at (hf.mul hg) x c).unique (by simpa using! (pd_at hf x c).mul (pd_at hg x c))

lemma pos_parts (hL : 0 < L) (hU : IsEnergy L U) (T : ℝ) (c : Coord n)
    {f : Config n → ℝ} (hf : ContDiff ℝ ∞ f) (hp : BoxPeriodic L f) :
    ∫ x, (pd c f x - pd c U x / T * f x) ∂positions L T U = 0 := by
  rw [pos_eq hL hU]
  have h := box_pd hL ((rho_cd hU T).mul hf)
    (fun x z => by simp only [rho_per hU T x z,hp x z]) c
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) h
  rw [pd_product (rho_cd hU T) hf, rho_pd hU]
  ring

lemma gauss_parts (hT : 0 < T) (hM : ∀ i, 0 < M i) (c : Coord n)
    {f : Config n → ℝ} (hf : ContDiff ℝ ∞ f) (hi : Integrable f (velocities T M))
    (hj : Integrable (fun x => pd c f x - x c / (T / M c.1) * f x) (velocities T M)) :
    ∫ x, (pd c f x - x c / (T / M c.1) * f x) ∂velocities T M = 0 := by
  apply slice_zero _ c hi hj
  intro x hx ia ib
  have hp := div_pos hT (hM c.1)
  apply gauss_zero (Real.toNNReal_pos.mpr hp).ne' ia ib
  intro t
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, hx, zero_add,
    mul_one, Real.coe_toNNReal _ hp.le, sub_add_cancel]
  exact pd_line hf x _ t

end IntegrationParts

section Generator

abbrev PF (n : ℕ) := Phase n → ℝ

def liftX (f : Config n → ℝ) : PF n := fun z => f z.1
def vel (c : Coord n) : PF n := fun z => z.2 c
def dx (c : Coord n) (f : PF n) : PF n := fun z => pd c (fun x => f (x,z.2)) z.1
def dv (c : Coord n) (f : PF n) : PF n := fun z => pd c (fun v => f (z.1,v)) z.2
/-- Derivative of a phase observable along the Newtonian vector field. -/
def gen (U : Config n → ℝ) (M : Atom n → ℝ) (f : PF n) : PF n :=
  fun z => fderiv ℝ f z (newtonField U M z)

/-- The algebra generated by periodic position tests and velocity coordinates. -/
inductive Test (L : ℝ) : PF n → Prop where
  | pos {f : Config n → ℝ} (hc : ContDiff ℝ ∞ f) (hp : BoxPeriodic L f) : Test L (liftX f)
  | speed (c : Coord n) : Test L (vel c)
  | add {f g} (hf : Test L f) (hg : Test L g) : Test L (fun z => f z + g z)
  | mul {f g} (hf : Test L f) (hg : Test L g) : Test L (fun z => f z * g z)

variable {L T : ℝ} {U : Config n → ℝ} {M : Atom n → ℝ} {f g : PF n}

lemma Test.const (a : ℝ) : Test (n := n) L (fun _ => a) :=
  Test.pos (f := fun _ => a) contDiff_const (fun _ _ => rfl)

lemma Test.sum {ι : Type} (s : Finset ι) (F : ι → PF n) (h : ∀ i ∈ s, Test L (F i)) :
    Test L (fun z => ∑ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma Test.cd (hf : Test L f) : ContDiff ℝ ∞ f := by
  induction hf with
  | pos hc _ => exact hc.comp contDiff_fst
  | speed c => unfold vel; fun_prop
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh

lemma Test.xcd (hf : Test L f) (v : Config n) : ContDiff ℝ ∞ (fun x => f (x,v)) :=
  hf.cd.comp (contDiff_id.prodMk contDiff_const)

lemma Test.vcd (hf : Test L f) (x : Config n) : ContDiff ℝ ∞ (fun v => f (x,v)) :=
  hf.cd.comp (contDiff_const.prodMk contDiff_id)

lemma Test.per (hf : Test L f) (v : Config n) : BoxPeriodic L (fun x => f (x,v)) := by
  induction hf with
  | pos _ hp => exact hp
  | speed c => exact fun _ _ => rfl
  | add _ _ ih jh => exact fun x z => congrArg₂ (·+·) (ih x z) (jh x z)
  | mul _ _ ih jh => exact fun x z => congrArg₂ (·*·) (ih x z) (jh x z)

lemma Test.obs (hf : Test L f) (U : Config n → ℝ) (M : Atom n → ℝ) :
    Obs L U M (fun t z => f (motion U M z t)) := by
  induction hf with
  | pos hc hp => exact .plain _ hc hp
  | speed c => exact .vel c
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh

lemma Test.int (hf : Test L f) (hL : 0 < L) (hU : IsEnergy L U) (T : ℝ) (M : Atom n → ℝ) :
    Integrable f (initial L T U M) := by
  simpa only [(sol hL hU M _).1] using (hf.obs U M).int hL hU T 0

lemma pd_plus {ι : Type} [Fintype ι] [DecidableEq ι] {a b : (ι → ℝ) → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (c : ι) (x : ι → ℝ) :
    pd c (fun y => a y + b y) x = pd c a x + pd c b x :=
  (pd_at (ha.add hb) x c).unique ((pd_at ha x c).add (pd_at hb x c))

lemma dx_mul (hf : Test L f) (hg : Test L g) (c : Coord n) :
    dx c (fun z => f z * g z) = fun z => dx c f z * g z + f z * dx c g z :=
  funext fun z => pd_product (hf.xcd z.2) (hg.xcd z.2) c z.1

lemma dv_mul (hf : Test L f) (hg : Test L g) (c : Coord n) :
    dv c (fun z => f z * g z) = fun z => dv c f z * g z + f z * dv c g z :=
  funext fun z => pd_product (hf.vcd z.1) (hg.vcd z.1) c z.2

lemma dv_pos (p : Config n → ℝ) (c : Coord n) : dv c (liftX p) = fun _ => 0 := by
  ext z
  simp [dv, liftX, pd]

lemma dv_speed (c d : Coord n) :
    dv c (vel d) = fun _ => if d = c then 1 else 0 := by
  funext z
  unfold dv vel pd
  rw [(hasFDerivAt_apply d z.2).fderiv]
  simp [Pi.single_apply]

lemma Test.part (hf : Test L f) (c : Coord n) : Test L (dx c f) ∧ Test L (dv c f) := by
  induction hf with
  | pos hc hp =>
    rw [dv_pos]
    exact ⟨.pos (smooth_pd hc c) (period_pd hp c), .const _⟩
  | speed d =>
    rw [dv_speed, show dx c (vel d) = fun _ => 0 by ext; simp [dx,vel,pd]]
    exact ⟨.const _,.const _⟩
  | @add f g hf hg ih jh =>
    rw [show dx c (fun z => f z + g z) = fun z => dx c f z + dx c g z from
      funext fun z => pd_plus (hf.xcd z.2) (hg.xcd z.2) c z.1,
      show dv c (fun z => f z + g z) = fun z => dv c f z + dv c g z from
      funext fun z => pd_plus (hf.vcd z.1) (hg.vcd z.1) c z.2]
    exact ⟨ih.1.add jh.1,ih.2.add jh.2⟩
  | mul hf hg ih jh =>
    rw [dx_mul hf hg, dv_mul hf hg]
    exact ⟨(ih.1.mul hg).add (hf.mul jh.1),(ih.2.mul hg).add (hf.mul jh.2)⟩

def force (U : Config n → ℝ) (M : Atom n → ℝ) (c : Coord n) : PF n :=
  liftX (fun x => acc U M x c)

lemma force_test (hU : IsEnergy L U) (M : Atom n → ℝ) (c : Coord n) : Test L (force U M c) :=
  .pos (contDiff_pi.mp (acc_reg hU M).1 c) (fun x z => congrFun ((acc_reg hU M).2 x z) c)

lemma gen_sum (hf : Test L f) (U : Config n → ℝ) (M : Atom n → ℝ) :
    gen U M f = fun z => ∑ c, (dx c f z * vel c z + dv c f z * force U M c z) := by
  funext z
  let D := fderiv ℝ f z
  have hx : fderiv ℝ (fun x => f (x,z.2)) z.1 = D.comp (ContinuousLinearMap.inl ℝ _ _) :=
    (((hf.cd.differentiable (by simp) z).hasFDerivAt).comp z.1
      ((hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1))).fderiv
  have hv : fderiv ℝ (fun v => f (z.1,v)) z.2 = D.comp (ContinuousLinearMap.inr ℝ _ _) :=
    (((hf.cd.differentiable (by simp) z).hasFDerivAt).comp z.2
      ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))).fderiv
  rw [Finset.sum_add_distrib]
  change D (newtonField U M z) = (∑ c, pd c (fun x => f (x,z.2)) z.1 * z.2 c) +
    ∑ c, pd c (fun v => f (z.1,v)) z.2 * acc U M z.1 c
  rw [← df_coords, ← df_coords, hx, hv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ← map_add]
  simp [newtonField]; rfl

lemma Test.evol (hf : Test L f) (hU : IsEnergy L U) (M : Atom n → ℝ) :
    Test L (gen U M f) := by
  rw [gen_sum hf]
  exact .sum _ _ fun c _ => ((hf.part c).1.mul (.speed c)).add
    ((hf.part c).2.mul (force_test hU M c))

lemma gen_mul (hf : Test L f) (hg : Test L g) (U : Config n → ℝ) (M : Atom n → ℝ) :
    gen U M (fun z => f z * g z) =
      fun z => gen U M f z * g z + f z * gen U M g z := by
  ext z
  unfold gen
  rw [fderiv_fun_mul (hf.cd.differentiable (by simp) z) (hg.cd.differentiable (by simp) z)]
  simp
  ring

lemma gen_vel (U : Config n → ℝ) (M : Atom n → ℝ) (c : Coord n) :
    gen U M (vel c) = force U M c := by
  rw [gen_sum (Test.speed (L := 1) c)]
  ext z
  simp [dv_speed, dx, vel, pd, ite_mul]

lemma gen_pos {p : Config n → ℝ} (hc : ContDiff ℝ ∞ p) (hp : BoxPeriodic L p)
    (U : Config n → ℝ) (M : Atom n → ℝ) :
    gen U M (liftX p) = fun z => ∑ c, pd c p z.1 * z.2 c := by
  rw [gen_sum (Test.pos hc hp)]
  simp only [dv_pos,zero_mul,add_zero]
  rfl

lemma Test.scale (hf : Test L f) (r : ℝ) : Test L (fun z => r * f z) :=
  (Test.const r).mul hf

lemma Test.sub (hf : Test L f) (hg : Test L g) : Test L (fun z => f z - g z) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.scale (-1))

lemma Test.vparts (hf : Test L f) (hL : 0 < L) (hU : IsEnergy L U) (hT : 0 < T)
    (hM : ∀ i, 0 < M i) (c : Coord n) :
    (∫ z, vel c z * f z ∂initial L T U M) =
      (T / M c.1) * ∫ z, dv c f z ∂initial L T U M := by
  let r := T / M c.1
  have hr : 0 < r := div_pos hT (hM _)
  have hi := hf.int hL hU T M
  have hj := (hf.part c).2.int hL hU T M
  have hk := ((Test.speed c).mul hf).int hL hU T M
  have he : (∫ z, (dv c f z - r⁻¹ * (vel c z * f z)) ∂initial L T U M) = 0 := by
    have hw := hj.sub (hk.const_mul r⁻¹)
    have := (laws hL T hU).2.2
    rw [initial, integral_prod (fun z => dv c f z - r⁻¹ * (vel c z * f z)) hw]
    apply integral_eq_zero_of_ae
    filter_upwards [hi.prod_right_ae,hw.prod_right_ae] with x hx hx'
    have eq (v : Config n) : dv c f (x,v) - r⁻¹ * (vel c (x,v) * f (x,v)) =
        pd c (fun u => f (x,u)) v - v c / (T/M c.1) * f (x,v) := by
      simp only [dv,vel,r]; ring
    simp only [eq,Pi.sub_apply] at hx' ⊢
    exact gauss_parts hT hM c (hf.vcd x) hx hx'
  rw [integral_sub hj (hk.const_mul _), integral_const_mul, sub_eq_zero] at he
  rw [he, ← mul_assoc, show T / M c.1 * r⁻¹ = 1 from mul_inv_cancel₀ hr.ne', one_mul]

lemma Test.xparts (hf : Test L f) (hL : 0 < L) (hU : IsEnergy L U) (T : ℝ)
    (M : Atom n → ℝ) (c : Coord n) :
    (∫ z, dx c f z ∂initial L T U M) =
      ∫ z, pd c U z.1 / T * f z ∂initial L T U M := by
  have := (laws hL T hU).2.2
  have hi := (hf.part c).1.int hL hU T M
  have hg : Test L (fun z : Phase n => pd c U z.1 / T) :=
    .pos (f := fun x => pd c U x / T) ((smooth_pd hU.1 c).div_const _)
      (fun x z => by simp only [period_pd hU.2.1 c x z])
  have hj := (hg.mul hf).int hL hU T M
  rw [← sub_eq_zero, ← integral_sub hi hj, initial, integral_prod_symm (fun z => dx c f z - pd c U z.1 / T * f z) (hi.sub hj)]
  exact integral_eq_zero_of_ae (ae_of_all _ fun v => pos_parts hL hU T c (hf.xcd v) (hf.per v))

lemma Test.gen_zero (hf : Test L f) (hL : 0 < L) (hU : IsEnergy L U) (hT : 0 < T)
    (hM : ∀ i, 0 < M i) : ∫ z, gen U M f z ∂initial L T U M = 0 := by
  rw [gen_sum hf, integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro c _
    have hv := Test.speed (L := L) c
    have hg : Test L (liftX (pd c U)) := .pos (smooth_pd hU.1 c) (period_pd hU.2.1 c)
    have hx := (hf.mul hv).xparts hL hU T M c
    have hy := (hg.mul hf).vparts hL hU hT hM c
    rw [dx_mul hf hv, show dx c (vel c) = fun _ => 0 by ext; simp [dx,vel,pd]] at hx
    rw [dv_mul hg hf, dv_pos] at hy
    simp only [mul_zero,add_zero,zero_mul,zero_add,liftX] at hx hy
    rw [integral_add (((hf.part c).1.mul hv).int hL hU T M)
      (((hf.part c).2.mul (force_test hU M c)).int hL hU T M), hx]
    have e1 (z : Phase n) : pd c U z.1 / T * (f z * vel c z) =
        T⁻¹ * (vel c z * (pd c U z.1 * f z)) := by ring
    have e2 (z : Phase n) : dv c f z * force U M c z =
        -(M c.1)⁻¹ * (pd c U z.1 * dv c f z) := by simp [force,liftX,acc]; ring
    simp only [e1,e2,integral_const_mul,hy]
    field_simp
    ring
  · intro c _
    exact (((hf.part c).1.mul (.speed c)).add
      ((hf.part c).2.mul (force_test hU M c))).int hL hU T M

/-- Integration by parts against the initial law, with no assumptions about the
distribution of the state at later times. -/
lemma skew (hf : Test L f) (hg : Test L g) (hL : 0 < L) (hU : IsEnergy L U) (hT : 0 < T)
    (hM : ∀ i, 0 < M i) :
    (∫ z, gen U M f z * g z ∂initial L T U M) =
      -(∫ z, f z * gen U M g z ∂initial L T U M) := by
  have h := (hf.mul hg).gen_zero hL hU hT hM
  rw [gen_mul hf hg, integral_add (((hf.evol hU M).mul hg).int hL hU T M)
    ((hf.mul (hg.evol hU M)).int hL hU T M)] at h
  exact eq_neg_of_add_eq_zero_left h

end Generator

section TimeMoments
variable {L T : ℝ} {U : Config n → ℝ} {M : Atom n → ℝ} {f g : PF n}

lemma Obs.iterInt {F : ℝ → Phase n → ℝ} (hF : Obs L U M F)
    (hL : 0 < L) (hU : IsEnergy L U) (T : ℝ) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s => ∫ z, F s z ∂initial L T U M) t =
      ∫ z, iteratedDeriv k (fun s => F s z) t ∂initial L T U M := by
  induction k generalizing F with
  | zero => simp
  | succ k ih =>
    obtain ⟨G,hG,d⟩ := hF.next hL hU
    have he (z) : deriv (fun s => F s z) = fun s => G s z := funext fun s => (d z s).deriv
    simp only [iteratedDeriv_succ', funext (fun s => (hF.diffInt hG d hL hU T s).deriv),
      he]
    exact ih hG

lemma Test.time (hf : Test L f) (hL : 0 < L) (hU : IsEnergy L U) (M : Atom n → ℝ)
    (z : Phase n) :
    deriv (fun t => f (motion U M z t)) = fun t => gen U M f (motion U M z t) :=
  funext fun t => (((hf.cd.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t
    ((sol hL hU M z).2 t)).deriv

lemma Test.iterTime (hf : Test L f) (hL : 0 < L) (hU : IsEnergy L U) (M : Atom n → ℝ)
    (z : Phase n) (k : ℕ) :
    iteratedDeriv k (fun t => f (motion U M z t)) 0 = (gen U M)^[k] f z := by
  induction k generalizing f with
  | zero => simp [(sol hL hU M z).1]
  | succ k ih =>
    rw [iteratedDeriv_succ',hf.time hL hU, iterate_succ_apply, ih (hf.evol hU M)]

def shiftC (U : Config n → ℝ) (M : Atom n → ℝ) (c : Coord n) (t : ℝ) (z : Phase n) :=
  (motion U M z t).1 c - z.1 c

/-- Leibniz expansion at time zero. Both endpoint terms vanish because the
initial displacement is zero. -/
lemma sixth_point (hL : 0 < L) (hU : IsEnergy L U) (M : Atom n → ℝ)
    (c : Coord n) (z : Phase n) :
    iteratedDeriv 6 (fun t => shiftC U M c t z * shiftC U M c t z) 0 =
      12 * (vel c z * (gen U M)^[4] (vel c) z) +
      30 * ((gen U M (vel c)) z * (gen U M)^[3] (vel c) z) +
      20 * ((gen U M)^[2] (vel c) z * (gen U M)^[2] (vel c) z) := by
  let F := fun t => shiftC U M c t z
  have hc : ContDiff ℝ ∞ (motion U M z) := smooth_flow (field_reg hL hU M).1 (sol hL hU M z).2
  have hs : ContDiff ℝ ∞ F := ((contDiff_pi.mp hc.fst c).sub contDiff_const)
  have hz : F 0 = 0 := by simp [F,shiftC,(sol hL hU M z).1]
  have hd : deriv F = fun t => vel c (motion U M z t) :=
    funext fun t => ((hasDerivAt_pi.mp (posD hL hU M z t) c).sub_const (z.1 c)).deriv
  have hi (k : ℕ) : iteratedDeriv (k+1) F 0 = (gen U M)^[k] (vel c) z := by
    rw [iteratedDeriv_succ', hd, (Test.speed c).iterTime hL hU]
  rw [iteratedDeriv_fun_mul (n := 6) ((contDiff_infty.mp hs 6).contDiffAt)
    ((contDiff_infty.mp hs 6).contDiffAt)]
  norm_num [Finset.sum_range_succ, Nat.choose, hi 0, hi 1, hi 2, hi 3, hi 4, hi 5, hz]
  ring

lemma sixth_one (hL : 0 < L) (hU : IsEnergy L U) (hT : 0 < T)
    (hM : ∀ i, 0 < M i) (c : Coord n) :
    iteratedDeriv 6 (fun t => ∫ z, shiftC U M c t z * shiftC U M c t z ∂initial L T U M) 0 =
      2 * ∫ z, (gen U M (force U M c) z)^2 ∂initial L T U M := by
  let a := vel c
  let b := gen U M a
  let d := gen U M b
  let e := gen U M d
  let k := gen U M e
  have ha : Test L a := .speed c
  have hb : Test L b := ha.evol hU M
  have hd : Test L d := hb.evol hU M
  have he : Test L e := hd.evol hU M
  have hk : Test L k := he.evol hU M
  have hx : Obs L U M (shiftC U M c) := .delta c
  rw [(hx.mul hx).iterInt hL hU]
  simp_rw [sixth_point hL hU]
  have i1 := ((ha.mul hk).scale 12).int hL hU T M
  have i2 := ((hb.mul he).scale 30).int hL hU T M
  have i3 := ((hd.mul hd).scale 20).int hL hU T M
  change (∫ z, 12 * (a z * k z) + 30 * (b z * e z) + 20 * (d z * d z)
    ∂initial L T U M) = _
  rw [integral_add _ i3, integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul]
  · have h1 : (∫ z, b z * e z ∂initial L T U M) = -(∫ z, a z * k z ∂initial L T U M) :=
      skew ha he hL hU hT hM
    have h2 : (∫ z, d z * d z ∂initial L T U M) = -(∫ z, b z * e z ∂initial L T U M) :=
      skew hb hd hL hU hT hM
    rw [← gen_vel, show (fun z => gen U M (gen U M (vel c)) z ^ 2) = (fun z => d z * d z)
      from funext fun z => sq _]
    linarith
  · exact i1.add i2

lemma sixth_sum (hL : 0 < L) (hU : IsEnergy L U) (hT : 0 < T) {m u : ℝ}
    (hM : ∀ i : Atom n, 0 < masses m u i) :
    iteratedDeriv 6 (msd L T m u U) 0 =
      ∑ a : Fin 3, 2 * ∫ z, (gen U (masses m u) (force U (masses m u) (0,a)) z)^2
        ∂initial L T U (masses m u) := by
  let M : Atom n → ℝ := masses m u
  let F (a : Fin 3) (t : ℝ) (z : Phase n) := shiftC U M (0,a) t z * shiftC U M (0,a) t z
  have ho (a) : Obs L U M (F a) := (Obs.delta (0,a)).mul (.delta (0,a))
  let G (a : Fin 3) (t : ℝ) := ∫ z, F a t z ∂initial L T U M
  have he : msd L T m u U = fun t => ∑ a, G a t := by
    funext t
    simp only [msd, displacementSample, sq]
    exact integral_finsetSum _ (fun a _ => (ho a).int hL hU T t)
  rw [he, iteratedDeriv_fun_sum (f := G) (fun i _ =>
    (contDiff_infty.mp ((ho i).smooth hL hU T) 6).contDiffAt)]
  exact Finset.sum_congr rfl fun a _ => sixth_one hL hU hT hM (0,a)

variable {p : Config n → ℝ}

lemma dv_linear (h : Config n → Coord n → ℝ) (c : Coord n) (z : Phase n) :
    dv c (fun y => ∑ d, h y.1 d * y.2 d) z = h z.1 c := by
  have hc (d : Coord n) : ContDiff ℝ ∞ (fun v : Config n => v d) := by fun_prop
  have hs (d : Coord n) (_ : d ∈ Finset.univ) :
      ContDiff ℝ ∞ (fun v : Config n => h z.1 d * v d) := contDiff_const.mul (hc d)
  unfold dv
  rw [pd_sum hs]
  have hd (d : Coord n) : pd c (fun v : Config n => h z.1 d * v d) z.2 =
      h z.1 d * (if d = c then 1 else 0) := by
    rw [pd_mul_const (hc d)]
    exact congrArg (h z.1 d * ·) (congrFun (dv_speed c d) z)
  simp [hd]

lemma pos_marg (hL : 0 < L) (hU : IsEnergy L U) (T : ℝ) (M : Atom n → ℝ)
    (F : Config n → ℝ) :
    ∫ z, F z.1 ∂initial L T U M = ∫ x, F x ∂positions L T U := by
  have := (laws hL T hU).2.2
  rw [initial, integral_fun_fst F]
  simp

lemma pos_gen_sq (hL : 0 < L) (hU : IsEnergy L U) (hT : 0 < T)
    (hM : ∀ i, 0 < M i) (hc : ContDiff ℝ ∞ p) (hp : BoxPeriodic L p) :
    (∫ z, (gen U M (liftX p) z)^2 ∂initial L T U M) =
      ∑ c, T / M c.1 * ∫ x, (pd c p x)^2 ∂positions L T U := by
  let A := gen U M (liftX p)
  have ha : Test L A := (Test.pos hc hp).evol hU M
  have hd (c : Coord n) : Test L (liftX (pd c p)) :=
    .pos (smooth_pd hc c) (period_pd hp c)
  have hv (c : Coord n) (z : Phase n) : dv c A z = pd c p z.1 := by
    unfold A
    rw [gen_pos hc hp]
    exact dv_linear (fun x d => pd d p x) c z
  have he (z : Phase n) : A z ^ 2 =
      ∑ c, vel c z * (liftX (pd c p) z * A z) := by
    rw [sq]
    conv => lhs; lhs; unfold A; rw [gen_pos hc hp]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    simp only [liftX,vel]
    ring
  simp_rw [show ∀ z, gen U M (liftX p) z ^ 2 = _ from he]
  rw [integral_finsetSum _ (fun c _ => ((Test.speed c).mul ((hd c).mul ha)).int hL hU T M)]
  apply Finset.sum_congr rfl
  intro c _
  rw [((hd c).mul ha).vparts hL hU hT hM, dv_mul (hd c) ha, dv_pos]
  simp only [hv, zero_mul, zero_add, liftX]
  rw [← pos_marg hL hU T M (fun x => pd c p x ^ 2)]
  simp only [sq]

def blockSize (L T : ℝ) (U : Config n → ℝ) (j : Atom n) :=
  ∑ a, ∑ b, ∫ x, hEntry U 0 j a b x ^ 2 ∂positions L T U

def offSize (L T : ℝ) (U : Config n → ℝ) :=
  ∑ j ∈ Finset.univ.erase (0 : Atom n), blockSize L T U j

lemma mass_pos {m u : ℝ} (hm : 0 < m) (hu : 0 < u) (i : Atom n) :
    0 < masses m u i := by unfold masses; split <;> assumption

lemma force_sq (hL : 0 < L) (hU : IsEnergy L U) (hT : 0 < T)
    (hM : ∀ i, 0 < M i) (a : Fin 3) :
    (∫ z, (gen U M (force U M (0,a)) z)^2 ∂initial L T U M) =
      ∑ j : Atom n, ∑ b : Fin 3, T / M j * ((-(M 0)⁻¹)^2 *
        ∫ x, hEntry U 0 j a b x ^ 2 ∂positions L T U) := by
  let r := -(M 0)⁻¹
  have he : force U M (0,a) = liftX (fun x => r * pd (0,a) U x) := by
    ext z
    simp only [force,liftX,acc,r]
    ring
  have hc : ContDiff ℝ ∞ (fun x => r * pd (0,a) U x) :=
    contDiff_const.mul (smooth_pd hU.1 _)
  have hp : BoxPeriodic L (fun x => r * pd (0,a) U x) :=
    fun x z => by simp only [period_pd hU.2.1 _ x z]
  rw [he,pos_gen_sq hL hU hT hM hc hp, Fintype.sum_prod_type]
  simp only [pd_mul_const (smooth_pd hU.1 _),mul_pow,integral_const_mul,hEntry,r]

lemma sixth_formula (hL : 0 < L) (hU : IsEnergy L U) (hT : 0 < T) {m u : ℝ}
    (hm : 0 < m) (hu : 0 < u) :
    iteratedDeriv 6 (msd L T m u U) 0 =
      2*T/u^2 * (blockSize L T U 0 / u + offSize L T U / m) := by
  rw [sixth_sum hL hU hT (mass_pos hm hu)]
  simp only [force_sq hL hU hT (mass_pos hm hu), Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Atom n))]
  unfold offSize blockSize
  simp only [mul_add, Finset.sum_div, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [masses,ite_true]
    ring
  · refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    simp [masses,(Finset.mem_erase.mp hj).1]
    ring

lemma off_formula (hL : 0 < L) (hU : IsEnergy L U) (hT : 0 < T) {m u : ℝ}
    (hm : 0 < m) (hu : 0 < u) (hne : u ≠ m) :
    let r := readings L T m u U
    m^3 * r.ordinarySixth / (2*T) -
      (m^2 * r.ordinarySixth - u^2 * r.taggedSixth) / (2*T*(1/m-1/u)) =
      offSize L T U := by
  simp only [readings,sixth_formula hL hU hT hm hu,sixth_formula hL hU hT hm hm]
  have hd : 1/m - 1/u ≠ 0 := sub_ne_zero.mpr (by simpa using hne.symm)
  field_simp
  ring
end TimeMoments

section Fourth
variable {L T m : ℝ} {U : Config n → ℝ} {M : Atom n → ℝ}
  {p q : Vec → ℝ} {i j : Atom n}

lemma gen_fin {ι : Type} [Fintype ι] (F : ι → PF n)
    (h : ∀ i, Test L (F i)) (U : Config n → ℝ) (M : Atom n → ℝ) :
    gen U M (fun z => ∑ i, F i z) = fun z => ∑ i, gen U M (F i) z := by
  ext z
  simp only [gen, fderiv_fun_sum (fun i _ => (h i).cd.differentiable (by simp) z), sum_apply]

lemma dv_fin {ι : Type} [Fintype ι] (F : ι → PF n)
    (h : ∀ i, Test L (F i)) (c : Coord n) :
    dv c (fun z => ∑ i, F i z) = fun z => ∑ i, dv c (F i) z := by
  ext z
  unfold dv
  rw [pd_sum (fun i _ => (h i).vcd z.1)]

lemma dv_add {f g : PF n} (hf : Test L f) (hg : Test L g) (c : Coord n) :
    dv c (fun z => f z + g z) = fun z => dv c f z + dv c g z :=
  funext fun z => pd_plus (hf.vcd z.1) (hg.vcd z.1) c z.2

lemma gen_add {f g : PF n} (hf : Test L f) (hg : Test L g)
    (U : Config n → ℝ) (M : Atom n → ℝ) :
    gen U M (fun z => f z + g z) = fun z => gen U M f z + gen U M g z := by
  funext z
  unfold gen
  rw [fderiv_fun_add (hf.cd.differentiable (by simp) z) (hg.cd.differentiable (by simp) z)]
  rfl

def loc (i : Atom n) (p : Vec → ℝ) : PF n := liftX (fun x => p (point x i))

lemma loc_test (hc : ContDiff ℝ ∞ p) (hp : BoxPeriodic L p) (i : Atom n) :
    Test L (loc i p) := by
  apply Test.pos
  · exact hc.comp (by unfold point; fun_prop : ContDiff ℝ ∞ (fun x => point x i))
  · exact fun x z => hp (point x i) (fun a => z (i,a))

lemma gen_loc (hc : ContDiff ℝ ∞ p) (hp : BoxPeriodic L p)
    (U : Config n → ℝ) (M : Atom n → ℝ) (i : Atom n) :
    gen U M (loc i p) = fun z => ∑ a, vel (i,a) z * loc i (pd a p) z := by
  have hd : ContDiff ℝ ∞ (fun x => p (point x i)) :=
    hc.comp (by unfold point; fun_prop : ContDiff ℝ ∞ (fun x => point x i))
  rw [loc,gen_pos hd (fun x z => hp (point x i) (fun a => z (i,a)))]
  funext z
  rw [← df_coords]
  have he : HasDerivAt (fun t : ℝ => p (point (z.1 + t • z.2) i))
      (fderiv ℝ p (point z.1 i) (point z.2 i)) 0 := by
    simpa using! pd_line hc (point z.1 i) (point z.2 i) 0
  have hh := pd_line hd z.1 z.2 0
  simp only [zero_smul,add_zero] at hh
  rw [hh.unique he,df_coords]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma dv_gen_loc (hc : ContDiff ℝ ∞ p) (hp : BoxPeriodic L p)
    (U : Config n → ℝ) (M : Atom n → ℝ) (hij : i ≠ j) (b : Fin 3) :
    dv (j,b) (gen U M (loc i p)) = fun _ => 0 := by
  have ht (a : Fin 3) := loc_test (smooth_pd hc a) (period_pd hp a) i
  rw [gen_loc hc hp, dv_fin _ (fun a => (Test.speed (i,a)).mul (ht a))]
  simp only [dv_mul (Test.speed _) (ht _), dv_speed]
  simp [hij,loc,dv_pos]

lemma gen_two (hc : ContDiff ℝ ∞ p) (hp : BoxPeriodic L p)
    (U : Config n → ℝ) (M : Atom n → ℝ) (i : Atom n) :
    gen U M (gen U M (loc i p)) = fun z => ∑ a,
      (force U M (i,a) z * loc i (pd a p) z +
        vel (i,a) z * gen U M (loc i (pd a p)) z) := by
  have ht (a : Fin 3) := loc_test (smooth_pd hc a) (period_pd hp a) i
  rw [gen_loc hc hp, gen_fin _ (fun a => (Test.speed (i,a)).mul (ht a))]
  simp only [gen_mul (Test.speed _) (ht _),gen_vel]

lemma dv_gen_two (hc : ContDiff ℝ ∞ p) (hp : BoxPeriodic L p)
    (hU : IsEnergy L U) (M : Atom n → ℝ) (hij : i ≠ j) (b : Fin 3) :
    dv (j,b) (gen U M (gen U M (loc i p))) = fun _ => 0 := by
  have ht (a : Fin 3) := loc_test (smooth_pd hc a) (period_pd hp a) i
  have hs (a : Fin 3) := Test.speed (L := L) (i,a)
  have ha (a : Fin 3) := force_test hU M (i,a)
  rw [gen_two hc hp, dv_fin _ (fun a =>
    ((ha a).mul (ht a)).add ((hs a).mul ((ht a).evol hU M)))]
  simp only [dv_add ((ha _).mul (ht _)) ((hs _).mul ((ht _).evol hU M)),
    dv_mul (ha _) (ht _), dv_mul (hs _) ((ht _).evol hU M), dv_speed,
    dv_gen_loc (smooth_pd hc _) (period_pd hp _) U M hij]
  simp [force, loc, dv_pos,hij]

lemma dv_gen_force (hU : IsEnergy L U) (M : Atom n → ℝ) (c d : Coord n) :
    dv d (gen U M (force U M c)) =
      fun z => -(M c.1)⁻¹ * pd d (pd c U) z.1 := by
  have he : force U M c = liftX (fun x => -(M c.1)⁻¹ * pd c U x) := by
    ext z
    simp [force,liftX,acc]
    ring
  have hc : ContDiff ℝ ∞ (fun x => -(M c.1)⁻¹ * pd c U x) :=
    contDiff_const.mul (smooth_pd hU.1 c)
  rw [he, gen_pos (L := L) hc (fun x z => by simp only [period_pd hU.2.1 c x z])]
  funext z
  rw [dv_linear (fun x a => pd a (fun y => -(M c.1)⁻¹ * pd c U y) x),
    pd_mul_const (smooth_pd hU.1 c)]

/-- For distinct atoms only the derivative of the acceleration contributes to the
dependence of the third time derivative on the other atom’s velocity. -/
lemma dv_gen_three (hc : ContDiff ℝ ∞ p) (hp : BoxPeriodic L p)
    (hU : IsEnergy L U) (M : Atom n → ℝ) (hij : i ≠ j) (b : Fin 3) :
    dv (j,b) (gen U M (gen U M (gen U M (loc i p)))) =
      fun z => ∑ a, (-(M i)⁻¹ * hEntry U i j a b z.1) * loc i (pd a p) z := by
  have ht (a : Fin 3) := loc_test (smooth_pd hc a) (period_pd hp a) i
  have hs (a : Fin 3) := Test.speed (L := L) (i,a)
  have ha (a : Fin 3) := force_test hU M (i,a)
  have hr (a : Fin 3) := (ha a).mul (ht a)
  have hk (a : Fin 3) := (hs a).mul ((ht a).evol hU M)
  rw [gen_two hc hp, gen_fin _ (fun a => (hr a).add (hk a)),
    dv_fin _ (fun a => ((hr a).add (hk a)).evol hU M)]
  ext z
  apply Finset.sum_congr rfl
  intro a _
  have h1 := (ht a).evol hU M
  have h2 := h1.evol hU M
  have h3 := (ha a).evol hU M
  rw [gen_add (hr a) (hk a), dv_add ((hr a).evol hU M) ((hk a).evol hU M),
    gen_mul (ha a) (ht a),gen_mul (hs a) h1, gen_vel,
    dv_add (h3.mul (ht a)) ((ha a).mul h1), dv_add ((ha a).mul h1) ((hs a).mul h2),
    dv_mul h3 (ht a),dv_mul (ha a) h1,dv_mul (hs a) h2,
    dv_gen_two (smooth_pd hc a) (period_pd hp a) hU M hij,
    dv_gen_loc (smooth_pd hc a) (period_pd hp a) U M hij,dv_gen_force hU]
  simp [dv_speed, hij, force, loc, dv_pos,hEntry]

def corr (L T m : ℝ) (U : Config n → ℝ) (i j : Atom n) (p : Vec → ℝ) (t : ℝ) :=
  ∫ z, loc i p (motion U (masses m m) z t) * loc j p z ∂initial L T U (masses m m)

lemma corr_obs (hL : 0 < L) (hc : ContDiff ℝ ∞ p) (hp : BoxPeriodic L p)
    (U : Config n → ℝ) (M : Atom n → ℝ) (i j : Atom n) :
    Obs L U M (fun t z => loc i p (motion U M z t) * loc j p z) := by
  obtain ⟨C,_,hb⟩ := periodic_bound hL hc.continuous hp
  exact ((loc_test hc hp i).obs U M).mul (.frozen _ (loc_test hc hp j).cd.continuous C
    (fun z => by simpa [loc,liftX] using hb (point z.1 j)))

lemma corr_four (hL : 0 < L) (hU : IsEnergy L U) (hT : 0 < T) (hm : 0 < m)
    (hc : ContDiff ℝ ∞ p) (hp : BoxPeriodic L p) (hij : i ≠ j) :
    iteratedDeriv 4 (corr L T m U i j p) 0 =
      (T/m^2) * ∑ b, ∫ x, (∑ a, hEntry U i j a b x * pd a p (point x i)) *
        pd b p (point x j) ∂positions L T U := by
  let M : Atom n → ℝ := masses m m
  have hm' (k : Atom n) : M k = m := by simp [M,masses]
  have hM : ∀ k, 0 < M k := mass_pos hm hm
  let F := loc i p
  let G := loc j p
  let A := gen U M (gen U M (gen U M F))
  have hf := loc_test hc hp i
  have ha : Test L A := ((hf.evol hU M).evol hU M).evol hU M
  have hh (b) := loc_test (smooth_pd hc b) (period_pd hp b) j
  have hd (b) : (∫ z, A z * (vel (j,b) z * loc j (pd b p) z) ∂initial L T U M) =
      -(T/m^2) * ∫ x, (∑ a, hEntry U i j a b x * pd a p (point x i)) *
        pd b p (point x j) ∂positions L T U := by
    have e (z : Phase n) : A z * (vel (j,b) z * loc j (pd b p) z) =
        vel (j,b) z * (A z * loc j (pd b p) z) := by ring
    simp_rw [e]
    rw [(ha.mul (hh b)).vparts hL hU hT hM, dv_mul ha (hh b),
      show dv (j,b) A = _ from dv_gen_three hc hp hU M hij b]
    simp only [loc,dv_pos,mul_zero,add_zero,liftX,hm']
    rw [← pos_marg hL hU T M (fun x => (∑ a, hEntry U i j a b x * pd a p (point x i)) *
        pd b p (point x j))]
    rw [← integral_const_mul, ← integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    simp only [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  unfold corr
  rw [(corr_obs hL hc hp U M i j).iterInt hL hU]
  simp only [iteratedDeriv_mul_const_field, hf.iterTime hL hU]
  change (∫ z, gen U M A z * loc j p z ∂initial L T U M) = _
  rw [skew ha (loc_test hc hp j) hL hU hT hM,gen_loc hc hp]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun b _ =>
    (ha.mul ((Test.speed (j,b)).mul (hh b))).int hL hU T M)]
  simp only [hd, neg_mul,Finset.sum_neg_distrib,neg_neg]
end Fourth

section Scattering
variable {L T m : ℝ} {U : Config n → ℝ} {p : Vec → ℝ} {i j : Atom n}

lemma box_all (L : ℝ) {f : Config n → ℝ} (hc : Continuous f) : Integrable f (box n L) := by
  rw [box, ← Measure.restrict_pi_pi, pi_univ_Icc (fun _ => 0) (fun _ => L)]
  exact hc.integrableOn_Icc

lemma pos_all (hL : 0 < L) (hU : IsEnergy L U) (T : ℝ)
    {f : Config n → ℝ} (hc : Continuous f) : Integrable f (positions L T U) := by
  change Integrable f ((box n L).withDensity (fun x => ENNReal.ofReal (rho T U L x)))
  rw [integrable_withDensity_iff_integrable_smul'
    (rho_cd hU T).continuous.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hn (x) : 0 ≤ rho T U L x := div_nonneg (Real.exp_pos _).le (laws hL T hU).2.1.le
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]
  exact box_all L ((rho_cd hU T).continuous.mul hc)

def sine (L : ℝ) (k : Wave) (x : Vec) := Real.sin (wavePhase L k x)

lemma phase_diff (L : ℝ) (k : Wave) (x y : Vec) :
    wavePhase L k (x-y) = wavePhase L k x - wavePhase L k y := by
  simp [wavePhase,mul_sub,Finset.sum_sub_distrib]

lemma mode_cd (L : ℝ) (k : Wave) : ContDiff ℝ ∞ (mode L k) := by
  unfold mode wavePhase
  fun_prop

lemma sine_cd (L : ℝ) (k : Wave) : ContDiff ℝ ∞ (sine L k) := by
  unfold sine wavePhase
  fun_prop

lemma sine_per (hL : 0 < L) (k : Wave) : BoxPeriodic L (sine L k) := by
  intro x z
  rw [sine,wave_add_period hL, Real.sin_add_int_mul_two_pi]
  rfl

def freq (L : ℝ) (k : Wave) (a : Fin 3) := 2 * Real.pi / L * (k a : ℝ)

lemma phase_pd (L : ℝ) (k : Wave) (a : Fin 3) (x : Vec) :
    HasDerivAt (fun t : ℝ => wavePhase L k (x + t • Pi.single a 1)) (freq L k a) 0 := by
  have he (t : ℝ) : wavePhase L k (x + t • Pi.single a 1) =
      wavePhase L k x + t * freq L k a := by
    simp [wavePhase, Pi.single_apply, freq, mul_add, Finset.sum_add_distrib]
    ring
  simp_rw [he]
  simpa using! ((hasDerivAt_id' (0:ℝ)).mul_const (freq L k a)).const_add (wavePhase L k x)

lemma mode_pd (L : ℝ) (k : Wave) (a : Fin 3) :
    pd a (mode L k) = fun x => -freq L k a * sine L k x := by
  funext x
  apply (pd_at (mode_cd L k) x a).unique
  simpa [mode,sine,mul_comm] using (phase_pd L k a x).cos

lemma sine_pd (L : ℝ) (k : Wave) (a : Fin 3) :
    pd a (sine L k) = fun x => freq L k a * mode L k x := by
  funext x
  apply (pd_at (sine_cd L k) x a).unique
  simpa [mode,sine,mul_comm] using (phase_pd L k a x).sin

lemma trig_hess (L : ℝ) (k : Wave) (a b : Fin 3) (x y : Vec) :
    pd a (mode L k) x * pd b (mode L k) y +
      pd a (sine L k) x * pd b (sine L k) y = -pEntry (mode L k) a b (x-y) := by
  simp only [pEntry,mode_pd,pd_mul_const (sine_cd L k),sine_pd]
  simp only [mode,sine,phase_diff, Real.cos_sub]
  ring

def cross (L T : ℝ) (U : Config n → ℝ) (p : Vec → ℝ) (i j : Atom n) :=
  ∑ b, ∑ a, ∫ x, hEntry U i j a b x * pEntry p a b (sep i j x) ∂positions L T U

def radial (L T : ℝ) (U : Config n → ℝ) (p : Vec → ℝ) (i j : Atom n) :=
  ∫ x, p (sep i j x) ∂positions L T U

def signal (L T m : ℝ) (U : Config n → ℝ) (k : Wave) (i j : Atom n) (t : ℝ) :=
  corr L T m U i j (mode L k) t + corr L T m U i j (sine L k) t

lemma corr_smooth (hL : 0 < L) (hU : IsEnergy L U) (T m : ℝ)
    (hc : ContDiff ℝ ∞ p) (hp : BoxPeriodic L p) (i j : Atom n) :
    ContDiff ℝ ∞ (corr L T m U i j p) :=
  (corr_obs hL hc hp U (masses m m) i j).smooth hL hU T

lemma signal_smooth (hL : 0 < L) (hU : IsEnergy L U) (T m : ℝ) (k : Wave) (i j : Atom n) :
    ContDiff ℝ ∞ (signal L T m U k i j) :=
  (corr_smooth hL hU T m (mode_cd L k) (mode_per hL k) i j).add
    (corr_smooth hL hU T m (sine_cd L k) (sine_per hL k) i j)

lemma trig_int (hL : 0 < L) (hU : IsEnergy L U) (T : ℝ)
    (hc : ContDiff ℝ ∞ p) (i j : Atom n) (a b : Fin 3) :
    Integrable (fun x => hEntry U i j a b x * pd a p (point x i) * pd b p (point x j))
      (positions L T U) := by
  apply pos_all hL hU
  exact ((hcd hU.1 i j a b).continuous.mul
    ((smooth_pd hc a).continuous.comp (by unfold point; fun_prop : Continuous (fun x => point x i)))).mul
    ((smooth_pd hc b).continuous.comp (by unfold point; fun_prop : Continuous (fun x => point x j)))

lemma corr_expanded (hL : 0 < L) (hU : IsEnergy L U) (hT : 0 < T) (hm : 0 < m)
    (hc : ContDiff ℝ ∞ p) (hp : BoxPeriodic L p) (hij : i ≠ j) :
    iteratedDeriv 4 (corr L T m U i j p) 0 =
      (T/m^2) * ∑ b, ∑ a, ∫ x, hEntry U i j a b x * pd a p (point x i) *
        pd b p (point x j) ∂positions L T U := by
  rw [corr_four hL hU hT hm hc hp hij]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Finset.sum_mul]
  exact integral_finsetSum _ (fun a _ => trig_int hL hU T hc i j a b)

lemma signal_four (hL : 0 < L) (hU : IsEnergy L U) (hT : 0 < T) (hm : 0 < m)
    (k : Wave) (hij : i ≠ j) :
    iteratedDeriv 4 (signal L T m U k i j) 0 = -(T/m^2) * cross L T U (mode L k) i j := by
  have hc := mode_cd L k
  have hs := sine_cd L k
  unfold signal
  rw [iteratedDeriv_fun_add
    (contDiff_infty.mp (corr_smooth hL hU T m hc (mode_per hL k) i j) 4).contDiffAt
    (contDiff_infty.mp (corr_smooth hL hU T m hs (sine_per hL k) i j) 4).contDiffAt,
    corr_expanded hL hU hT hm hc (mode_per hL k) hij,
    corr_expanded hL hU hT hm hs (sine_per hL k) hij, ← mul_add, neg_mul, ← mul_neg]
  congr 1
  unfold cross
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← integral_add (trig_int hL hU T hc i j a b) (trig_int hL hU T hs i j a b), ← integral_neg]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  dsimp only
  rw [mul_assoc,mul_assoc,← mul_add,trig_hess, mul_neg]
  rfl

def atomAvg (F : Atom n → Atom n → ℝ) :=
  (∑ i, ∑ j ∈ Finset.univ.erase i, F i j) / ((n+2:ℕ) : ℝ)

lemma signal_eq (hL : 0 < L) (hU : IsEnergy L U) (T m : ℝ)
    (k : Wave) (i j : Atom n) (t : ℝ) :
    signal L T m U k i j t =
      ∫ z, mode L k (point (motion U (masses m m) z t).1 i - point z.1 j)
        ∂initial L T U (masses m m) := by
  unfold signal corr
  rw [← integral_add
    ((corr_obs hL (mode_cd L k) (mode_per hL k) U (masses m m) i j).int hL hU T t)
    ((corr_obs hL (sine_cd L k) (sine_per hL k) U (masses m m) i j).int hL hU T t)]
  simp only [loc,liftX,mode,sine,phase_diff,Real.cos_sub]

lemma distinct_eq (hL : 0 < L) (hU : IsEnergy L U) (T m : ℝ) (k : Wave) (t : ℝ) :
    scattering L T m U false k t - scattering L T m U true k t =
      atomAvg (fun i j => signal L T m U k i j t) := by
  let M : Atom n → ℝ := masses m m
  let F (i j : Atom n) (z : Phase n) :=
    mode L k (point (motion U M z t).1 i - point z.1 j)
  have hi (i j) : Integrable (F i j) (initial L T U M) := (waveObs hL k i j).int hL hU T t
  have he (z : Phase n) :
      scatterSample L m U false k t z - scatterSample L m U true k t z =
      (∑ i, ∑ j ∈ Finset.univ.erase i, F i j z) / ((n+2:ℕ):ℝ) := by
    unfold scatterSample
    rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    simp [F,M,mode,ite_not]
  unfold scattering
  rw [← integral_sub ((scatterObs hL m false k).int hL hU T t)
    ((scatterObs hL m true k).int hL hU T t)]
  simp only [he,integral_div,atomAvg,signal_eq hL hU]
  congr 1
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hi i j

lemma static_eq (hL : 0 < L) (hU : IsEnergy L U) (T m u : ℝ) (k : Wave) :
    (readings L T m u U).statics k - 1 = atomAvg (radial L T U (mode L k)) := by
  let M : Atom n → ℝ := masses m m
  have := initProb hL T hU M
  have hs : scattering L T m U true k 0 = 1 := by
    have he (z : Phase n) : scatterSample L m U true k 0 z = 1 := by
      have hn : ((n+2:ℕ):ℝ) ≠ 0 := by positivity
      simp [scatterSample,(sol hL hU _ z).1,ite_not, wavePhase]
      simpa using hn
    unfold scattering
    simp only [he]
    change (∫ _ : Phase n, (1:ℝ) ∂initial L T U M) = _
    simp
  change scattering L T m U false k 0 - 1 = _
  rw [← hs, distinct_eq hL hU]
  congr 1
  funext i j
  rw [signal_eq hL hU]
  simp only [(sol hL hU _ _).1]
  exact pos_marg hL hU T M (fun x => mode L k (sep i j x))

lemma distinct_four (hL : 0 < L) (hU : IsEnergy L U) (hT : 0 < T) (hm : 0 < m)
    (u : ℝ) (k : Wave) :
    (readings L T m u U).distinctFourth k = -(T/m^2) * atomAvg (cross L T U (mode L k)) := by
  simp only [readings,distinct_eq hL hU,atomAvg]
  let G (i : Atom n) (t : ℝ) := ∑ j ∈ Finset.univ.erase i, signal L T m U k i j t
  have hs (i : Atom n) : ContDiff ℝ ∞ (G i) :=
    ContDiff.sum fun j _ => signal_smooth hL hU T m k i j
  rw [iteratedDeriv_div_const, iteratedDeriv_fun_sum (f := G)
    (fun i _ => (contDiff_infty.mp (hs i) 4).contDiffAt), ← mul_div_assoc,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold G
  rw [iteratedDeriv_fun_sum (f := signal L T m U k i)
    (fun j _ => (contDiff_infty.mp (signal_smooth hL hU T m k i j) 4).contDiffAt),Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj => signal_four hL hU hT hm k (Finset.mem_erase.mp hj).1.symm
end Scattering

section PairAverages
variable {L T : ℝ} {U : Config n → ℝ} {p : Vec → ℝ} {i j : Atom n}

lemma pos_relabel (hL : 0 < L) (hU : IsEnergy L U) (T : ℝ)
    (σ : Equiv.Perm (Atom n)) (f : Config n → ℝ) :
    (∫ x, f (relabel σ x) ∂positions L T U) = ∫ x, f x ∂positions L T U := by
  let e : Equiv.Perm (Coord n) := Equiv.prodCongr σ (Equiv.refl _)
  let A := MeasurableEquiv.piCongrLeft (fun _ : Coord n => ℝ) e
  have hp : MeasurePreserving A.symm (box n L) (box n L) :=
    (measurePreserving_piCongrLeft (fun _ : Coord n => (volume : Measure ℝ).restrict (Icc 0 L)) e).symm
  have he (x : Config n) : A.symm x = relabel σ x := by
    ext c
    rfl
  rw [pos_eq hL hU, pos_eq hL hU, ← hp.integral_comp' (fun x => rho T U L x * f x)]
  have hr (x : Config n) : rho T U L (relabel σ x) = rho T U L x := by
    unfold rho boltzmann
    rw [show U (relabel σ x) = U x from hU.2.2.1 σ x]
  simp only [he,hr]

lemma avg_row (F : Atom n → Atom n → ℝ)
    (h : ∀ (σ : Equiv.Perm (Atom n)) i j, F (σ i) (σ j) = F i j) :
    atomAvg F = ∑ j ∈ Finset.univ.erase (0:Atom n), F 0 j := by
  have he (i : Atom n) : ∑ j ∈ Finset.univ.erase i, F i j =
      ∑ j ∈ Finset.univ.erase (0:Atom n), F 0 j := by
    let σ := Equiv.swap i 0
    have hi : σ i = 0 := Equiv.swap_apply_left _ _
    apply Finset.sum_equiv σ
    · intro j
      rw [← hi]
      simp
    · intro j _
      simpa only [hi] using (h σ i j).symm
  unfold atomAvg
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma cross_row (hL : 0 < L) (hU : IsEnergy L U) (T : ℝ) (p : Vec → ℝ) :
    atomAvg (cross L T U p) = ∑ j ∈ Finset.univ.erase (0:Atom n), cross L T U p 0 j := by
  apply avg_row
  intro σ i j
  unfold cross
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [← pos_relabel hL hU T σ (fun x => hEntry U i j a b x * pEntry p a b (sep i j x))]
  simp only [h_perm hU]
  rfl

lemma radial_row (hL : 0 < L) (hU : IsEnergy L U) (T : ℝ) (p : Vec → ℝ) :
    atomAvg (radial L T U p) = ∑ j ∈ Finset.univ.erase (0:Atom n), radial L T U p 0 j := by
  apply avg_row
  intro σ i j
  exact pos_relabel hL hU T σ (fun x => p (sep i j x))

lemma pcd (hp : ContDiff ℝ ∞ p) (a b : Fin 3) :
    ContDiff ℝ ∞ (pEntry p a b) := smooth_pd (smooth_pd hp a) b

lemma expand_one (hL : 0 < L) (hU : IsEnergy L U) (hp : IsPair L p) (T : ℝ)
    (j : Atom n) :
    (∫ x, ∑ a, ∑ b,
      (hEntry U 0 j a b x + pEntry p a b (sep 0 j x)) ^ 2 ∂positions L T U) =
      blockSize L T U j + 2 * cross L T U p 0 j + radial L T U (curvatureSq p) 0 j := by
  let H (a b : Fin 3) := hEntry U 0 j a b
  let Q (a b : Fin 3) (x : Config n) := pEntry p a b (sep 0 j x)
  have ch (a b) : Continuous (H a b) := (hcd hU.1 _ _ _ _).continuous
  have cq (a b) : Continuous (Q a b) := (pcd hp.1 a b).continuous.comp (sep_cd _ _).continuous
  have hi (a b) : Integrable (fun x => (hEntry U 0 j a b x + pEntry p a b (sep 0 j x))^2) (positions L T U) := pos_all hL hU T (((ch a b).add (cq a b)).pow 2)
  have hj (a b) : Integrable (fun x => pEntry p a b (sep 0 j x)^2) (positions L T U) := pos_all hL hU T ((cq a b).pow 2)
  unfold blockSize cross radial curvatureSq
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => hi a b),
    integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => hj a b)]
  rw [Finset.sum_comm (f := fun b a =>
    ∫ x, hEntry U 0 j a b x * pEntry p a b (sep 0 j x) ∂positions L T U)]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum _ (fun b _ => hi a b), integral_finsetSum _ (fun b _ => hj a b),
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  have i1 : Integrable (fun x => hEntry U 0 j a b x ^ 2) (positions L T U) := pos_all hL hU T ((ch a b).pow 2)
  have i2 : Integrable (fun x => 2 * (hEntry U 0 j a b x * pEntry p a b (sep 0 j x))) (positions L T U) := (pos_all hL hU T ((ch a b).mul (cq a b))).const_mul 2
  rw [← integral_const_mul, ← integral_add i1 i2, ← integral_add _ (hj a b)]
  swap; · exact i1.add i2
  apply integral_congr_ae
  exact ae_of_all _ fun x => by dsimp only; ring

lemma square_identity (hL : 0 < L) (hU : IsEnergy L U) (hp : IsPair L p) (T : ℝ) :
    meanError L T U p = offSize L T U + 2 * atomAvg (cross L T U p) +
      atomAvg (radial L T U (curvatureSq p)) := by
  rw [cross_row hL hU,radial_row hL hU]
  unfold meanError errorSq offSize
  rw [integral_finsetSum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  · exact Finset.sum_congr rfl fun j _ => expand_one hL hU hp T j
  · intro j _
    apply pos_all hL hU
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      ((hcd hU.1 0 j a b).continuous.add
        ((pcd hp.1 a b).continuous.comp (sep_cd 0 j).continuous)).pow _

end PairAverages

section Limits
variable {L T : ℝ} {U : Config n → ℝ} {p : Vec → ℝ} {i j : Atom n}

lemma box_move (hL : 0 < L) {f g : Config n → ℝ}
    (hf : ContDiff ℝ ∞ f) (pf : BoxPeriodic L f) (hg : ContDiff ℝ ∞ g)
    (pg : BoxPeriodic L g) (c : Coord n) :
    (∫ x, f x * pd c g x ∂box n L) = -(∫ x, pd c f x * g x ∂box n L) := by
  have h := box_pd hL (hf.mul hg) (fun x z => congrArg₂ (·*·) (pf x z) (pg x z)) c
  simp only [pd_product hf hg] at h
  rw [integral_add] at h
  · linarith
  · exact box_all _ ((smooth_pd hf c).continuous.mul hg.continuous)
  · exact box_all _ (hf.continuous.mul (smooth_pd hg c).continuous)

lemma box_move_twice (hL : 0 < L) {f g : Config n → ℝ}
    (hf : ContDiff ℝ ∞ f) (pf : BoxPeriodic L f) (hg : ContDiff ℝ ∞ g)
    (pg : BoxPeriodic L g) (a b : Coord n) :
    (∫ x, f x * pd b (pd a g) x ∂box n L) =
      ∫ x, pd a (pd b f) x * g x ∂box n L := by
  rw [box_move hL hf pf (smooth_pd hg a) (period_pd pg a),
    box_move hL (smooth_pd hf b) (period_pd pf b) hg pg, neg_neg]

def kernelX (L T : ℝ) (U : Config n → ℝ) (i j : Atom n) (a b : Fin 3) :=
  pd (i,a) (pd (i,b) (fun x => rho T U L x * hEntry U i j a b x))

lemma kernel_cd (hU : IsEnergy L U) (T : ℝ) (i j : Atom n) (a b : Fin 3) :
    ContDiff ℝ ∞ (kernelX L T U i j a b) :=
  smooth_pd (smooth_pd ((rho_cd hU T).mul (hcd hU.1 i j a b)) _) _

/-- Transfer both separation derivatives to the density times the Hessian.
The resulting integral depends continuously on the trial potential in uniform norm. -/
lemma cross_move (hL : 0 < L) (hU : IsEnergy L U) (T : ℝ) (hij : i ≠ j)
    (hc : ContDiff ℝ ∞ p) (hp : BoxPeriodic L p) (a b : Fin 3) :
    (∫ x, hEntry U i j a b x * pEntry p a b (sep i j x) ∂positions L T U) =
      ∫ x, kernelX L T U i j a b x * p (sep i j x) ∂box n L := by
  let G := fun x => rho T U L x * hEntry U i j a b x
  have he : pd (i,b) (pd (i,a) (fun x => p (sep i j x))) =
      fun x => pEntry p a b (sep i j x) := by
    simp only [pd_sep hc, hij.symm,ite_true,ite_false, sub_zero,one_mul,
      pd_sep (smooth_pd hc a),pEntry]
  rw [pos_eq hL hU T]
  have hg : ContDiff ℝ ∞ G := (rho_cd hU T).mul (hcd hU.1 i j a b)
  have pg : BoxPeriodic L G := fun x z => congrArg₂ (·*·) (rho_per hU T x z) (hper hU.2.1 i j a b x z)
  have hs : ContDiff ℝ ∞ (fun x => p (sep i j x)) := hc.comp (sep_cd i j)
  have h := box_move_twice hL hg pg hs (sep_per hp i j) (i,a) (i,b)
  rw [he] at h
  simpa only [G,mul_assoc,kernelX] using h

/-- The finite combinations of a record converge to the given scalar. -/
def Recovers (c : ℕ → Coeff) (f : Wave → ℝ) (x : ℝ) :=
  Tendsto (fun l => combine (c l) f) atTop (𝓝 x)

variable {c : ℕ → Coeff}

lemma rec_sum {ι : Type} (s : Finset ι) (F : ι → Wave → ℝ) (x : ι → ℝ)
    (h : ∀ i ∈ s, Recovers c (F i) (x i)) :
    Recovers c (fun k => ∑ i ∈ s, F i k) (∑ i ∈ s, x i) := by
  unfold Recovers
  have he (l : ℕ) : combine (c l) (fun k => ∑ i ∈ s, F i k) =
      ∑ i ∈ s, combine (c l) (F i) := by
    simp only [combine,Finsupp.sum,Finset.mul_sum]
    rw [Finset.sum_comm]
  simp_rw [he]
  exact tendsto_finsetSum s h

lemma rec_scale {F : Wave → ℝ} {x : ℝ} (h : Recovers c F x) (r : ℝ) :
    Recovers c (fun k => r * F k) (r*x) := by
  unfold Recovers
  have he (l : ℕ) : combine (c l) (fun k => r * F k) = r * combine (c l) F := by
    simp only [combine,Finsupp.sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp_rw [he]
  exact Tendsto.const_mul r h

lemma rec_avg (F : Atom n → Atom n → Wave → ℝ) (x : Atom n → Atom n → ℝ)
    (h : ∀ i j, i ≠ j → Recovers c (F i j) (x i j)) :
    Recovers c (fun k => atomAvg (fun i j => F i j k)) (atomAvg x) := by
  simp only [atomAvg,div_eq_inv_mul]
  apply rec_scale
  apply rec_sum
  intro i _
  apply rec_sum
  exact fun j hj => h i j (Finset.mem_erase.mp hj).1.symm

lemma rec_integral (hL : 0 < L) (hp : IsPair L p) (hc : Approximates L p c)
    (ν : Measure (Config n)) {w : Config n → ℝ} (hw : Integrable w ν) (i j : Atom n) :
    Recovers c (fun k => ∫ x, w x * mode L k (sep i j x) ∂ν)
      (∫ x, w x * p (sep i j x) ∂ν) := by
  let F (l : ℕ) (x : Config n) := combine (c l) (fun k => mode L k (sep i j x))
  have hi (k : Wave) : Integrable (fun x => w x * mode L k (sep i j x)) ν := by
    apply hw.norm.mono' (hw.aestronglyMeasurable.mul
      ((mode_cd L k).continuous.comp (sep_cd i j).continuous).aestronglyMeasurable)
    apply ae_of_all
    intro x
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (by simpa [mode] using Real.abs_cos_le_one (wavePhase L k (sep i j x)))
  have he (l : ℕ) : combine (c l) (fun k => ∫ x, w x * mode L k (sep i j x) ∂ν) =
      ∫ x, w x * F l x ∂ν := by
    simp only [combine,Finsupp.sum,F,Finset.mul_sum,← integral_const_mul]
    rw [← integral_finsetSum _ (fun k _ => (hi k).const_mul ((c l) k))]
    exact integral_congr_ae (ae_of_all _ fun x => Finset.sum_congr rfl fun k _ =>
      mul_left_comm _ _ _)
  unfold Recovers
  simp_rw [he]
  obtain ⟨C,hC,hb⟩ := periodic_bound hL hp.1.continuous hp.2.1
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖w x‖ * (C+1))
  · apply Eventually.of_forall
    intro l
    apply hw.aestronglyMeasurable.mul
    have hfc : Continuous (F l) := continuous_finsetSum _ fun k _ =>
      continuous_const.mul ((mode_cd L k).continuous.comp (sep_cd i j).continuous)
    exact hfc.aestronglyMeasurable
  · obtain ⟨N,hN⟩ := hc 1 zero_lt_one
    filter_upwards [eventually_ge_atTop N] with l hl
    apply ae_of_all
    intro x
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have h1 : |F l x - p (sep i j x)| < 1 := hN l hl _
    have h2 := hb (sep i j x)
    rw [Real.norm_eq_abs] at h2 ⊢
    simpa [add_comm] using (abs_add_le (F l x - p (sep i j x)) (p (sep i j x))).trans
      (add_le_add h1.le h2)
  · exact hw.norm.mul_const _
  · apply ae_of_all
    intro x
    apply tendsto_const_nhds.mul
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hc ε hε
    exact eventually_atTop.2 ⟨N,fun l hl => by rw [Real.dist_eq]; exact hN l hl _⟩

lemma rec_radial (hL : 0 < L) (hU : IsEnergy L U) (T : ℝ)
    (hp : IsPair L p) (hc : Approximates L p c) :
    Recovers c (fun k => atomAvg (radial L T U (mode L k)))
      (atomAvg (radial L T U p)) := by
  have := (laws hL T hU).2.2
  apply rec_avg (fun i j k => radial L T U (mode L k) i j)
  intro i j _
  simpa only [one_mul,radial] using rec_integral hL hp hc (positions L T U) (integrable_const 1) i j

lemma rec_cross (hL : 0 < L) (hU : IsEnergy L U) (T : ℝ)
    (hp : IsPair L p) (hc : Approximates L p c) :
    Recovers c (fun k => atomAvg (cross L T U (mode L k)))
      (atomAvg (cross L T U p)) := by
  apply rec_avg (fun i j k => cross L T U (mode L k) i j)
  intro i j hij
  unfold cross
  apply rec_sum
  intro b _
  apply rec_sum
  intro a _
  simp only [cross_move hL hU T hij hp.1 hp.2.1,
    cross_move hL hU T hij (mode_cd L _) (mode_per hL _)]
  exact rec_integral hL hp hc (box n L) (box_all L (kernel_cd hU T i j a b).continuous) i j

lemma estimate_limit {m μ : ℝ} (hL : 0 < L) (hT : 0 < T)
    (hm : 0 < m) (hμ : 0 < μ) (hne : μ ≠ m)
    (hU : IsEnergy L U) (hp : IsPair L p) {d : ℕ → Coeff}
    (hc : Approximates L p c) (hd : Approximates L (curvatureSq p) d) :
    Tendsto (fun l => estimate T m μ (readings L T m μ U) (c l) (d l))
      atTop (𝓝 (meanError L T U p)) := by
  have hx : Recovers c (readings L T m μ U).distinctFourth
      (-(T/m^2) * atomAvg (cross L T U p)) := by
    rw [show (readings L T m μ U).distinctFourth = _ from
      funext (distinct_four hL hU hT hm μ)]
    exact rec_scale (rec_cross hL hU T hp hc) _
  have hy : Recovers d (fun k => (readings L T m μ U).statics k - 1)
      (atomAvg (radial L T U (curvatureSq p))) := by
    simp only [static_eq hL hU]
    exact rec_radial hL hU T (curv_pair hp) hd
  unfold Recovers at hx hy
  have he := (tendsto_const_nhds (x := offSize L T U) |>.sub
    (hx.const_mul (2*m^2/T))).add hy
  have eq : offSize L T U - 2*m^2/T * (-(T/m^2) * atomAvg (cross L T U p)) +
      atomAvg (radial L T U (curvatureSq p)) = meanError L T U p := by
    rw [square_identity hL hU hp]
    field_simp
    ring
  rw [eq] at he
  have hoff := off_formula hL hU hT hm hμ hne
  dsimp only at hoff
  simp only [estimate,hoff]
  exact he
end Limits

/-- D. In the same fixed box, the true liquid's data alone reconstruct the error for every trial pair law, with any uniform cosine approximations. -/
theorem reconstruct_error (L T m μ : ℝ) (hL : 0 < L) (hT : 0 < T)
    (hm : 0 < m) (hμ : 0 < μ) (hne : μ ≠ m)
    (U : Config n → ℝ) (hU : IsEnergy L U) (p : Vec → ℝ) (hp : IsPair L p) :
    Integrable (errorSq U p) (positions L T U) ∧
    (∃ c d : ℕ → Coeff, Approximates L p c ∧ Approximates L (curvatureSq p) d) ∧
    ∀ c d : ℕ → Coeff, Approximates L p c → Approximates L (curvatureSq p) d →
      Tendsto (fun l => estimate T m μ (readings L T m μ U) (c l) (d l))
        atTop (𝓝 (meanError L T U p)) := by
  obtain ⟨c,hc⟩ := approx_exists hL hp
  obtain ⟨d,hd⟩ := approx_exists hL (curv_pair hp)
  exact ⟨error_int hL hU hp T, ⟨c,d,hc,hd⟩, fun _ _ =>
    estimate_limit hL hT hm hμ hne hU hp⟩

/-- C. For a fixed number of atoms in a fixed periodic box and at one temperature, agreement of the four measurements is equivalent to the specified pair energy up to a constant. This is the fixed-volume theorem; the infinite liquid is not treated in this file. -/
theorem one_odd_atom (L T m μ : ℝ) (hL : 0 < L) (hT : 0 < T)
    (hm : 0 < m) (hμ : 0 < μ) (hne : μ ≠ m)
    (U : Config n → ℝ) (hU : IsEnergy L U) (p : Vec → ℝ) (hp : IsPair L p) :
    readings L T m μ U = readings L T m μ (pairEnergy (n := n) p) ↔
      ∃ C : ℝ, ∀ x : Config n, U x = pairEnergy p x + C := by
  constructor
  · intro he
    obtain ⟨_,⟨c,d,hc,hd⟩,ht⟩ := reconstruct_error L T m μ hL hT hm hμ hne U hU p hp
    have ht' := (reconstruct_error (n := n) L T m μ hL hT hm hμ hne
      (pairEnergy p) (pair_reg hp) p hp).2.2 c d hc hd
    have hu := ht c d hc hd
    rw [he] at hu
    apply error_rigid hL hU hp (T := T)
    exact (tendsto_nhds_unique hu ht').trans (trial_zero hp L T)
  · rintro ⟨C,h⟩
    exact readings_const h L T m μ

section Triple

def bump (L : ℝ) (r : Vec) := 1 - Real.cos (2 * Real.pi / L * r 0)

def triple (L : ℝ) (x : Config 1) :=
  ∏ i : Atom 1, ∏ j ∈ Finset.univ.erase i, bump L (point x i - point x j)

lemma triple_reg {L : ℝ} (hL : 0 < L) : IsEnergy L (triple L) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold triple bump
    simp only [Pi.sub_apply, point]
    fun_prop
  · intro x z
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    unfold bump
    simp only [Pi.sub_apply, point]
    rw [show 2 * Real.pi / L * (x (i,0) + (z (i,0):ℝ)*L - (x (j,0) + (z (j,0):ℝ)*L)) =
      2 * Real.pi / L * (x (i,0) - x (j,0)) + ((z (i,0) - z (j,0) : ℤ):ℝ) * (2 * Real.pi)
      by push_cast; field_simp; ring, Real.cos_add_int_mul_two_pi]
  · intro σ x
    apply Fintype.prod_equiv σ
    intro i
    exact Finset.prod_equiv σ (by simp) (fun _ _ => rfl)
  · intro x s
    simp [triple, bump, point]

def threeAt (r s t : Vec) : Config 1 := fun c =>
  if c.1 = 0 then r c.2 else if c.1 = 1 then s c.2 else t c.2

lemma three_expand (f : Atom 1 → Atom 1 → ℝ) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, f i j) =
      f 0 1 + f 0 2 + (f 1 0 + f 1 2) + (f 2 0 + f 2 1) ∧
    (∏ i, ∏ j ∈ Finset.univ.erase i, f i j) =
      f 0 1 * f 0 2 * (f 1 0 * f 1 2) * (f 2 0 * f 2 1) := by
  have h0 : Finset.univ.erase (0:Atom 1) = {1,2} := by decide
  have h1 : Finset.univ.erase (1:Atom 1) = {0,2} := by decide
  have h2 : Finset.univ.erase (2:Atom 1) = {0,1} := by decide
  rw [Fin.sum_univ_three, Fin.prod_univ_three, h0, h1, h2]
  simp

lemma triple_collision (L : ℝ) (r : Vec) : triple L (threeAt r 0 0) = 0 := by
  unfold triple
  rw [(three_expand _).2]
  simp [point, threeAt, bump]

lemma pair_three (p : Vec → ℝ) (r : Vec) :
    pairEnergy p (threeAt r 0 0) = p r + p (-r) + p 0 := by
  unfold pairEnergy
  rw [(three_expand _).1]
  have e0 : point (threeAt r 0 0) 0 = r := by ext; simp [point,threeAt]
  have e1 : point (threeAt r 0 0) 1 = 0 := by ext; simp [point,threeAt]
  have e2 : point (threeAt r 0 0) 2 = 0 := by ext; simp [point,threeAt]
  simp [e0,e1,e2]
  ring

lemma triple_value {L : ℝ} (hL : 0 < L) :
    triple L (threeAt 0 (fun _ => L/4) (fun _ => L/2)) = 4 := by
  unfold triple
  rw [(three_expand _).2]
  have a : 2 * Real.pi / L * (L/4) = Real.pi / 2 := by field_simp; norm_num
  have b : 2 * Real.pi / L * (L/2) = Real.pi := by field_simp
  simp [point, threeAt, bump, show L/4 - L/2 = -(L/4) by ring,
    show L/2 - L/4 = L/4 by ring, a, b]
  ring

end Triple

/-- E. Every positive box size admits a three-atom energy, even under spatial inversion, with no pair representation. -/
theorem three_atom_example (L : ℝ) (hL : 0 < L) :
    ∃ U : Config 1 → ℝ, IsEnergy L U ∧ (∀ x : Config 1, U (-x) = U x) ∧
      ∀ p : Vec → ℝ, ¬ ∃ C : ℝ, ∀ x : Config 1, U x = pairEnergy p x + C := by
  refine ⟨triple L, triple_reg hL, ?_, ?_⟩
  · intro x
    have negs (a b : ℝ) : -a - -b = -(a - b) := by ring
    simp only [triple, bump, point, Pi.sub_apply, Pi.neg_apply, negs, mul_neg, Real.cos_neg]
  · rintro p ⟨C,h⟩
    have hc (r : Vec) := h (threeAt r 0 0)
    simp only [triple_collision, pair_three] at hc
    have hz := hc 0
    rw [neg_zero] at hz
    have hp (x : Config 1) : pairEnergy p x + C = 0 := by
      unfold pairEnergy
      rw [(three_expand _).1]
      have he (i j : Atom 1) := hc (point x i - point x j)
      simp only [neg_sub] at he
      linarith [he 0 1, he 0 2, he 1 2]
    have := triple_value hL
    rw [h, hp] at this
    norm_num at this

end OddAtom
