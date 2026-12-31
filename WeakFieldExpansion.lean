module
public import Mathlib
@[expose] public section
noncomputable section

namespace WeakFieldExpansion

open MeasureTheory

/-- Cartesian coordinates on the covering space of the unit spatial torus. -/
abbrev Space := Fin 3 → ℝ

/-- Time and the three Cartesian space coordinates. -/
abbrev Event := ℝ × Space

/-- A real scalar on spacetime. -/
abbrev ScalarField := Event → ℝ

/-- The time index is `none` and the three spatial indices are `some i`. -/
abbrev Axis := Option (Fin 3)

/-- Coordinate components of a covariant two-tensor. -/
abbrev Form := Matrix Axis Axis ℝ

/-- The coordinate tangent vector for a spacetime index. -/
def axisVector : Axis → Event
  | none => (1, 0)
  | some i => (0, Pi.single i 1)

/-- Coordinate differentiation of a scalar. -/
def coordD (i : Axis) (F : ScalarField) (p : Event) : ℝ :=
  fderiv ℝ F p (axisVector i)

/-- A half-open fundamental cube, counted once with ordinary Lebesgue measure. -/
def cell : Set Space := {x | ∀ i, 0 ≤ x i ∧ x i < 1}

/-- A smooth lifted field of period one separately in each spatial coordinate. -/
def SmoothPeriodic (F : ScalarField) : Prop :=
  (∀ k : ℕ, ContDiff ℝ k F) ∧
    ∀ (t : ℝ) (x : Space) (i : Fin 3), F (t, x + Pi.single i 1) = F (t, x)

/-- A nondegenerate closed comparison interval and a positive C² scale factor there.
The function is given on the real line so its derivatives at the ends are defined. -/
def Background (l r : ℝ) (a : ℝ → ℝ) : Prop :=
  l < r ∧ ∀ t ∈ Set.Icc l r, 0 < a t ∧ ContDiffAt ℝ 2 a t

/-- The prescribed flat FLRW expansion rate in the fixed time coordinate. -/
def hubble (a : ℝ → ℝ) (t : ℝ) : ℝ := deriv a t / a t

/-- The positive lapse in the scalar chart. -/
def lapse (Φ : ScalarField) (p : Event) : ℝ := Real.sqrt (1 + 2 * Φ p)

/-- The common spatial length factor in the scalar chart. -/
def spatialScale (a : ℝ → ℝ) (Ψ : ScalarField) (p : Event) : ℝ :=
  a p.1 * Real.sqrt (1 - 2 * Ψ p)

/-- The metric with zero shift, time entry −(1+2Φ) and spatial block a²(1−2Ψ) Id
on the admissible slab. -/
def metric (a : ℝ → ℝ) (Φ Ψ : ScalarField) (p : Event) : Form :=
  Matrix.diagonal (fun i : Axis =>
    if i = none then -(lapse Φ p ^ 2) else spatialScale a Ψ p ^ 2)

/-- The Levi-Civita formula for Γᵏᵢⱼ of a diagonal metric, using its diagonal inverse. -/
def christoffel (g : Event → Form) (k i j : Axis) (p : Event) : ℝ :=
  (coordD i (fun q => g q j k) p + coordD j (fun q => g q i k) p -
    coordD k (fun q => g q i j) p) / (2 * g p k k)

/-- The Ricci contraction of the coordinate curvature formula. -/
def ricci (g : Event → Form) (p : Event) : Form :=
  Matrix.of fun i j =>
    ∑ k : Axis, (coordD k (christoffel g k i j) p -
      coordD j (christoffel g k i k) p +
      ∑ m : Axis, (christoffel g k k m p * christoffel g m i j p -
        christoffel g k j m p * christoffel g m i k p))

/-- The matter tensor G + Λg of a diagonal metric in units 8πG_Newton = 1. -/
def matter (Λ : ℝ) (g : Event → Form) (p : Event) : Form :=
  let R := ricci g p
  let scal := ∑ k : Axis, R k k / g p k k
  Matrix.of fun i j => R i j + (Λ - scal / 2) * g p i j

/-- Evaluation of a covariant two-tensor on two coordinate vectors. -/
def pairing (A : Form) (X Y : Axis → ℝ) : ℝ :=
  ∑ i : Axis, ∑ j : Axis, A i j * X i * Y j

/-- Future causal vectors in the zero-shift chart, including the zero vector. -/
def FutureCausal (g : Form) (X : Axis → ℝ) : Prop :=
  0 ≤ X none ∧ pairing g X X ≤ 0

/-- The dominant energy condition on the Einstein source, excluding Λ from matter. -/
def Dominant (Λ : ℝ) (g : Event → Form) (p : Event) : Prop :=
  ∀ X Y : Axis → ℝ, FutureCausal (g p) X → FutureCausal (g p) Y →
    0 ≤ pairing (matter Λ g p) X Y

/-- Smooth periodic potentials, their amplitude cap and the pointwise energy condition
throughout the closed slab. The theorems restrict the cap to [0,1/4]. -/
def Admissible (l r Λ h : ℝ) (a : ℝ → ℝ) (Φ Ψ : ScalarField) : Prop :=
  SmoothPeriodic Φ ∧ SmoothPeriodic Ψ ∧
    ∀ t ∈ Set.Icc l r, ∀ x : Space,
      |Φ (t, x)| ≤ h ∧ |Ψ (t, x)| ≤ h ∧ Dominant Λ (metric a Φ Ψ) (t, x)

/-- One third of the expansion of the future unit normal, b_t/(Nb), where b is
the spatial length factor. -/
def localRate (a : ℝ → ℝ) (Φ Ψ : ScalarField) (p : Event) : ℝ :=
  coordD none (spatialScale a Ψ) p / (lapse Φ p * spatialScale a Ψ p)

/-- Integral on a whole slice with the induced proper-volume element b³ dx. -/
def sliceIntegral (a : ℝ → ℝ) (Ψ : ScalarField) (t : ℝ) (F : ScalarField) : ℝ :=
  ∫ x in cell, F (t, x) * spatialScale a Ψ (t, x) ^ 3

/-- Total proper volume of one torus slice. -/
def sliceVolume (a : ℝ → ℝ) (Ψ : ScalarField) (t : ℝ) : ℝ :=
  sliceIntegral a Ψ t (fun _ => 1)

/-- Proper-volume mean of the local normal expansion divided by three. -/
def normalMean (a : ℝ → ℝ) (Φ Ψ : ScalarField) (t : ℝ) : ℝ :=
  sliceIntegral a Ψ t (localRate a Φ Ψ) / sliceVolume a Ψ t

/-- One third of the logarithmic derivative of the actual proper volume. -/
def volumeRate (a : ℝ → ℝ) (Ψ : ScalarField) (t : ℝ) : ℝ :=
  deriv (fun s => Real.log (sliceVolume a Ψ s)) t / 3

/-- Matter energy density measured by the future unit normal N⁻¹ ∂ₜ. -/
def normalDensity (Λ : ℝ) (a : ℝ → ℝ) (Φ Ψ : ScalarField) (p : Event) : ℝ :=
  matter Λ (metric a Φ Ψ) p none none / lapse Φ p ^ 2

/-- Total normal-frame energy on a slice. -/
def totalEnergy (Λ : ℝ) (a : ℝ → ℝ) (Φ Ψ : ScalarField) (t : ℝ) : ℝ :=
  sliceIntegral a Ψ t (normalDensity Λ a Φ Ψ)

/-- Proper-volume mean of the normal-frame matter density. -/
def meanDensity (Λ : ℝ) (a : ℝ → ℝ) (Φ Ψ : ScalarField) (t : ℝ) : ℝ :=
  totalEnergy Λ a Φ Ψ t / sliceVolume a Ψ t

/-- Proper-volume integral of the spatial trace of the matter tensor. -/
def totalStress (Λ : ℝ) (a : ℝ → ℝ) (Φ Ψ : ScalarField) (t : ℝ) : ℝ :=
  sliceIntegral a Ψ t (fun p =>
    (∑ i : Fin 3, matter Λ (metric a Φ Ψ) p (some i) (some i)) /
      spatialScale a Ψ p ^ 2)

/-- Vanishing pressure of the spatially flat comparison universe. -/
def DustBackground (l r Λ : ℝ) (a : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc l r, Λ - 2 * deriv (hubble a) t - 3 * hubble a t ^ 2 = 0

/-- A nonnegative smooth single-stream dust source. The velocity is future unit
and may have spatial components. The covariant velocity is obtained by lowering
its index with the metric. -/
def IsDust (l r Λ : ℝ) (g : Event → Form) : Prop :=
  ∃ (μ : ScalarField) (U : Event → Axis → ℝ),
    SmoothPeriodic μ ∧ (∀ i : Axis, SmoothPeriodic (fun p => U p i)) ∧
    ∀ t ∈ Set.Icc l r, ∀ x : Space,
      let p : Event := (t, x)
      0 ≤ μ p ∧ 0 < U p none ∧ pairing (g p) (U p) (U p) = -1 ∧
      ∀ i j : Axis, matter Λ g p i j =
        μ p * (∑ k : Axis, g p i k * U p k) * (∑ k : Axis, g p j k * U p k)

/-- The flat dust comparison a(t) = t^(2/3) on the positive time axis. -/
def dustScale (t : ℝ) : ℝ := Real.exp ((2 / 3) * Real.log t)

/-- A spatially uniform oscillation of the spatial metric about the fixed comparison. -/
def ripple (h : ℝ) (p : Event) : ℝ :=
  (1 - Real.exp ((h / 50) * Real.sin ((p.1 - 3 / 2) / Real.sqrt h))) / 2

/-- A smooth periodic spatial profile with a narrow region of large negative
second derivative near zero when h is small and positive. -/
def spatialProfile (h z : ℝ) : ℝ :=
  -(h / 100) * Real.sqrt ((h ^ 3) ^ 2 + Real.sin (2 * Real.pi * z) ^ 2)

/-- The oscillation with a static inhomogeneous spatial factor, still with unit lapse. -/
def clumpedRipple (h : ℝ) (p : Event) : ℝ :=
  (1 - Real.exp ((h / 50) * Real.sin ((p.1 - 3 / 2) / Real.sqrt h) +
    2 * spatialProfile h (p.2 0))) / 2

open Filter Topology Metric

/-! ## Coordinate calculus

Jet records differentiability and the value on a single coordinate vector. Keeping both lets us
use the product rule repeatedly.
-/

def Jet (p : Event) (i : Axis) (F : ScalarField) (v : ℝ) : Prop :=
  DifferentiableAt ℝ F p ∧ coordD i F p = v

namespace Jet
variable {p : Event} {i : Axis} {F G : ScalarField} {v w : ℝ}

lemma const (p : Event) (i : Axis) (c : ℝ) : Jet p i (fun _ => c) 0 :=
  ⟨differentiableAt_const _, by simp [coordD]⟩

lemma add (hf : Jet p i F v) (hg : Jet p i G w) :
    Jet p i (fun x => F x + G x) (v+w) :=
  ⟨hf.1.add hg.1, by rw [← hf.2, ← hg.2]; simp [coordD, fderiv_fun_add hf.1 hg.1]⟩

lemma sub (hf : Jet p i F v) (hg : Jet p i G w) :
    Jet p i (fun x => F x - G x) (v-w) :=
  ⟨hf.1.sub hg.1, by rw [← hf.2, ← hg.2]; simp [coordD, fderiv_fun_sub hf.1 hg.1]⟩

lemma mul (hf : Jet p i F v) (hg : Jet p i G w) :
    Jet p i (fun x => F x * G x) (v * G p + F p * w) := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  rw [← hf.2, ← hg.2]
  simp [coordD, fderiv_fun_mul hf.1 hg.1, mul_comm, add_comm]

lemma time {f : ℝ → ℝ} (h : HasDerivAt f v p.1) (i : Axis) :
    Jet p i (fun q => f q.1) (v * (axisVector i).1) := by
  have d := h.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  exact ⟨d.differentiableAt, by unfold coordD; rw [show (fun q : Event => f q.1) = f ∘ Prod.fst from rfl, d.fderiv]; rfl⟩

lemma space {f : ℝ → ℝ} (h : HasDerivAt f v (p.2 0)) (i : Axis) :
    Jet p i (fun q => f (q.2 0)) (v * (axisVector i).2 0) := by
  let L : Event →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).comp
    (ContinuousLinearMap.snd ℝ ℝ Space)
  have d := h.comp_hasFDerivAt p L.hasFDerivAt
  exact ⟨d.differentiableAt, by unfold coordD; rw [show (fun q : Event => f (q.2 0)) = f ∘ L from rfl, d.fderiv]; rfl⟩
end Jet

lemma cell_pi : cell = Set.univ.pi (fun _ : Fin 3 => Set.Ico (0:ℝ) 1) := by
  ext x
  simp [cell, Set.mem_pi]

lemma cell_vol : volume cell = 1 := by
  rw [cell_pi, volume_pi, Measure.pi_pi]
  simp [Real.volume_Ico]

lemma cell_const (a : ℝ) : (∫ _ : Space in cell, a) = a := by
  simp [measureReal_def, cell_vol]

lemma cell_int {f : Space → ℝ} (hf : Continuous f) : IntegrableOn f cell := by
  refine (hf.continuousOn.integrableOn_compact
    (isCompact_Icc (a := (0 : Space)) (b := 1))).mono_set ?_
  exact fun x hx => ⟨fun i => (hx i).1, fun i => (hx i).2.le⟩

lemma cell_eval (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x in cell, f (x 0)) = ∫ z in Set.Ico (0:ℝ) 1, f z := by
  let μ : Measure ℝ := volume.restrict (Set.Ico 0 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ico]⟩
  rw [cell_pi, volume_pi, Measure.restrict_pi_pi]
  exact integral_comp_eval (μ := fun _ : Fin 3 => μ) (i := 0) hf.aestronglyMeasurable

/-! ## General diagonal metric

The connection table is linear in the log derivatives and two scaled terms. Applying the same
table to their derivatives gives the differentiated connection.
-/

def logF (F : ScalarField) : ScalarField := fun p => Real.log (F p)
def ld (F : ScalarField) (p : Event) (i : Axis) : ℝ := coordD i (logF F) p
def ld2 (F : ScalarField) (p : Event) (d i : Axis) : ℝ :=
  coordD d (fun q => ld F q i) p

structure Reg (F : ScalarField) (p : Event) : Prop where
  pos : 0 < F p
  cd : ContDiffAt ℝ 2 F p

namespace Reg
variable {F G : ScalarField} {p : Event}
lemma near (h : Reg F p) : ∀ᶠ q in 𝓝 p, Reg F q := by
  filter_upwards [h.cd.continuousAt.eventually (lt_mem_nhds h.pos),
    h.cd.eventually (by norm_num)] with q a b
  exact ⟨a,b⟩
lemma diff (h : Reg F p) : DifferentiableAt ℝ F p := h.cd.differentiableAt (by norm_num)
lemma log_cd (h : Reg F p) : ContDiffAt ℝ 2 (logF F) p := h.cd.log h.pos.ne'
lemma log_jet (h : Reg F p) (i : Axis) : Jet p i (logF F) (ld F p i) :=
  ⟨h.log_cd.differentiableAt (by norm_num), rfl⟩
lemma jet (h : Reg F p) (i : Axis) : Jet p i F (F p * ld F p i) := by
  refine ⟨h.diff, ?_⟩
  unfold ld logF coordD
  rw [(h.diff.hasFDerivAt.log h.pos.ne').fderiv]
  simp [h.pos.ne']
lemma jet2 (h : Reg F p) (d i : Axis) :
    Jet p d (fun q => ld F q i) (ld2 F p d i) := by
  have c : ContDiffAt ℝ 1 (fun q => ld F q i) p :=
    (h.log_cd.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).clm_apply contDiffAt_const
  exact ⟨c.differentiableAt (by norm_num), rfl⟩

def ratio (F G : ScalarField) (p : Event) := Real.exp (2*(logF F p-logF G p))
lemma ratio_eq (h : Reg F p) (g : Reg G p) : ratio F G p = F p^2/G p^2 := by
  rw [ratio, two_mul, Real.exp_add, Real.exp_sub, logF, logF, Real.exp_log h.pos,
    Real.exp_log g.pos, ← sq, div_pow]
lemma ratio_jet (h : Reg F p) (g : Reg G p) (d : Axis) :
    Jet p d (ratio F G) (2*(F p^2/G p^2)*(ld F p d-ld G p d)) := by
  have j := (Jet.const p d 2).mul ((h.log_jet d).sub (g.log_jet d))
  have e := j.1.hasFDerivAt.exp
  refine ⟨e.differentiableAt, ?_⟩
  unfold coordD ratio
  rw [e.fderiv, smul_apply, smul_eq_mul]
  change ratio F G p * coordD d _ p = _
  rw [j.2, h.ratio_eq g]
  ring
end Reg

def chart (N b : ScalarField) (p : Event) : Form :=
  Matrix.diagonal (fun i => if i = none then -(N p ^ 2) else b p ^ 2)

def gamma : Axis → Axis → Axis → (Axis → ℝ) → (Axis → ℝ) → (Axis → ℝ) → ℝ → ℝ
  | none, none, j, A, _, _, _ => A j
  | none, some i, none, A, _, _, _ => A (some i)
  | none, some i, some j, _, _, _, y => if i = j then y else 0
  | some k, none, none, _, _, X, _ => X (some k)
  | some k, none, some j, _, W, _, _ => if k = j then W none else 0
  | some k, some i, none, _, W, _, _ => if k = i then W none else 0
  | some k, some i, some j, _, W, _, _ =>
    (if k = i then W (some j) else 0) + (if k = j then W (some i) else 0) -
      (if i = j then W (some k) else 0)

def connect (n b : ℝ) (A W : Axis → ℝ) (k i j : Axis) :=
  gamma k i j A W (fun r => n^2/b^2*A r) (b^2/n^2*W none)

def dconnect (n b : ℝ) (A W : Axis → ℝ) (D E : Axis → Axis → ℝ) (d k i j : Axis) :=
  gamma k i j (D d) (E d)
    (fun r => 2*(n^2/b^2)*(A d-W d)*A r + n^2/b^2*D d r)
    (2*(b^2/n^2)*(W d-A d)*W none + b^2/n^2*E d none)

set_option maxHeartbeats 1000000 in
lemma chart_conn {N b : ScalarField} {p : Event} (hn : Reg N p) (hb : Reg b p)
    (k i j : Axis) : christoffel (chart N b) k i j p =
      connect (N p) (b p) (ld N p) (ld b p) k i j := by
  have ed (d a c : Axis) : coordD d (fun q => chart N b q a c) p =
      if a = c then (if a = none then -2*N p^2*ld N p d else 2*b p^2*ld b p d) else 0 := by
    by_cases e : a = c
    · subst c
      by_cases f : a = none
      · simp only [chart, f, Matrix.diagonal_apply_eq, ite_true, sq]
        have h := ((Jet.const p d (-1)).mul ((hn.jet d).mul (hn.jet d))).2
        simp only [neg_one_mul] at h
        rw [h]; ring
      · simp only [chart, Matrix.diagonal_apply_eq, f, ite_false, ite_true, sq]
        rw [((hb.jet d).mul (hb.jet d)).2]; ring
    · simp [chart, e, coordD]
  have n := hn.pos
  have v := hb.pos
  unfold christoffel
  rw [ed, ed, ed]
  cases k <;> cases i <;> cases j <;>
    simp [connect, gamma, chart] <;> (try split_ifs) <;> field_simp <;> first | ring1 | grind

lemma gamma_jet {p : Event} {d : Axis} {A W X : Event → Axis → ℝ} {Y : ScalarField}
    {a w x : Axis → ℝ} {y : ℝ} (ha : ∀ r, Jet p d (fun q => A q r) (a r))
    (hw : ∀ r, Jet p d (fun q => W q r) (w r)) (hx : ∀ r, Jet p d (fun q => X q r) (x r))
    (hy : Jet p d Y y) (k i j : Axis) :
    Jet p d (fun q => gamma k i j (A q) (W q) (X q) (Y q)) (gamma k i j a w x y) := by
  have hw' (P : Prop) [Decidable P] (r : Axis) :
      Jet p d (fun q => if P then W q r else 0) (if P then w r else 0) := by
    split <;> [exact hw r; exact Jet.const _ _ _]
  cases k <;> cases i <;> cases j <;> simp only [gamma] <;>
    first | exact ha _ | exact hx _ | exact hw' _ _ |
      exact ((hw' _ _).add (hw' _ _)).sub (hw' _ _) | split <;> [exact hy; exact Jet.const _ _ _]

lemma chart_dconn {N b : ScalarField} {p : Event} (hn : Reg N p) (hb : Reg b p)
    (d k i j : Axis) : coordD d (christoffel (chart N b) k i j) p =
      dconnect (N p) (b p) (ld N p) (ld b p) (ld2 N p) (ld2 b p) d k i j := by
  have e : christoffel (chart N b) k i j =ᶠ[𝓝 p] fun q =>
      gamma k i j (ld N q) (ld b q) (fun r => Reg.ratio N b q * ld N q r)
        (Reg.ratio b N q * ld b q none) := by
    filter_upwards [hn.near, hb.near] with q n v
    rw [chart_conn n v, n.ratio_eq v, v.ratio_eq n]
    rfl
  have gx := fun r => (hn.ratio_jet hb d).mul (hn.jet2 d r)
  have gy := (hb.ratio_jet hn d).mul (hb.jet2 d none)
  simp only [hn.ratio_eq hb, hb.ratio_eq hn] at gx gy
  unfold coordD
  rw [e.fderiv_eq]
  exact (gamma_jet (A := ld N) (W := ld b)
    (X := fun q r => Reg.ratio N b q * ld N q r)
    (hn.jet2 d) (hb.jet2 d) gx gy k i j).2

def diagRic (n b : ℝ) (A W : Axis → ℝ) (D E : Axis → Axis → ℝ) (i : Axis) : ℝ :=
  ∑ k : Axis, (dconnect n b A W D E k k i i - dconnect n b A W D E i k i k +
    ∑ m : Axis, (connect n b A W k k m * connect n b A W m i i -
      connect n b A W k i m * connect n b A W m i k))

set_option maxHeartbeats 3000000 in
lemma diag_contract {n b : ℝ} (hn : 0 < n) (hb : 0 < b) (A W : Axis → ℝ)
    (D E : Axis → Axis → ℝ) :
    b^2 * diagRic n b A W D E none / n^2 +
      (∑ i : Fin 3, diagRic n b A W D E (some i)) =
    6*b^2*(W none/n)^2 - 2*∑ i : Fin 3, (2*E (some i) (some i) + W (some i)^2) := by
  norm_num [diagRic, Fintype.sum_option, Fin.sum_univ_three, dconnect, connect, gamma]
  field_simp
  ring

def curvatureTerm (b : ScalarField) (p : Event) :=
  ∑ i : Fin 3, (2*ld2 b p (some i) (some i) + ld b p (some i)^2)

lemma hamiltonian {N b : ScalarField} {p : Event} (hn : Reg N p) (hb : Reg b p)
    (Λ : ℝ) :
    b p^2 * (matter Λ (chart N b) p none none / N p^2 + Λ -
      3*(coordD none b p / (N p*b p))^2) = -curvatureTerm b p := by
  have er (i : Axis) : ricci (chart N b) p i i =
      diagRic (N p) (b p) (ld N p) (ld b p) (ld2 N p) (ld2 b p) i := by
    simp only [ricci, Matrix.of_apply, chart_dconn hn hb, chart_conn hn hb, diagRic]
  have hd := diag_contract hn.pos hb.pos (ld N p) (ld b p) (ld2 N p) (ld2 b p)
  have diag (i : Axis) : chart N b p i i =
      if i = none then -(N p ^ 2) else b p ^ 2 := Matrix.diagonal_apply_eq _ _
  simp only [matter, Matrix.of_apply, er, Fintype.sum_option, diag, reduceCtorEq,
    ite_false, ite_true, ← Finset.sum_div, (hb.jet none).2]
  unfold curvatureTerm
  have n := hn.pos
  have v := hb.pos
  field_simp at hd ⊢
  linear_combination hd

/-! ## Spatial fluxes and differentiation on a slice

Opposite faces cancel for periodic fluxes. A compactness argument gives a common local bound for
differentiation under the integral.
-/

lemma coord_cd {F : ScalarField} {p : Event} {m : WithTop ℕ∞}
    (h : ContDiffAt ℝ (m+1) F p) (i : Axis) : ContDiffAt ℝ m (coordD i F) p :=
  (h.fderiv_right le_rfl).clm_apply contDiffAt_const

lemma slice_cont {F : ScalarField} {t : ℝ} (h : ∀ x, ContinuousAt F (t,x)) :
    Continuous (fun x => F (t,x)) :=
  continuous_iff_continuousAt.mpr fun x => (h x).comp (by fun_prop : ContinuousAt
    (fun y : Space => (t,y)) x)

lemma cell_ae : cell =ᵐ[volume] Set.Icc (0:Space) 1 := by
  rw [cell_pi, volume_pi]
  exact Measure.univ_pi_Ico_ae_eq_Icc (f := (0:Space)) (g := 1)

def Period (F : ScalarField) :=
  ∀ (p : Event) (i : Fin 3), F (p + axisVector (some i)) = F p

lemma Period.coord {F : ScalarField} (h : Period F) (d : Axis) : Period (coordD d F) := by
  intro p i
  have e : (fun q => F (q + axisVector (some i))) = F := funext fun q => h q i
  unfold coordD
  rw [← fderiv_comp_add_right, e]

lemma cell_div (t : ℝ) (F : Fin 3 → ScalarField)
    (hf : ∀ i x, ContDiffAt ℝ 1 (F i) (t,x))
    (per : ∀ i, Period (F i)) :
    (∫ x in cell, ∑ i, coordD (some i) (F i) (t,x)) = 0 := by
  let L := ContinuousLinearMap.inr ℝ ℝ Space
  let D := fun (i : Fin 3) (x : Space) => (fderiv ℝ (F i) (t,x)).comp L
  have c (i : Fin 3) := slice_cont (F := F i) (fun x => (hf i x).continuousAt)
  have der (x : Space) (i : Fin 3) : HasFDerivAt (fun y => F i (t,y)) (D i x) x :=
    ((hf i x).differentiableAt (by norm_num)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right t x)
  have v : Continuous (fun x => ∑ i, D i x (Pi.single i 1)) := by
    apply continuous_finsetSum
    intro i _
    exact slice_cont (F := coordD (some i) (F i)) fun x =>
      (coord_cd (m := 0) (by simpa using hf i x) _).continuousAt
  rw [setIntegral_congr_set cell_ae]
  refine (integral_divergence_of_hasFDerivAt_off_countable' (n := 2) 0 1
    (fun _ => zero_le_one) (fun i x => F i (t,x)) D ∅ Set.countable_empty
    (fun i => (c i).continuousOn) (fun x _ => der x)
    (v.continuousOn.integrableOn_compact isCompact_Icc)).trans ?_
  apply Finset.sum_eq_zero
  intro i _
  apply sub_eq_zero.mpr
  apply integral_congr_ae
  filter_upwards with x
  change F i (t, i.insertNth 1 x) = F i (t, i.insertNth 0 x)
  rw [← per i (t, i.insertNth 0 x) i]
  congr 1
  ext j
  · simp [axisVector]
  · refine i.succAboveCases ?_ (fun k => ?_) j <;>
      simp [axisVector, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

lemma time_compact {I : Set Space} (hi : IsCompact I) {t : ℝ} {F : ScalarField} (hf : ∀ x, ContDiffAt ℝ 1 F (t,x)) :
    HasDerivAt (fun s => ∫ x in I, F (s,x))
      (∫ x in I, coordD none F (t,x)) t := by
  let D := coordD none F
  have c (p : Event) (h : ContDiffAt ℝ 1 F p) : ContinuousAt D p :=
    (coord_cd (m := 0) (by simpa using h) none).continuousAt
  have ci := slice_cont (F := D) (t := t) (fun x => c _ (hf x))
  obtain ⟨M,hM⟩ := hi.exists_bound_of_continuousOn ci.continuousOn
  let S := {p | ContDiffAt ℝ 1 F p ∧ ‖D p‖ < M+1}
  have hs : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    exact (hp.1.eventually (by norm_num)).and ((c p hp.1).norm.eventually (gt_mem_nhds hp.2))
  obtain ⟨u,v,hu,_,ht,hv,sub⟩ := generalized_tube_lemma (isCompact_singleton (x := t)) hi hs
    (by rintro ⟨s,x⟩ ⟨hs,hx⟩; obtain rfl : s = t := hs
        exact ⟨hf _, (hM x hx).trans_lt (by linarith)⟩)
  have un := hu.mem_nhds (ht (Set.mem_singleton t))
  have ec : ∀ᵐ x ∂volume.restrict I, x ∈ I := by
    exact ae_restrict_mem hi.measurableSet
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => F (s,x)) (F' := fun s x => D (s,x)) (bound := fun _ => M+1)
    un ?_ ((slice_cont (F := F) (t := t) (fun x => (hf x).continuousAt)).continuousOn.integrableOn_compact hi)
    ci.aestronglyMeasurable ?_ (integrableOn_const hi.measure_lt_top.ne) ?_).2
  · filter_upwards [un] with s h
    apply ContinuousOn.aestronglyMeasurable _ hi.measurableSet
    intro x hx
    exact ((sub (show (s,x) ∈ u ×ˢ v from ⟨h,hv hx⟩)).1.continuousAt.comp
      (by fun_prop : ContinuousAt (fun y : Space => (s,y)) x)).continuousWithinAt
  · filter_upwards [ec] with x hx
    exact fun s h => (sub (show (s,x) ∈ u ×ˢ v from ⟨h,hv hx⟩)).2.le
  · filter_upwards [ec] with x hx
    intro s h
    have d := (sub (show (s,x) ∈ u ×ˢ v from ⟨h,hv hx⟩)).1.differentiableAt (by norm_num)
    exact (d.hasFDerivAt.comp s (hasFDerivAt_prodMk_left s x)).hasDerivAt

lemma time_integral {t : ℝ} {F : ScalarField} (hf : ∀ x, ContDiffAt ℝ 1 F (t,x)) :
    HasDerivAt (fun s => ∫ x in cell, F (s,x))
      (∫ x in cell, coordD none F (t,x)) t := by
  simp only [Measure.restrict_congr_set cell_ae]
  exact time_compact isCompact_Icc hf

def lap (b : ScalarField) (p : Event) := ∑ i : Fin 3, ld2 b p (some i) (some i)
def gradSq (b : ScalarField) (p : Event) := ∑ i : Fin 3, ld b p (some i)^2

lemma curvature_split (b : ScalarField) (p : Event) :
    curvatureTerm b p = 2*lap b p + gradSq b p := by
  simp [curvatureTerm, lap, gradSq, Finset.sum_add_distrib, Finset.mul_sum]

lemma ld_cd {p : Event} {b : ScalarField} (h : Reg b p) (i : Axis) :
    ContDiffAt ℝ 1 (fun q => ld b q i) p :=
  coord_cd (by convert h.log_cd using 1; norm_num) i

lemma lap_cont {b : ScalarField} {t : ℝ} (h : ∀ x, Reg b (t,x)) :
    Continuous (fun x => lap b (t,x)) := by
  unfold lap
  apply continuous_finsetSum
  intro i _
  apply slice_cont (F := coordD (some i) (fun q => ld b q (some i)))
  exact fun x => (coord_cd (m := 0) (by simpa using ld_cd (h x) (some i)) _).continuousAt

lemma grad_cont {b : ScalarField} {t : ℝ} (h : ∀ x, Reg b (t,x)) :
    Continuous (fun x => gradSq b (t,x)) := by
  unfold gradSq
  apply continuous_finsetSum
  intro i _
  exact (slice_cont (F := fun q => ld b q (some i)) (t := t)
    fun x => (ld_cd (h x) _).continuousAt).pow _

lemma flux_integrals {b : ScalarField} {t : ℝ} (h : ∀ x, Reg b (t,x)) (hp : Period b) :
    (∫ x in cell, lap b (t,x)) = 0 ∧
    (∫ x in cell, b (t,x)*(lap b (t,x)+gradSq b (t,x))) = 0 := by
  have e (i : Fin 3) : Period (fun q => ld b q (some i)) :=
    Period.coord (F := logF b) (fun q j => congrArg Real.log (hp q j)) _
  refine ⟨cell_div t (fun i q => ld b q (some i)) (fun i x => ld_cd (h x) _) e, ?_⟩
  let F := fun (i : Fin 3) (q : Event) => b q * ld b q (some i)
  have d := cell_div t F (fun i x =>
    ((h x).cd.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).mul (ld_cd (h x) _))
    (by intro i q j; unfold F; rw [hp q j]; exact congrArg (b q * ·) (e i q j))
  have r (x : Space) (i : Fin 3) : coordD (some i) (F i) (t,x) =
      b (t,x)*(ld2 b (t,x) (some i) (some i)+ld b (t,x) (some i)^2) := by
    unfold F
    rw [(((h x).jet (some i)).mul ((h x).jet2 (some i) (some i))).2]
    ring
  simpa only [r, ← Finset.mul_sum, Finset.sum_add_distrib, lap, gradSq] using d

lemma normal_nonneg {Λ : ℝ} {N b : ScalarField} {p : Event}
    (h : Dominant Λ (chart N b) p) : 0 ≤ matter Λ (chart N b) p none none / N p^2 := by
  let X := fun i : Axis => if i = none then (1:ℝ) else 0
  have e (A : Form) : pairing A X X = A none none := by simp [pairing, X]
  have c : FutureCausal (chart N b p) X :=
    ⟨by simp [X], by rw [e]; simp [chart, sq_nonneg]⟩
  exact div_nonneg (by rw [← e (matter Λ (chart N b) p)]; exact h X X c c) (sq_nonneg _)

lemma sqrt_close {h v : ℝ} (he : h ≤ 1/4) (hv : |v| ≤ h) :
    0 < 1 + 2*v ∧ |Real.sqrt (1+2*v)-1| ≤ 2*h := by
  obtain ⟨a,c⟩ := abs_le.mp hv
  have d : 0 < 1+2*v := by linarith
  have s := Real.sq_sqrt d.le
  have n := Real.sqrt_nonneg (1+2*v)
  refine ⟨d, abs_le.mpr ⟨?_, ?_⟩⟩
  · nlinarith [mul_nonneg n (abs_nonneg v), mul_nonneg n ((abs_nonneg v).trans hv)]
  · nlinarith [mul_nonneg n ((abs_nonneg v).trans hv)]

/-! ## Momentum and evolution equations

Testing the energy condition on null rays bounds the spatial gradient of the expansion and the
normal Ricci component.
-/

lemma Reg.ld2_symm {F : ScalarField} {p : Event} (hf : Reg F p) (i j : Axis) :
    ld2 F p i j = ld2 F p j i := by
  have d := (hf.log_cd.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).differentiableAt
    (by norm_num)
  have e (k : Axis) := (d.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (axisVector k) p)).fderiv
  unfold ld2 ld coordD
  rw [e j, e i]
  simpa using hf.log_cd.isSymmSndFDerivAt (by simp) (axisVector i) (axisVector j)

def expansion (N b : ScalarField) (p : Event) :=
  coordD none b p / (N p*b p)

lemma expansion_cd {N b : ScalarField} {p : Event} (hn : Reg N p) (hb : Reg b p) :
    ContDiffAt ℝ 1 (expansion N b) p :=
  (coord_cd (m := 1) (by convert hb.cd using 1; norm_num) none).div
    ((hn.cd.mul hb.cd).of_le (by norm_num)) (mul_pos hn.pos hb.pos).ne'

lemma expansion_eq {N b : ScalarField} {p : Event} (hn : Reg N p) (hb : Reg b p) :
    ld b p none = N p * expansion N b p := by
  have n := hn.pos
  have v := hb.pos
  rw [expansion, (hb.jet none).2]
  field_simp

lemma expansion_d {N b : ScalarField} {p : Event} (hn : Reg N p) (hb : Reg b p) (i : Axis) :
    ld2 b p i none = ld N p i * ld b p none + N p * coordD i (expansion N b) p := by
  have e : (fun q => ld b q none) =ᶠ[𝓝 p] fun q => N q * expansion N b q := by
    filter_upwards [hn.near,hb.near] with q n v
    exact expansion_eq n v
  have j : Jet p i (expansion N b) (coordD i (expansion N b) p) :=
    ⟨(expansion_cd hn hb).differentiableAt (by norm_num),rfl⟩
  have d := ((hn.jet i).mul j).2
  unfold ld2
  rw [show coordD i (fun q => ld b q none) p =
    coordD i (fun q => N q * expansion N b q) p by unfold coordD; rw [e.fderiv_eq], d,
    expansion_eq hn hb]
  ring

def compRic (n b : ℝ) (A W : Axis → ℝ) (D E : Axis → Axis → ℝ) (i j : Axis) : ℝ :=
  ∑ k : Axis, (dconnect n b A W D E k k i j - dconnect n b A W D E j k i k +
    ∑ m : Axis, (connect n b A W k k m * connect n b A W m i j -
      connect n b A W k j m * connect n b A W m i k))

lemma chart_ric {N b : ScalarField} {p : Event} (hn : Reg N p) (hb : Reg b p) (i j : Axis) :
    ricci (chart N b) p i j =
      compRic (N p) (b p) (ld N p) (ld b p) (ld2 N p) (ld2 b p) i j := by
  simp only [ricci, Matrix.of_apply, chart_dconn hn hb, chart_conn hn hb, compRic]

set_option maxHeartbeats 2200000 in
lemma mixed_contract {n b : ℝ} (hn : 0 < n) (hb : 0 < b) (A W : Axis → ℝ)
    (D E : Axis → Axis → ℝ) (i : Fin 3)
    (d : D none (some i) = D (some i) none) (e : E none (some i) = E (some i) none) :
    compRic n b A W D E none (some i) = -2*(E (some i) none - A (some i)*W none) ∧
    compRic n b A W D E (some i) none = -2*(E (some i) none - A (some i)*W none) := by
  fin_cases i <;> constructor <;>
    norm_num [compRic, Fintype.sum_option, Fin.sum_univ_three, dconnect, connect, gamma] at * <;>
    (try rw [d]) <;> (try rw [e]) <;> (try field_simp)  <;> ring

lemma momentum {N b : ScalarField} {p : Event} (hn : Reg N p) (hb : Reg b p)
    (Λ : ℝ) (i : Fin 3) :
    matter Λ (chart N b) p none (some i) = -2*N p*coordD (some i) (expansion N b) p ∧
    matter Λ (chart N b) p (some i) none = -2*N p*coordD (some i) (expansion N b) p := by
  have h := mixed_contract hn.pos hb.pos (ld N p) (ld b p) (ld2 N p) (ld2 b p) i
    (hn.ld2_symm _ _) (hb.ld2_symm _ _)
  have e : chart N b p none (some i) = 0 := by simp [chart]
  have f : chart N b p (some i) none = 0 := by simp [chart]
  simp only [matter, Matrix.of_apply, e, f, mul_zero, add_zero, chart_ric hn hb, h.1, h.2,
    expansion_d hn hb]
  constructor <;> ring

def lapseFlux (N b : ScalarField) (i : Fin 3) (p : Event) :=
  b p * (N p * ld N p (some i))

def fluxDiv (N b : ScalarField) (p : Event) :=
  ∑ i : Fin 3, coordD (some i) (lapseFlux N b i) p

def normalRic (N b : ScalarField) (p : Event) :=
  ricci (chart N b) p none none / N p^2

lemma time_contract {n b : ℝ} (_hn : 0 < n) (hb : 0 < b) (A W : Axis → ℝ)
    (D E : Axis → Axis → ℝ) :
    compRic n b A W D E none none =
      n^2/b^2*(∑ i : Fin 3, (W (some i)*A (some i) + A (some i)^2 + D (some i) (some i))) -
      3*(E none none - A none * W none + W none^2) := by
  norm_num [compRic, Fintype.sum_option, Fin.sum_univ_three, dconnect, connect, gamma]
  field_simp
  ring

lemma evolution {N b : ScalarField} {p : Event} (hn : Reg N p) (hb : Reg b p) :
    b p^3 * (coordD none (expansion N b) p + N p * expansion N b p ^ 2 +
      N p * normalRic N b p / 3) = fluxDiv N b p / 3 := by
  have e (i : Fin 3) : coordD (some i) (lapseFlux N b i) p =
      b p * N p * (ld b p (some i)*ld N p (some i) + ld N p (some i)^2 +
        ld2 N p (some i) (some i)) := by
    unfold lapseFlux
    rw [((hb.jet (some i)).mul ((hn.jet (some i)).mul (hn.jet2 (some i) (some i)))).2]
    ring
  rw [normalRic, chart_ric hn hb, time_contract hn.pos hb.pos, expansion_d hn hb, fluxDiv]
  simp only [e, ← Finset.mul_sum]
  rw [expansion_eq hn hb]
  have n := hn.pos
  have v := hb.pos
  field_simp
  ring

def rhoF (Λ : ℝ) (N b : ScalarField) (p : Event) := matter Λ (chart N b) p none none / N p^2
def stress (Λ : ℝ) (N b : ScalarField) (p : Event) :=
  (∑ i : Fin 3, matter Λ (chart N b) p (some i) (some i)) / b p^2

lemma trace_eq {N b : ScalarField} {p : Event} (hn : Reg N p) (hb : Reg b p) (Λ : ℝ) :
    normalRic N b p = (rhoF Λ N b p + stress Λ N b p)/2 - Λ := by
  have n := hn.pos
  have v := hb.pos
  have diag (i : Axis) : chart N b p i i =
      if i = none then -(N p ^ 2) else b p ^ 2 := Matrix.diagonal_apply_eq _ _
  simp [normalRic, rhoF, stress, matter, diag, Fintype.sum_option, Fin.sum_univ_three]
  field_simp
  ring

def ray (n b : ℝ) (i : Fin 3) (s : ℝ) : Axis → ℝ :=
  fun j => if j = none then b else if j = some i then s*n else 0

lemma pair_ray (T : Form) (n b : ℝ) (i : Fin 3) (s t : ℝ) :
    pairing T (ray n b i s) (ray n b i t) =
      T none none*b^2 + T none (some i)*b*(t*n) + T (some i) none*(s*n)*b +
        T (some i) (some i)*(s*n)*(t*n) := by
  fin_cases i <;> norm_num [pairing, Fintype.sum_option, Fin.sum_univ_three, ray] <;> ring

lemma ray_causal {N b : ScalarField} {p : Event} (hb : Reg b p) (i : Fin 3)
    {s : ℝ} (hs : s^2 ≤ 1) : FutureCausal (chart N b p) (ray (N p) (b p) i s) := by
  refine ⟨hb.pos.le, ?_⟩
  rw [pair_ray]
  simp [chart]
  linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (N p*b p))]

lemma energy_bounds {N b : ScalarField} {p : Event} (hn : Reg N p) (hb : Reg b p)
    {Λ : ℝ} (dom : Dominant Λ (chart N b) p) (i : Fin 3) :
    2*|coordD (some i) (expansion N b) p| ≤ b p * rhoF Λ N b p ∧
    |matter Λ (chart N b) p (some i) (some i) / b p^2| ≤ rhoF Λ N b p := by
  have r (s t : ℝ) (hs : s^2 ≤ 1) (ht : t^2 ≤ 1) :=
    dom _ _ (ray_causal hb i hs) (ray_causal hb i ht)
  obtain ⟨e,f⟩ := momentum hn hb Λ i
  simp only [pair_ray,e,f] at r
  have n := hn.pos
  have v := hb.pos
  have a := r 0 1 (by norm_num) (by norm_num)
  have c := r 0 (-1) (by norm_num) (by norm_num)
  have d := r 1 (-1) (by norm_num) (by norm_num)
  have g := r 1 1 (by norm_num) (by norm_num)
  have j := r (-1) (-1) (by norm_num) (by norm_num)
  unfold rhoF
  constructor
  · rw [← abs_of_pos (by norm_num : (0:ℝ) < 2), ← abs_mul]
    apply abs_le.mpr
    constructor <;> field_simp <;> apply (mul_le_mul_iff_right₀ v).mp <;> linarith
  · apply abs_le.mpr
    constructor <;> field_simp <;> linarith

lemma ric_bound {N b : ScalarField} {p : Event} (hn : Reg N p) (hb : Reg b p)
    {Λ : ℝ} (dom : Dominant Λ (chart N b) p) :
    |normalRic N b p| ≤ 2 * rhoF Λ N b p + |Λ| := by
  have s : |stress Λ N b p| ≤ 3*rhoF Λ N b p := by
    rw [stress, Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (energy_bounds hn hb dom i).2)
  rw [trace_eq hn hb Λ]
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp s).1, (abs_le.mp s).2, le_abs_self Λ,
    neg_le_abs Λ, abs_nonneg (stress Λ N b p)]

/-! ## Local estimates on cubes

The norm on Space is the sup norm. Translation and Fubini give the enlargement estimate and
control the error of an average.
-/

abbrev boxInt (s : ℝ) (c : Space) (f : Space → ℝ) : ℝ :=
  ∫ x in closedBall c s, f x

lemma box_const {s : ℝ} (hs : 0 ≤ s) (c : Space) (a : ℝ) :
    boxInt s c (fun _ => a) = 8*s^3*a := by
  rw [boxInt, setIntegral_const, measureReal_def, Real.volume_pi_closedBall c hs,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [Fintype.card_fin, smul_eq_mul]
  ring

lemma box_int {f : Space → ℝ} (hf : Continuous f) {s : ℝ} {c : Space} :
    IntegrableOn f (closedBall c s) :=
  hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)

lemma box_mono {f g : Space → ℝ} {s : ℝ} {c : Space}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ x ∈ closedBall c s, f x ≤ g x) :
    boxInt s c f ≤ boxInt s c g :=
  setIntegral_mono_on (box_int hf) (box_int hg) measurableSet_closedBall h

lemma box_subset {f : Space → ℝ} {s r : ℝ} {c y : Space}
    (hf : Continuous f) (h : ∀ x, 0 ≤ f x) (e : s + dist c y ≤ r) :
    boxInt s c f ≤ boxInt r y f := by
  refine setIntegral_mono_set (box_int hf) (Eventually.of_forall h)
    (Eventually.of_forall (fun x hx => ?_))
  exact mem_closedBall.mpr ((dist_triangle x c y).trans
    ((add_le_add_left (mem_closedBall.mp hx) _).trans e))

lemma box_shift (s : ℝ) (c z : Space) (f : Space → ℝ) :
    boxInt s c (fun x => f (x+z)) = boxInt s (c+z) f := by
  have e : (fun x => x+z) ⁻¹' closedBall (c+z) s = closedBall c s := by
    ext x
    simp [mem_closedBall]
  unfold boxInt
  rw [← e]
  exact (measurePreserving_add_right volume z).setIntegral_preimage_emb
    (Homeomorph.addRight z).measurableEmbedding f (closedBall (c+z) s)

lemma compact_swap {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [MeasureSpace X] [MeasureSpace Y] [BorelSpace X] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    [IsLocallyFiniteMeasure (volume : Measure X)] [IsLocallyFiniteMeasure (volume : Measure Y)]
    [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure Y)]
    {A : Set X} {B : Set Y} (ha : IsCompact A) (hb : IsCompact B)
    (f : X → Y → ℝ) (hf : Continuous (Function.uncurry f)) :
    (∫ x in A, ∫ y in B, f x y) = ∫ y in B, ∫ x in A, f x y := by
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact hf.continuousOn.integrableOn_compact (ha.prod hb)

lemma enlarge {f : Space → ℝ} (hf : Continuous f) (hp : ∀ x, 0 ≤ f x)
    {s R M : ℝ} (hs : 0 < s) (hr : 0 < R) (h : ∀ c, boxInt s c f ≤ M) (c : Space) :
    boxInt R c f ≤ ((R+s)/s)^3*M := by
  have e : boxInt s 0 (fun _ => boxInt R c f) ≤ boxInt (R+s) c (fun _ => M) := by
    calc
      _ ≤ boxInt s 0 (fun z => boxInt (R+s) c (fun x => f (x+z))) := by
        apply box_mono continuous_const
        · exact continuous_parametric_integral_of_continuous
            (by unfold Function.uncurry; fun_prop) (isCompact_closedBall _ _)
        intro z hz
        rw [box_shift]
        apply box_subset hf hp
        simpa [dist_eq_norm] using add_le_add_right (mem_closedBall.mp hz) R
      _ = boxInt (R+s) c (fun x => boxInt s 0 (fun z => f (x+z))) :=
        compact_swap (isCompact_closedBall _ _) (isCompact_closedBall _ _)
          (fun z x => f (x+z)) (by unfold Function.uncurry; fun_prop)
      _ ≤ _ := by
        refine box_mono (continuous_parametric_integral_of_continuous
          (by unfold Function.uncurry; fun_prop) (isCompact_closedBall _ _)) continuous_const ?_
        intro x _
        simp_rw [add_comm x]
        rw [box_shift, zero_add]
        exact h x
  rw [box_const hs.le, box_const (by positivity)] at e
  field_simp
  linarith

def Controls (f g : Space → ℝ) : Prop :=
  Differentiable ℝ f ∧ Continuous g ∧ (∀ x, 0 ≤ g x) ∧
    ∀ x z, |fderiv ℝ f x z| ≤ ‖z‖*g x

lemma line_bound {f g : Space → ℝ} (h : Controls f g) (x z : Space) :
    |f (x+z)-f x| ≤ ∫ t in Set.Icc (0:ℝ) 1, ‖z‖ * g (x+t • z) := by
  let F := fun t : ℝ => f (x+t • z)
  let G := fun t : ℝ => ‖z‖ * g (x+t • z)
  have hg : Continuous G := by have := h.2.1; unfold G; fun_prop
  have hd (t : ℝ) : HasDerivAt F (fderiv ℝ f (x+t • z) z) t := by
    have e : HasDerivAt (fun s : ℝ => x+s • z) z t := by
      simpa using ((hasDerivAt_id' t).smul_const z).const_add x
    exact (h.1 _).hasFDerivAt.comp_hasDerivAt t e
  have m (t : ℝ) : |deriv F t| ≤ G t := by rw [(hd t).deriv]; exact h.2.2.2 _ _
  have i : IntegrableOn (deriv F) (Set.Icc (0:ℝ) 1) :=
    hg.integrableOn_Icc.mono' (measurable_deriv F).aestronglyMeasurable
      (Eventually.of_forall (fun t => by rw [Real.norm_eq_abs]; exact m t))
  have e : (∫ t in Set.Icc (0:ℝ) 1, deriv F t) = f (x+z)-f x := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => (hd t).differentiableAt.hasDerivAt)
        (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one |>.mpr i)]
    simp [F]
  rw [← e]
  exact abs_integral_le_integral_abs.trans (integral_mono i.abs hg.integrableOn_Icc m)

lemma translation {f g : Space → ℝ} (h : Controls f g) (c z : Space)
    {s : ℝ} (hz : ‖z‖ ≤ s) :
    boxInt s c (fun x => |f (x+z)-f x|) ≤ ‖z‖ * boxInt (2*s) c g := by
  have cf := h.1.continuous
  have cg := h.2.1
  let k := fun (x : Space) (t : ℝ) => ‖z‖*g (x+t • z)
  have ck : Continuous (Function.uncurry k) := by unfold Function.uncurry k; fun_prop
  calc
    _ ≤ boxInt s c (fun x => ∫ t in Set.Icc (0:ℝ) 1, k x t) :=
      box_mono (by fun_prop) (continuous_parametric_integral_of_continuous ck isCompact_Icc)
        (fun x _ => line_bound h x z)
    _ = ∫ t in Set.Icc (0:ℝ) 1, boxInt s c (fun x => k x t) :=
      compact_swap (isCompact_closedBall _ _) isCompact_Icc k ck
    _ ≤ ∫ _ in Set.Icc (0:ℝ) 1, ‖z‖ * boxInt (2*s) c g := by
      have a : Continuous (fun t => boxInt s c (fun x => k x t)) :=
        continuous_parametric_integral_of_continuous
          (by unfold Function.uncurry k; fun_prop) (isCompact_closedBall _ _)
      refine setIntegral_mono_on a.integrableOn_Icc continuous_const.integrableOn_Icc
        measurableSet_Icc ?_
      intro t ht
      unfold k boxInt
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [← boxInt, box_shift]
      apply box_subset cg h.2.2.1
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      linarith [mul_le_of_le_one_left (norm_nonneg z) ht.2]
    _ = _ := by simp [measureReal_def]

def blend (w f : Space → ℝ) (b : ℝ) (x : Space) :=
  boxInt b 0 (fun z => w z*f (x+z)) / boxInt b 0 w

lemma blend_cont {w f : Space → ℝ} (hw : Continuous w) (hf : Continuous f) (b : ℝ) :
    Continuous (blend w f b) :=
  (continuous_parametric_integral_of_continuous
    (f := fun x z => w z * f (x+z)) (by unfold Function.uncurry; fun_prop)
    (isCompact_closedBall 0 b)).div_const _

lemma blend_err {f g w : Space → ℝ} (h : Controls f g)
    (hw : Continuous w) (wp : ∀ z, 0 ≤ w z)
    {s b : ℝ} (hs : b ≤ s) (hb : 0 < boxInt b 0 w) (c : Space) :
    boxInt s c (fun x => |f x - blend w f b x|) ≤ b * boxInt (2*s) c g := by
  have cf := h.1.continuous
  let k := fun (x z : Space) => w z * |f (x+z)-f x|
  have ck : Continuous (Function.uncurry k) := by unfold Function.uncurry k; fun_prop
  apply (mul_le_mul_iff_right₀ hb).mp
  unfold boxInt
  rw [← integral_const_mul]
  calc
    _ ≤ boxInt s c (fun x => boxInt b 0 (k x)) := by
      refine box_mono (continuous_const.mul ((cf.sub (blend_cont hw cf b)).abs))
        (continuous_parametric_integral_of_continuous ck (isCompact_closedBall _ _)) ?_
      intro x _
      change boxInt b 0 w * |f x - blend w f b x| ≤ _
      rw [abs_sub_comm, ← abs_of_pos hb, ← abs_mul]
      unfold blend
      rw [mul_sub, mul_div_cancel₀ _ hb.ne']
      unfold boxInt
      rw [← integral_mul_const, ← integral_sub (box_int (by fun_prop)) (box_int (by fun_prop))]
      refine abs_integral_le_integral_abs.trans (le_of_eq ?_)
      apply integral_congr_ae
      filter_upwards with z
      exact show |w z*f (x+z)-w z*f x| = w z*|f (x+z)-f x| by
        rw [← mul_sub, abs_mul, abs_of_nonneg (wp z)]
    _ = boxInt b 0 (fun z => boxInt s c (fun x => k x z)) :=
      compact_swap (isCompact_closedBall _ _) (isCompact_closedBall _ _) k ck
    _ ≤ boxInt b 0 (fun z => w z * (b * boxInt (2*s) c g)) := by
      refine box_mono (continuous_parametric_integral_of_continuous
        (by unfold Function.uncurry k; fun_prop) (isCompact_closedBall _ _)) (by fun_prop) ?_
      intro z hz
      have nz : ‖z‖ ≤ b := by simpa [mem_closedBall] using hz
      unfold k boxInt
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left ((translation h c z (nz.trans hs)).trans
        (mul_le_mul_of_nonneg_right nz (integral_nonneg h.2.2.1))) (wp z)
    _ = _ := integral_mul_const _ _

/-! ## Finite truncation

The active derivative intervals of the rescaled ramp are disjoint. This keeps the integrated
derivative bound independent of the number of levels.
-/

def ramp (x : ℝ) := Real.smoothTransition ((x^2-1)/3)

lemma ramp_cd : ContDiff ℝ 2 ramp :=
  Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ 2 (fun x : ℝ => (x^2-1)/3))

lemma ramp_unit (x : ℝ) : 0 ≤ ramp x ∧ ramp x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma ramp_low {x : ℝ} (h : |x| ≤ 1) : ramp x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs x, abs_nonneg x])

lemma ramp_high {x : ℝ} (h : 2 ≤ |x|) : ramp x = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs x])

lemma ramp_active {x : ℝ} (h : deriv ramp x ≠ 0) : 1 < |x| ∧ |x| < 2 := by
  constructor
  · by_contra! a
    exact h (IsLocalMin.deriv_eq_zero (Eventually.of_forall
      (fun y => (ramp_low a).le.trans (ramp_unit y).1)))
  · by_contra! a
    exact h (IsLocalMax.deriv_eq_zero (Eventually.of_forall
      (fun y => (ramp_unit y).2.trans (ramp_high a).ge)))

lemma ramp_bound : ∃ L : ℝ, 0 < L ∧ ∀ x, |deriv ramp x| ≤ L := by
  obtain ⟨L,h⟩ := (isCompact_Icc (a := (-2:ℝ)) (b := 2)).exists_bound_of_continuousOn
    (ramp_cd.continuous_deriv (by norm_num)).continuousOn
  refine ⟨max L 1, by positivity, fun x => ?_⟩
  by_cases e : deriv ramp x = 0
  · rw [e, abs_zero]; positivity
  simpa using (h x (abs_le.mp (ramp_active e).2.le)).trans (le_max_left L 1)

def clip (a x : ℝ) := a * ramp (x/a)

lemma clip_bd {a : ℝ} (ha : 0 < a) (x : ℝ) : |clip a x| ≤ |x| := by
  rw [clip, abs_of_nonneg (mul_nonneg ha.le (ramp_unit _).1)]
  rcases le_total |x| a with e|e
  · rw [ramp_low (by rw [abs_div, abs_of_pos ha]; exact (div_le_one ha).mpr e), mul_zero]
    exact abs_nonneg x
  exact (mul_le_of_le_one_right ha.le (ramp_unit _).2).trans e

lemma clip_high {a x : ℝ} (ha : 0 < a) (hx : 2*a ≤ |x|) : clip a x = a := by
  rw [clip, ramp_high (by rw [abs_div, abs_of_pos ha]; exact (le_div_iff₀ ha).mpr hx), mul_one]

lemma clip_ctrl {a : ℝ} (ha : 0 < a) {f g : Space → ℝ} (h : Controls f g) :
    Controls (fun x => clip a (f x)) (fun x => |deriv ramp (f x/a)| * g x) := by
  have d (x : ℝ) : HasDerivAt (clip a) (deriv ramp (x/a)) x := by
    convert (((ramp_cd.differentiable (by norm_num) (x/a)).hasDerivAt.comp x
      ((hasDerivAt_id' x).div_const a)).const_mul a) using 1 <;> try rfl
    field_simp
  have e (x : Space) := (d (f x)).comp_hasFDerivAt x (h.1 x).hasFDerivAt
  refine ⟨fun x => (e x).differentiableAt,
    ((ramp_cd.continuous_deriv (by norm_num)).comp (h.1.continuous.div_const a)).abs.mul h.2.1,
    fun x => mul_nonneg (abs_nonneg _) (h.2.2.1 _), fun x z => ?_⟩
  change |fderiv ℝ (clip a ∘ f) x z| ≤ _
  rw [(e x).fderiv, smul_apply, smul_eq_mul, abs_mul, mul_left_comm ‖z‖]
  exact mul_le_mul_of_nonneg_left (h.2.2.2 _ _) (abs_nonneg _)

def level (a : ℝ) (j : ℕ) := 2^j*a

lemma separated {a : ℝ} (ha : 0 < a) {x : ℝ} {i j : ℕ}
    (hi : deriv ramp (x/level a i) ≠ 0) (hj : deriv ramp (x/level a j) ≠ 0) :
    i ≤ j := by
  have e (k : ℕ) : 0 < level a k := by unfold level; positivity
  have u := (ramp_active hi).1
  have v := (ramp_active hj).2
  rw [abs_div, abs_of_pos (e i), one_lt_div (e i)] at u
  rw [abs_div, abs_of_pos (e j), div_lt_iff₀ (e j)] at v
  by_contra! ne
  have b : level a (j+1) ≤ level a i :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ne) ha.le
  unfold level at *
  rw [pow_succ] at b
  linarith

lemma strip_sum {a L : ℝ} (ha : 0 < a) (hl : ∀ x, |deriv ramp x| ≤ L) (x : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, |deriv ramp (x/level a j)|) ≤ L := by
  by_cases e : ∃ i ∈ Finset.range n, deriv ramp (x/level a i) ≠ 0
  · obtain ⟨i,m,h⟩ := e
    rw [Finset.sum_eq_single_of_mem i m]
    · exact hl _
    intro j _ ne
    rw [abs_eq_zero]
    exact by_contra fun hj => ne (le_antisymm (separated ha hj h) (separated ha h hj))
  push Not at e
  rw [Finset.sum_eq_zero (fun i m => by rw [e i m, abs_zero])]
  exact (abs_nonneg _).trans (hl 0)

lemma point_trunc {a : ℝ} (ha : 0 < a) (x : ℝ) (m : ℕ → ℝ)
    (hm : ∀ j, m j ≤ level a j/2) (n : ℕ) :
    min (x^2) (4*level a n^2) ≤ 4*a^2 +
      32*∑ j ∈ Finset.range n, level a j * |clip (level a j) x - m j| := by
  have hp (i : ℕ) : 0 < level a i := by unfold level; positivity
  induction n with
  | zero => simp [level]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rcases le_total |x| (2*level a n) with e|e
    · rw [min_eq_left (by nlinarith [sq_abs x,abs_nonneg x])] at ih
      exact (min_le_left _ _).trans (by
        linarith [mul_nonneg (hp n).le (abs_nonneg (clip (level a n) x - m n))])
    rw [clip_high (hp n) e]
    have k : level a n/2 ≤ |level a n-m n| := by linarith [hm n, le_abs_self (level a n-m n)]
    have r : level a (n+1) = 2*level a n := by unfold level; rw [pow_succ]; ring
    apply (min_le_right _ _).trans
    rw [r]
    have p : 0 ≤ min (x^2) (4*level a n^2) := by positivity
    linarith [mul_le_mul_of_nonneg_left k (hp n).le]

lemma improve {f g : Space → ℝ} (h : Controls f g) {J L s : ℝ}
    (hj : 0 < J) (hs : 0 < s) (hl : ∀ x, |deriv ramp x| ≤ L)
    (h1 : ∀ b, 0 < b → b ≤ s → ∀ c, boxInt b c (fun x => |f x|) ≤ J*b^2)
    (c : Space) :
    boxInt s c (fun x => f x^2) ≤ 128*J^2*s + 64*J*L*boxInt (2*s) c g := by
  let a := 2*J/s
  let b := fun j : ℕ => s/2^j
  let u := fun j x => clip (level a j) (f x)
  let v := fun j x => |deriv ramp (f x/level a j)| * g x
  let m := fun j => blend (fun _ => 1) (u j) (b j)
  let w := fun j x => level a j * |u j x - m j x|
  have ha : 0 < a := by unfold a; positivity
  have hp (j : ℕ) : 0 < level a j := by unfold level; positivity
  have bp (j : ℕ) : 0 < b j := by unfold b; positivity
  have bs (j : ℕ) : b j ≤ s := div_le_self hs.le (one_le_pow₀ (by norm_num))
  have ab (j : ℕ) : level a j * b j = 2*J := by unfold level b a; field_simp
  have vc (j) : Controls (u j) (v j) := clip_ctrl (hp j) h
  have mc (j) : Continuous (m j) := blend_cont continuous_const (vc j).1.continuous _
  have wc (j) : Continuous (w j) :=
    continuous_const.mul (((vc j).1.continuous.sub (mc j)).abs)
  have vb (j) : 0 < boxInt (b j) 0 (fun _ => 1) := by
    rw [box_const (bp j).le]; have := bp j; positivity
  have mb (x : Space) (j) : m j x ≤ level a j / 2 := by
    apply (div_le_iff₀ (vb j)).mpr
    have q : boxInt (b j) 0 (fun z => 1*u j (x+z)) ≤
        boxInt (b j) 0 (fun z => |f (z+x)|) := by
      have cu := (vc j).1.continuous
      have cf := h.1.continuous
      refine box_mono (by fun_prop) (by fun_prop) (fun z _ => ?_)
      rw [one_mul, add_comm z x]
      exact (le_abs_self _).trans (clip_bd (hp j) _)
    rw [box_shift (b j) 0 x (fun y => |f y|), zero_add] at q
    refine (q.trans (h1 _ (bp j) (bs j) x)).trans ?_
    rw [box_const (bp j).le]
    linarith [congrArg (fun y => y*b j^2) (ab j), mul_pos hj (pow_pos (bp j) 2)]
  have step (j) : boxInt s c (w j) ≤ 2*J*boxInt (2*s) c (v j) := by
    have r := blend_err (vc j) continuous_const (fun _ => zero_le_one) (bs j) (vb j) c
    unfold w boxInt
    rw [integral_const_mul, ← ab j, mul_assoc]
    exact mul_le_mul_of_nonneg_left r (hp j).le
  obtain ⟨M,hM⟩ := (isCompact_closedBall c s).exists_bound_of_continuousOn h.1.continuous.continuousOn
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (M/a) (by norm_num : (1:ℝ)<2)
  have sumw : Continuous (fun x => ∑ j ∈ Finset.range n, w j x) :=
    continuous_finsetSum _ (fun j _ => wc j)
  have sumv : Continuous (fun x => ∑ j ∈ Finset.range n, v j x) :=
    continuous_finsetSum _ (fun j _ => (vc j).2.1)
  have ub : boxInt (2*s) c (fun x => ∑ j ∈ Finset.range n, v j x) ≤
      L * boxInt (2*s) c g := by
    unfold boxInt
    rw [← integral_const_mul]
    refine box_mono sumv (continuous_const.mul h.2.1) ?_
    intro x _
    unfold v
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (strip_sum ha hl _ _) (h.2.2.1 x)
  have bd : boxInt s c (fun x => ∑ j ∈ Finset.range n, w j x) ≤
      2*J*(L*boxInt (2*s) c g) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ub (by positivity))
    unfold boxInt
    rw [integral_finsetSum _ (fun j _ => box_int (wc j)),
      integral_finsetSum _ (fun j _ => box_int (vc j).2.1), Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => step j
  have top : boxInt s c (fun x => f x^2) ≤
      boxInt s c (fun x => 4*a^2 + 32*∑ j ∈ Finset.range n, w j x) := by
    refine box_mono (h.1.continuous.pow _) (continuous_const.add (continuous_const.mul sumw)) ?_
    intro x hx
    have e := point_trunc ha (f x) (fun j => m j x) (mb x) n
    have d : |f x| ≤ level a n := (hM x hx |>.trans ((div_lt_iff₀ ha).mp hn).le)
    rw [min_eq_left (by nlinarith [sq_abs (f x),abs_nonneg (f x)])] at e
    exact e
  refine top.trans ?_
  unfold boxInt
  have hsw : Continuous (fun x => 32*∑ j ∈ Finset.range n, w j x) := continuous_const.mul sumw
  rw [integral_add (box_int continuous_const) (box_int hsw),
    integral_const_mul 32, ← boxInt, box_const hs.le]
  have q : 8*s^3*(4*a^2) = 128*J^2*s := by unfold a; field_simp; ring
  rw [q]
  unfold boxInt at bd
  linarith only [bd]

/-! ## Induction on the radius

Good controls all smaller cubes at once. The improved bound leaves enough room to double the
radius.
-/

def Good (l r h R : ℝ) (f : ScalarField) :=
  ∀ t ∈ Set.Icc l r, ∀ s, 0 < s → s ≤ R → ∀ c,
    boxInt s c (fun x => f (t,x)^2) ≤ h*s

def LocalControl (l r h J P : ℝ) (f : ScalarField) :=
  ∀ R, 0 < R → R ≤ Real.sqrt h → Good l r h R f →
    ∀ t ∈ Set.Icc l r, ∃ g : Space → ℝ, Controls (fun x => f (t,x)) g ∧
      ∀ s, 0 < s → s ≤ R → ∀ c,
        boxInt s c (fun x => |f (t,x)|) ≤ J*h*s^2 ∧ boxInt (2*s) c g ≤ P*h*s

lemma improved_good {l r h J P L R : ℝ} {f : ScalarField}
    (hj : 0 < J) (hl : ∀ x, |deriv ramp x| ≤ L)
    (ctrl : LocalControl l r h J P f) (hh : 0 < h)
    (hr : 0 < R) (hb : R ≤ Real.sqrt h) (good : Good l r h R f) :
    Good l r ((128*J^2+64*J*L*P)*h^2) R f := by
  intro t ht s hs e c
  obtain ⟨g,hg,q⟩ := ctrl R hr hb good t ht
  have lp := (abs_nonneg _).trans (hl 0)
  have j := improve hg (mul_pos hj hh) hs hl (fun b p le y => (q b p (le.trans e) y).1) c
  linarith only [j, mul_le_mul_of_nonneg_left (q s hs e c).2
    (show 0 ≤ 64*(J*h)*L by positivity)]

lemma start_good {l r h M : ℝ} {f : ScalarField} (hm : 0 < M) (hh : 0 < h)
    (hf : ∀ t ∈ Set.Icc l r, Continuous (fun x => f (t,x)))
    (bd : ∀ t ∈ Set.Icc l r, ∀ x, |f (t,x)| ≤ M) :
    ∃ R, 0 < R ∧ R ≤ Real.sqrt h ∧ Good l r h R f := by
  refine ⟨min (Real.sqrt h) (Real.sqrt (h/(8*M^2))), by positivity, min_le_left _ _, ?_⟩
  intro t ht s hs le c
  have b := pow_le_pow_left₀ hs.le (le.trans (min_le_right _ _)) 2
  rw [Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)] at b
  apply le_trans (b := boxInt s c (fun _ => M^2))
  · refine box_mono ((hf t ht).pow _) continuous_const (fun x _ => ?_)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (bd t ht x) 2
  rw [box_const hs.le]
  linarith only [mul_le_mul_of_nonneg_right b hs.le]

lemma all_good {l r h K : ℝ} {f : ScalarField} (hh : 0 < h)
    (small : 27*K*h ≤ 1)
    (hf : ∀ t ∈ Set.Icc l r, Continuous (fun x => f (t,x)))
    (init : ∃ R, 0 < R ∧ R ≤ Real.sqrt h ∧ Good l r h R f)
    (step : ∀ R, 0 < R → R ≤ Real.sqrt h → Good l r h R f → Good l r (K*h^2) R f) :
    Good l r (K*h^2) (Real.sqrt h) f := by
  obtain ⟨R,hp,hb,hg⟩ := init
  have sq := Real.sqrt_pos.mpr hh
  have ind (n : ℕ) : Good l r h (min (2^n*R) (Real.sqrt h)) f := by
    induction n with
    | zero => simpa [min_eq_left hb] using hg
    | succ n ih =>
      let S := min (2^n*R) (Real.sqrt h)
      have sp : 0 < S := by unfold S; positivity
      intro t ht s hs hle c
      by_cases e : s ≤ S
      · exact ih t ht s hs e c
      have e' : S = 2^n*R := min_eq_left (by
        by_contra! u
        exact e (le_min ((hle.trans (min_le_right _ _)).trans u.le) (hle.trans (min_le_right _ _))))
      have ub : s ≤ 2*S := by rw [pow_succ] at hle; rw [e']; linarith [hle.trans (min_le_left _ _)]
      have a := step S sp (min_le_right _ _) ih t ht S sp le_rfl
      have b := enlarge ((hf t ht).pow 2) (fun x => sq_nonneg _) sp hs a c
      have p : 0 ≤ K*h^2*S := (integral_nonneg (fun x => sq_nonneg _)).trans (a c)
      have d : ((s+S)/S)^3 ≤ 3^3 :=
        pow_le_pow_left₀ (by positivity) ((div_le_iff₀ sp).mpr (by linarith)) 3
      refine b.trans ((mul_le_mul_of_nonneg_right d p).trans ?_)
      linarith only [mul_le_mul_of_nonneg_right small (mul_pos hh sp).le,
        mul_le_mul_of_nonneg_left (le_of_not_ge e) hh.le]
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (Real.sqrt h/R) (by norm_num : (1:ℝ)<2)
  have d := ind n
  rw [min_eq_right ((div_lt_iff₀ hp).mp hn).le] at d
  exact step _ sq le_rfl d

lemma from_good {l r h K W : ℝ} {f : ScalarField} (hh : 0 < h) (he : h ≤ 1/4)
    (hk : 0 < K) (hw : 0 < W) (g : Good l r (K*h^2) (Real.sqrt h) f)
    {t : ℝ} (ht : t ∈ Set.Icc l r) (hf : Continuous (fun x => f (t,x)))
    {w : Space → ℝ} (cw : Continuous w) (bw : ∀ x, w x ≤ W) :
    (∫ x in cell, f (t,x)^2 * w x) ≤ 8*W*K*h := by
  have p := Real.sqrt_pos.mpr hh
  have a := enlarge (hf.pow 2) (fun x => sq_nonneg _) p zero_lt_one
    (g t ht _ p le_rfl) 0
  have e : (1+Real.sqrt h)^3 ≤ 2^3 := pow_le_pow_left₀ (by positivity)
    (by linarith [Real.sqrt_le_iff.mpr (show (0:ℝ) ≤ 1 ∧ h ≤ 1^2 by constructor <;> linarith)]) _
  have b : boxInt 1 0 (fun x => f (t,x)^2) ≤ 8*K*h := by
    apply a.trans
    rw [div_pow]
    field_simp
    nlinarith [Real.sq_sqrt hh.le, mul_le_mul_of_nonneg_right e hh.le]
  have sub : cell ⊆ closedBall (0:Space) 1 := by
    intro x hx
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => by rw [Real.norm_eq_abs, abs_of_nonneg (hx i).1]; exact (hx i).2.le
  refine le_trans (b := ∫ x in cell, f (t,x)^2 * W)
    (integral_mono (cell_int ((hf.pow 2).mul cw)) (cell_int ((hf.pow 2).mul continuous_const))
      (fun x => mul_le_mul_of_nonneg_left (bw x) (sq_nonneg _))) ?_
  rw [integral_mul_const]
  have d := setIntegral_mono_set (box_int (hf.pow 2))
    (Eventually.of_forall (fun x => sq_nonneg _)) (Eventually.of_forall sub)
  exact (mul_le_mul_of_nonneg_right (d.trans b) hw.le).trans (by apply le_of_eq; ring)

/-! ## Test functions and integration by parts

Both the cutoff and its first derivatives vanish on the faces. A single divergence identity moves
two derivatives onto the cutoff.
-/

def sd (i : Fin 3) (f : Space → ℝ) (x : Space) := fderiv ℝ f x (Pi.single i 1)

lemma sd_cd {f : Space → ℝ} (h : ContDiff ℝ 2 f) (i : Fin 3) :
    ContDiff ℝ 1 (sd i f) :=
  (h.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).clm_apply contDiff_const

lemma sd_cont {f : Space → ℝ} (h : ContDiff ℝ 1 f) (i : Fin 3) :
    Continuous (sd i f) :=
  (h.continuous_fderiv (by norm_num)).clm_apply continuous_const

lemma sd_mul {f g : Space → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 3) (x : Space) : sd i (fun y => f y*g y) x = sd i f x*g x + f x*sd i g x := by
  simp [sd, fderiv_fun_mul (hf x) (hg x)]
  ring

def cutBase (x : Space) := ∏ i : Fin 3, (1-ramp (2*x i))

lemma cut_cd : ContDiff ℝ 2 cutBase := by
  have hr := ramp_cd
  unfold cutBase
  simp only [Fin.prod_univ_three]
  fun_prop

lemma cut_unit (x : Space) : 0 ≤ cutBase x ∧ cutBase x ≤ 1 := by
  have e (i : Fin 3) : 0 ≤ 1-ramp (2*x i) := sub_nonneg.mpr (ramp_unit _).2
  exact ⟨Finset.prod_nonneg (fun i _ => e i), Finset.prod_le_one₀ (fun i _ => e i)
    (fun i _ => sub_le_self _ (ramp_unit _).1)⟩

def rescale (c : Space) (s : ℝ) (x : Space) := s⁻¹ • (x-c)
def cutoff (c : Space) (s : ℝ) := cutBase ∘ rescale c s

lemma rescale_cd (c : Space) (s : ℝ) : ContDiff ℝ 2 (rescale c s) := by
  unfold rescale; fun_prop

lemma sd_rescale {f : Space → ℝ} (hf : Differentiable ℝ f) (c : Space) (s : ℝ)
    (i : Fin 3) (x : Space) :
    sd i (f ∘ rescale c s) x = s⁻¹ * sd i f (rescale c s x) := by
  unfold sd
  rw [fderiv_comp _ (hf _) ((rescale_cd c s).differentiable (by norm_num) _)]
  have e : fderiv ℝ (rescale c s) x (Pi.single i 1) = s⁻¹ • (Pi.single i 1 : Space) := by
    unfold rescale
    rw [fderiv_fun_const_smul (by fun_prop : DifferentiableAt ℝ (fun y : Space => y-c) x),
      fderiv_sub_const]
    simp
  rw [ContinuousLinearMap.comp_apply,e,map_smul,smul_eq_mul]

structure TestFn (c : Space) (s L : ℝ) (w : Space → ℝ) : Prop where
  cd : ContDiff ℝ 2 w
  unit : ∀ x, 0 ≤ w x ∧ w x ≤ 1
  core : ∀ x ∈ closedBall c (s/2), w x = 1
  edge : ∀ i : Fin 3, ∀ x, |x i-c i| = s → w x = 0
  grad : ∀ x ∈ closedBall c s, ∀ i, |sd i w x| ≤ L/s
  hess : ∀ x ∈ closedBall c s, ∀ i, |sd i (sd i w) x| ≤ L/s^2

lemma cutoff_exists : ∃ L : ℝ, 0 < L ∧ ∀ c s, 0 < s → TestFn c s L (cutoff c s) := by
  let g := fun x => ∑ i : Fin 3, (|sd i cutBase x|+|sd i (sd i cutBase) x|)
  have cg : Continuous g := continuous_finsetSum _ fun i _ =>
    (sd_cd cut_cd i).continuous.abs.add (sd_cont (sd_cd cut_cd i) i).abs
  obtain ⟨L,hL⟩ := (isCompact_closedBall (0:Space) 1).exists_bound_of_continuousOn cg.continuousOn
  refine ⟨max L 1, by positivity, fun c s hs => ?_⟩
  have bd (x : Space) (hx : x ∈ closedBall c s) (i : Fin 3) :
      |sd i cutBase (rescale c s x)| + |sd i (sd i cutBase) (rescale c s x)| ≤ max L 1 := by
    have h : rescale c s x ∈ closedBall (0:Space) 1 := by
      rw [mem_closedBall, dist_zero_right, rescale, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hs, inv_mul_le_iff₀ hs, mul_one, ← dist_eq_norm]
      exact hx
    exact (Finset.single_le_sum (f := fun j => |sd j cutBase (rescale c s x)| +
      |sd j (sd j cutBase) (rescale c s x)|) (fun j _ => by positivity) (Finset.mem_univ i)).trans
        ((le_abs_self _).trans ((hL _ h).trans (le_max_left L 1)))
  have d := cut_cd.differentiable (by norm_num)
  refine ⟨cut_cd.comp (rescale_cd _ _), fun x => cut_unit _, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [cutoff, Function.comp_apply, cutBase]
    apply Finset.prod_eq_one
    intro i _
    have b := (pi_norm_le_iff_of_nonneg (x := x-c) (by positivity : 0 ≤ s/2)).mp
      (by rw [← dist_eq_norm]; exact hx) i
    change 1-ramp (2*(s⁻¹ • (x-c)) i) = 1
    rw [ramp_low, sub_zero]
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hs, abs_of_pos (by norm_num : (0:ℝ)<2)]
    rw [Real.norm_eq_abs] at b
    field_simp
    linarith
  · intro i x hx
    simp only [cutoff, Function.comp_apply, cutBase]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    change 1-ramp (2*(s⁻¹ • (x-c)) i) = 0
    rw [ramp_high, sub_self]
    simp [abs_mul, abs_inv, abs_of_pos hs, hx, hs.ne']
  · intro x hx i
    rw [cutoff, sd_rescale d, abs_mul, abs_inv, abs_of_pos hs, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ((le_add_of_nonneg_right (abs_nonneg _)).trans (bd x hx i)) hs.le
  · intro x hx i
    have e : sd i (cutoff c s) = fun y => s⁻¹ • (sd i cutBase ∘ rescale c s) y :=
      funext (sd_rescale d c s i)
    have a := (sd_cd cut_cd i).differentiable (by norm_num)
    have u : sd i (sd i (cutoff c s)) x = s⁻¹ * sd i (sd i cutBase ∘ rescale c s) x := by
      rw [e,sd, fderiv_fun_const_smul (a.comp ((rescale_cd c s).differentiable (by norm_num)) x)]
      rfl
    rw [u, sd_rescale a, abs_mul, abs_mul, abs_inv, abs_of_pos hs, ← mul_assoc, ← sq, inv_pow,
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ((le_add_of_nonneg_left (abs_nonneg _)).trans (bd x hx i))
      (sq_nonneg _)

lemma box_icc {s : ℝ} (hs : 0 < s) (c : Space) :
    closedBall c s = Set.Icc (fun i => c i-s) (fun i => c i+s) := by
  ext x
  rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hs.le]
  simp only [Real.norm_eq_abs, Pi.sub_apply, abs_le, Set.mem_Icc, Pi.le_def]
  constructor
  · intro h
    exact ⟨fun i => by linarith [(h i).1], fun i => by linarith [(h i).2]⟩
  rintro ⟨h,k⟩ i
  constructor <;> linarith [h i,k i]

def sdiv (F : Fin 3 → Space → ℝ) (x : Space) := ∑ i, sd i (F i) x

lemma box_div {F : Fin 3 → Space → ℝ} {s : ℝ} {c : Space} (hs : 0 < s)
    (hf : ∀ i, ContDiff ℝ 1 (F i)) (e : ∀ i x, |x i - c i| = s → F i x = 0) :
    boxInt s c (sdiv F) = 0 := by
  let a := fun i => c i-s
  let b := fun i => c i+s
  have v : Continuous (sdiv F) :=
    continuous_finsetSum _ fun i _ => sd_cont (hf i) _
  rw [boxInt, box_icc hs]
  refine (integral_divergence_of_hasFDerivAt_off_countable' (n := 2) a b
    (fun i => by unfold a b; linarith) F (fun i => fderiv ℝ (F i)) ∅ Set.countable_empty
    (fun i => (hf i).continuous.continuousOn)
    (fun x _ i => ((hf i).differentiable (by norm_num) x).hasFDerivAt)
    (v.continuousOn.integrableOn_compact isCompact_Icc)).trans ?_
  apply Finset.sum_eq_zero
  intro i _
  apply sub_eq_zero.mpr
  apply integral_congr_ae
  filter_upwards with x
  rw [e i _ (by simp [b,hs.le]), e i _ (by simp [a,hs.le])]

def wLap (w : Space → ℝ) (x : Space) := ∑ i, sd i (sd i w) x
def cross (w f : Space → ℝ) (x : Space) := ∑ i, sd i w x * sd i f x

lemma TestFn.parts {s L : ℝ} {c : Space} {w : Space → ℝ} (hw : TestFn c s L w)
    (hs : 0 < s) {f g : Space → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (a : ℝ) :
    boxInt s c (fun x => w x * sdiv (fun i y => g y * sd i f y) x -
      (f x-a)*(g x*wLap w x + cross w g x)) = 0 := by
  let F := fun (i : Fin 3) (x : Space) => w x * (g x*sd i f x) -
    (f x-a)*(g x * sd i w x)
  have h1 := hw.cd.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  have h2 := hf.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  have d (i) : ContDiff ℝ 1 (F i) := (h1.mul (hg.mul (sd_cd hf i))).sub
    ((h2.sub contDiff_const).mul (hg.mul (sd_cd hw.cd i)))
  have edge (i) (x : Space) (h : |x i-c i| = s) : F i x = 0 := by
    have e := hw.edge i x h
    have m : IsLocalMin w x := Eventually.of_forall fun z => e.le.trans (hw.unit z).1
    simp [F, e, sd, m.fderiv_eq_zero]
  refine Eq.trans (congrArg (boxInt s c) (funext fun x => ?_)) (box_div hs d edge)
  unfold sdiv wLap cross
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have df := (hf.differentiable (by norm_num)).sub (differentiable_const a)
  have dg := hg.differentiable (by norm_num)
  have dw := h1.differentiable (by norm_num)
  have di := (sd_cd hw.cd i).differentiable (by norm_num)
  have dj := (sd_cd hf i).differentiable (by norm_num)
  have sub (u v : Space → ℝ) (du : Differentiable ℝ u) (dv : Differentiable ℝ v) :
      sd i (fun z => u z-v z) x = sd i u x - sd i v x := by
    simp [sd, fderiv_fun_sub (du x) (dv x)]
  have subc : sd i (fun z => f z-a) x = sd i f x := by simp [sd, fderiv_sub_const]
  unfold F
  rw [sub (fun x => w x * (g x*sd i f x)) (fun x => (f x-a)*(g x * sd i w x)) (dw.mul (dg.mul dj)) (df.mul (dg.mul di)), sd_mul dw
    (show Differentiable ℝ (fun y => g y * sd i f y) from dg.mul dj),
    sd_mul (show Differentiable ℝ (fun y => f y - a) from df)
      (show Differentiable ℝ (fun y => g y * sd i w y) from dg.mul di),
    subc, sd_mul dg di]
  ring

/-! ## Local equations and estimates

Q controls the density and squared gradient. The proxy h/s² + v² has integral at most 9hs on a
good cube.
-/

def spatialOp (b f : ScalarField) (t : ℝ) :=
  sdiv (fun i x => b (t,x) * sd i (fun y => f (t,y)) x)

structure LocalSystem (l r h M : ℝ) (v Q W N B F Z : ScalarField)
    (A C : ℝ → ℝ) : Prop where
  large : 1 ≤ M
  small : 0 < h
  cap : h ≤ 1
  room : Real.sqrt h ≤ (r-l)/2
  derivF : ∀ t ∈ Set.Icc l r, ∀ x, ContDiffAt ℝ 1 F (t,x)
  derivZ : ∀ t ∈ Set.Icc l r, ∀ x, ContDiffAt ℝ 1 Z (t,x)
  regular : ∀ t ∈ Set.Icc l r, ContDiff ℝ 2 (fun x => W (t,x)) ∧
    ContDiff ℝ 2 (fun x => N (t,x)) ∧ ContDiff ℝ 1 (fun x => B (t,x))
  cont : ∀ t ∈ Set.Icc l r, Continuous (fun x => Q (t,x))
  ctrl : ∀ t ∈ Set.Icc l r, Controls (fun x => v (t,x)) (fun x => M*Q (t,x))
  amin : ∀ t ∈ Set.Icc l r, 1 ≤ M * A t
  pos : ∀ t ∈ Set.Icc l r, ∀ x, 0 ≤ Q (t,x)
  closeW : ∀ t ∈ Set.Icc l r, ∀ x, |W (t,x) - C t| ≤ M*h
  closeN : ∀ t ∈ Set.Icc l r, ∀ x, |N (t,x) - 1| ≤ M*h
  boundB : ∀ t ∈ Set.Icc l r, ∀ x, |B (t,x)| ≤ M
  gradB : ∀ t ∈ Set.Icc l r, ∀ x i, |sd i (fun y => B (t,y)) x|^2 ≤ M*Q (t,x)
  spatial : ∀ t ∈ Set.Icc l r, ∀ x,
    Q (t,x) + 2*wLap (fun y => W (t,y)) x ≤ M*(1+v (t,x)^2)
  temporal : ∀ t ∈ Set.Icc l r, ∀ x,
    |coordD none F (t,x) - spatialOp B N t x/3| ≤ M*(1+v (t,x)^2+Q (t,x))
  sizeZ : ∀ t ∈ Set.Icc l r, ∀ x, |Z (t,x)| ≤ M*h
  diffZ : ∀ t ∈ Set.Icc l r, ∀ x,
    |coordD none Z (t,x)-F (t,x)| ≤ M*h*(1+|v (t,x)|)
  diffF : ∀ t ∈ Set.Icc l r, ∀ x,
    |F (t,x)-A t*v (t,x)| ≤ M*h*(1+|v (t,x)|)

structure RadiusOK (h s : ℝ) : Prop where
  pos : 0 < s
  sq : s^2 ≤ h
  one : h ≤ 1

lemma RadiusOK.le {h s : ℝ} (e : RadiusOK h s) : s ≤ 1 := by nlinarith [e.sq,e.one]
lemma RadiusOK.div {h s : ℝ} (e : RadiusOK h s) : 1 ≤ h/s^2 := by
  rw [le_div_iff₀ (pow_pos e.pos _),one_mul]; exact e.sq

lemma proxy_bound {h s : ℝ} (e : RadiusOK h s) (v : ℝ) :
    h*(1+|v|) ≤ 3*s*(h/s^2+v^2) := by
  have p := e.pos
  have a : 0 ≤ h := (sq_nonneg s).trans e.sq
  have b : h*s ≤ h := mul_le_of_le_one_right a e.le
  field_simp
  nlinarith [sq_abs v, mul_nonneg a (sq_nonneg (s*|v|-1)),
    mul_le_of_le_one_left (sq_nonneg (s*v)) e.one, mul_nonneg a (sq_nonneg (s*v)),
    congrArg (fun z => h*s^2*z) (sq_abs v)]

lemma proxy_int {h s : ℝ} {f : Space → ℝ} {c : Space} (hf : Continuous f)
    (p : 0 < s) (b : boxInt s c (fun x => f x^2) ≤ h*s) :
    boxInt s c (fun x => h/s^2+f x^2) ≤ 9*h*s := by
  unfold boxInt
  rw [integral_add (box_int continuous_const)
    (box_int (show Continuous (fun x => f x^2) from hf.pow 2)), ← boxInt, box_const p.le]
  have a : 8*s^3*(h/s^2) = 8*h*s := by field_simp
  rw [a]
  unfold boxInt at b
  linarith

lemma TestFn.lap_bd {w : Space → ℝ} {s L : ℝ} {c : Space} (hw : TestFn c s L w)
    {x : Space} (hx : x ∈ closedBall c s) : |wLap w x| ≤ 3*(L/s^2) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hw.hess x hx i)

lemma TestFn.lap_cont {w : Space → ℝ} {s L : ℝ} {c : Space} (hw : TestFn c s L w) :
    Continuous (wLap w) := continuous_finsetSum _ fun i _ => sd_cont (sd_cd hw.cd i) i

lemma TestFn.mass {w : Space → ℝ} {s L : ℝ} {c : Space} (hw : TestFn c s L w)
    (hs : 0 < s) : s^3 ≤ boxInt s c w := by
  have e : boxInt (s/2) c (fun _ => 1) = s^3 := by rw [box_const (by positivity)]; ring
  rw [← e]
  exact (box_mono continuous_const hw.cd.continuous (fun x hx => (hw.core _ hx).ge)).trans
    (box_subset hw.cd.continuous (fun x => (hw.unit x).1) (by rw [dist_self]; linarith))

def energyK (M L : ℝ) := 125 * ((M+6*M*L)*9)

namespace LocalSystem
variable {l r h M t L s : ℝ} {v Q W N B F Z : ScalarField} {A C : ℝ → ℝ}
  (u : LocalSystem l r h M v Q W N B F Z A C)
include u

lemma half_charge (ht : t ∈ Set.Icc l r) (e : RadiusOK h s) (lp : 0 < L)
    {c : Space} {w : Space → ℝ} (hw : TestFn c s L w)
    (good : boxInt s c (fun x => v (t,x)^2) ≤ h*s) :
    boxInt (s/2) c (fun x => Q (t,x)) ≤ ((M+6*M*L)*9)*h*s := by
  have hs := e.pos
  have mh : 0 < M := lt_of_lt_of_le zero_lt_one u.large
  have hh := u.small
  obtain ⟨hf,_,_⟩ := u.regular t ht
  have cv := (u.ctrl t ht).1.continuous
  let X := fun x => h/s^2+v (t,x)^2
  have cx : Continuous X := continuous_const.add (cv.pow 2)
  let R := fun x => w x*wLap (fun y => W (t,y)) x - (W (t,x)-C t)*wLap w x
  have cq := u.cont t ht
  have cr : Continuous R := (hw.cd.continuous.mul (continuous_finsetSum _ fun i _ =>
    sd_cont (sd_cd hf i) i)).sub ((hf.continuous.sub continuous_const).mul hw.lap_cont)
  have ri : boxInt s c R = 0 := by
    have a := hw.parts hs hf (g := fun _ => 1) contDiff_const (C t)
    simpa only [R, sdiv, wLap, cross, one_mul, show ∀ i x, sd i (fun _ => 1) x = 0
      from fun i x => by simp [sd], mul_zero, Finset.sum_const_zero, add_zero] using a
  let Y := fun x => w x*Q (t,x)
  have cy : Continuous Y := hw.cd.continuous.mul cq
  have k : boxInt s c (fun x => Y x + 2*R x) ≤
      boxInt s c (fun x => (M+6*M*L)*X x) := by
    apply box_mono (cy.add (continuous_const.mul cr)) (continuous_const.mul cx)
    intro x hx
    have a := (mul_le_mul_of_nonneg_left (u.spatial t ht x) (hw.unit x).1).trans
      (mul_le_of_le_one_left (by positivity) (hw.unit x).2)
    have d : |(W (t,x)-C t)*wLap w x| ≤ M*h*(3*(L/s^2)) := by
      rw [abs_mul]
      exact mul_le_mul (u.closeW t ht x) (hw.lap_bd hx) (abs_nonneg _) (by positivity)
    have j : M*h*(3*(L/s^2)) = 3*M*L*(h/s^2) := by ring
    rw [j] at d
    simp only [Pi.add_apply, Pi.mul_apply, R, X, Y]
    linarith only [a, (abs_le.mp d).1, mul_le_mul_of_nonneg_left e.div mh.le,
      show 0 ≤ M*L*v (t,x)^2 by positivity]
  have b : boxInt s c Y ≤ ((M+6*M*L)*9)*h*s := by
    unfold boxInt at k ri
    have c2 : Continuous (fun x => 2*R x) := continuous_const.mul cr
    rw [integral_add (box_int cy) (box_int c2), integral_const_mul, integral_const_mul,
      ri, mul_zero, add_zero] at k
    exact k.trans ((mul_le_mul_of_nonneg_left (proxy_int cv hs good)
      (by positivity : 0 ≤ M+6*M*L)).trans (by apply le_of_eq; ring))
  have d := box_subset (s := s/2) (r := s) (c := c) (y := c) cy
    (fun x => mul_nonneg (hw.unit x).1 (u.pos t ht x)) (by rw [dist_self]; linarith)
  refine le_trans (box_mono cq cy ?_) (d.trans b)
  intro x hx
  unfold Y
  rw [hw.core _ hx, one_mul]

lemma charge (ht : t ∈ Set.Icc l r) (e : RadiusOK h s) (lp : 0 < L)
    (cuts : ∀ c s, 0 < s → TestFn c s L (cutoff c s))
    (good : ∀ c, boxInt s c (fun x => v (t,x)^2) ≤ h*s) (c : Space) :
    boxInt (2*s) c (fun x => Q (t,x)) ≤ energyK M L*h*s := by
  have hs := e.pos
  have d := enlarge (u.cont t ht) (u.pos t ht) (half_pos hs) (show 0 < 2*s by positivity)
    (fun y => u.half_charge ht e lp (cuts y s hs) (good y)) c
  rw [show (2*s+s/2)/(s/2) = 5 by field_simp; ring] at d
  unfold energyK
  linarith

end LocalSystem
def testInt (s : ℝ) (c : Space) (w : Space → ℝ) (f : ScalarField) (t : ℝ) :=
  boxInt s c (fun x => w x*f (t,x))

lemma test_der {s L t : ℝ} {c : Space} {w : Space → ℝ} (hw : TestFn c s L w)
    {f : ScalarField} (hf : ∀ x, ContDiffAt ℝ 1 f (t,x)) :
    HasDerivAt (testInt s c w f) (testInt s c w (coordD none f) t) t := by
  have d := hw.cd.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  have j : ContDiff ℝ 1 (fun p : Event => w p.2) := d.comp contDiff_snd
  have h := time_compact (isCompact_closedBall c s) (F := fun p => w p.2*f p)
    (t := t) (fun x => j.contDiffAt.mul (hf x))
  have e (x : Space) : Jet (t,x) none (fun p => w p.2) 0 := by
    refine ⟨j.differentiable (by norm_num) _, ?_⟩
    unfold coordD
    have k := ((d.differentiable (by norm_num) x).hasFDerivAt.comp (t,x)
      (hasFDerivAt_snd (𝕜 := ℝ)))
    change fderiv ℝ (w ∘ Prod.snd) (t,x) _ = _
    rw [k.fderiv]
    simp [axisVector]
  have p (x : Space) : coordD none (fun p => w p.2*f p) (t,x) = w x*coordD none f (t,x) := by
    have a : Jet (t,x) none f (coordD none f (t,x)) :=
      ⟨(hf x).differentiableAt (by norm_num), rfl⟩
    rw [((e x).mul a).2, zero_mul, zero_add]
  simp only [p] at h
  exact h

lemma test_cont {f : ScalarField} {t : ℝ} (hf : ∀ x, ContDiffAt ℝ 1 f (t,x)) :
    Continuous (fun x => coordD none f (t,x)) :=
  slice_cont (F := coordD none f) (fun x => (coord_cd (m := 0)
    (by simpa using hf x) none).continuousAt)

lemma abs_box {f g : Space → ℝ} {c : Space} {s : ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ closedBall c s, |f x| ≤ g x) :
    |boxInt s c f| ≤ boxInt s c g :=
  abs_integral_le_integral_abs.trans (box_mono hf.abs hg h)

lemma small_test {s h M L : ℝ} {c : Space} {w v f : Space → ℝ} (hw : TestFn c s L w)
    (hm : 0 < M) (e : RadiusOK h s) (cv : Continuous v) (cf : Continuous f)
    (good : boxInt s c (fun x => v x^2) ≤ h*s)
    (d : ∀ x, |f x| ≤ M*h*(1+|v x|)) :
    |boxInt s c (fun x => w x*f x)| ≤ 27*M*h*s^2 := by
  have hs := e.pos
  refine le_trans (b := boxInt s c (fun x => (3*M*s)*(h/s^2+v x^2)))
    (abs_box (hw.cd.continuous.mul cf) (by fun_prop) ?_) ?_
  · intro x _
    rw [abs_mul, abs_of_nonneg (hw.unit x).1]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hw.unit x).2).trans ((d x).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left (proxy_bound e (v x)) hm.le]
  unfold boxInt
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (proxy_int cv hs good) (by positivity : 0 ≤ 3*M*s)).trans
    (by apply le_of_eq; ring)

lemma flux_bound {s L M h q n : ℝ} (e : RadiusOK h s) (lp : 0 < L)
    (hm : 1 ≤ M) (hq : 0 ≤ q) (cn : |n-1| ≤ M*h)
    {c x : Space} {w b : Space → ℝ} (hw : TestFn c s L w)
    (hx : x ∈ closedBall c s) (bb : |b x| ≤ M) (gb : ∀ i, |sd i b x|^2 ≤ M*q) :
    |(n-1)*(b x*wLap w x+cross w b x)| ≤ 6*M^2*L*(h/s^2+q) := by
  have mp : 0 < M := by linarith
  have sp := e.pos
  have hp : 0 ≤ h := (sq_nonneg _).trans e.sq
  have bound (i : Fin 3) : |sd i w x * sd i b x| ≤ L*(1/s^2+M*q) := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right (hw.grad x hx i) (abs_nonneg _)).trans ?_
    have a : (1/s)*|sd i b x| ≤ 1/s^2 + M*q := by
      rw [show (1:ℝ)/s^2 = (1/s)^2 by rw [div_pow,one_pow]]
      nlinarith [sq_nonneg (1/s-|sd i b x|),gb i]
    simp only [div_eq_mul_inv] at a ⊢
    linarith only [mul_le_mul_of_nonneg_left a lp.le]
  have u : |cross w b x| ≤ 3*(L*(1/s^2+M*q)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  have j : |b x * wLap w x| ≤ M*(3*(L/s^2)) := by
    rw [abs_mul]
    exact mul_le_mul bb (hw.lap_bd hx) (abs_nonneg _) mp.le
  have a := (abs_add_le _ _).trans (add_le_add j u)
  rw [abs_mul]
  refine (mul_le_mul cn a (abs_nonneg _) (by positivity)).trans ?_
  have m : M ≤ M^2 := by nlinarith
  simp only [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_right m (show 0 ≤ h*L*(s^2)⁻¹ by positivity),
    mul_le_mul_of_nonneg_right e.one (show 0 ≤ M^2*L*q by positivity),
    show 0 ≤ M^2*L*q by positivity]

def timeK (M L : ℝ) := (M + 2*M^2*L)*(9 + energyK M L)

namespace LocalSystem
variable {l r h M t L s : ℝ} {v Q W N B F Z : ScalarField} {A C : ℝ → ℝ}
  (u : LocalSystem l r h M v Q W N B F Z A C)
include u

lemma test_deriv_bd (ht : t ∈ Set.Icc l r) (e : RadiusOK h s) (lp : 0 < L)
    {c : Space} {w : Space → ℝ} (hw : TestFn c s L w)
    (good : boxInt s c (fun x => v (t,x)^2) ≤ h*s)
    (q : boxInt (2*s) c (fun x => Q (t,x)) ≤ energyK M L*h*s) :
    |testInt s c w (coordD none F) t| ≤ timeK M L*h*s := by
  have hs := e.pos
  have mp := lt_of_lt_of_le zero_lt_one u.large
  have hh := u.small
  obtain ⟨_,hn,hb⟩ := u.regular t ht
  let R := fun x => w x * spatialOp B N t x -
    (N (t,x)-1)*(B (t,x)*wLap w x + cross w (fun y => B (t,y)) x)
  let T := fun x => w x*coordD none F (t,x)
  let X := fun x => h/s^2+v (t,x)^2
  let K := M+2*M^2*L
  have kp : 0 < K := by unfold K; positivity
  have cx : Continuous X := continuous_const.add ((u.ctrl t ht).1.continuous.pow 2)
  have ct : Continuous T := hw.cd.continuous.mul (test_cont (u.derivF t ht))
  have cd : Continuous (spatialOp B N t) :=
    continuous_finsetSum Finset.univ fun i _ => sd_cont (hb.mul (sd_cd hn i)) i
  have ca : Continuous (cross w (fun y => B (t,y))) :=
    continuous_finsetSum _ fun i _ => (sd_cd hw.cd i).continuous.mul (sd_cont hb i)
  have cr : Continuous R := (hw.cd.continuous.mul cd).sub
    ((hn.continuous.sub continuous_const).mul ((hb.continuous.mul hw.lap_cont).add ca))
  have ri : boxInt s c R = 0 := hw.parts hs hn hb 1
  have a : |boxInt s c (fun x => T x - (1/3)*R x)| ≤
      boxInt s c (fun x => K*(X x+Q (t,x))) := by
    refine abs_box (ct.sub (continuous_const.mul cr)) (continuous_const.mul (cx.add (u.cont t ht))) ?_
    intro x hx
    have j := flux_bound e lp u.large (u.pos t ht x) (u.closeN t ht x)
      (b := fun y => B (t,y)) hw hx (u.boundB t ht x) (u.gradB t ht x)
    have d := u.temporal t ht x
    have o : |w x*(coordD none F (t,x)-spatialOp B N t x/3)| ≤ M*(1+v (t,x)^2+Q (t,x)) := by
      rw [abs_mul, abs_of_nonneg (hw.unit x).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hw.unit x).2).trans d
    dsimp only [T,R,K,X]
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp o).1,(abs_le.mp o).2,(abs_le.mp j).1,(abs_le.mp j).2,
      mul_le_mul_of_nonneg_left e.div mp.le, show 0 ≤ M^2*L*v (t,x)^2 by positivity]
  have r3 : Continuous (fun x => 1/3*R x) := continuous_const.mul cr
  unfold boxInt at a ri
  rw [integral_sub (box_int ct) (box_int r3), integral_const_mul, ri, mul_zero, sub_zero,
    integral_const_mul, integral_add (box_int cx) (box_int (u.cont t ht))] at a
  have d := box_subset (s := s) (r := 2*s) (c := c) (y := c) (u.cont t ht) (u.pos t ht)
    (by rw [dist_self]; linarith)
  refine a.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (proxy_int (u.ctrl t ht).1.continuous hs good) (d.trans q)) kp.le).trans ?_)
  change K * _ ≤ K * (9+energyK M L)*h*s
  apply le_of_eq
  ring

end LocalSystem

/-! ## From signed averages to absolute averages

Use a segment of length s on either side of the selected time, including at the endpoints.
-/

lemma short_time {l r s t D E Z : ℝ} (sp : 0 < s) (room : s ≤ (r-l)/2)
    (ht : t ∈ Set.Icc l r) (dp : 0 ≤ D) {f g df dg : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc l r, HasDerivAt f (df x) x)
    (hg : ∀ x ∈ Set.Icc l r, HasDerivAt g (dg x) x)
    (h1 : ∀ x ∈ Set.Icc l r, |df x| ≤ D)
    (h2 : ∀ x ∈ Set.Icc l r, |dg x-f x| ≤ E)
    (h3 : ∀ x ∈ Set.Icc l r, |g x| ≤ Z) :
    |f t| ≤ D*s+E+2*Z/s := by
  obtain ⟨a,b,ha,hb,h,ta,tb⟩ : ∃ a b, l ≤ a ∧ b ≤ r ∧ b-a=s ∧ a ≤ t ∧ t ≤ b := by
    rcases le_total (t+s) r with e|e
    · exact ⟨t,t+s,ht.1,e,by ring,le_rfl,by linarith⟩
    exact ⟨t-s,t,by linarith,ht.2,by ring,by linarith,le_rfl⟩
  have sub := Set.Icc_subset_Icc ha hb
  have ab : a < b := by linarith
  obtain ⟨x,hx,j⟩ := exists_hasDerivAt_eq_slope g dg ab
    (fun y hy => (hg y (sub hy)).continuousAt.continuousWithinAt)
    (fun y hy => hg y (sub (Set.Ioo_subset_Icc_self hy)))
  have hxr := sub (Set.Ioo_subset_Icc_self hx)
  have m : |dg x| ≤ 2*Z/s := by
    rw [j,h,abs_div,abs_of_pos sp]
    apply div_le_div_of_nonneg_right _ sp.le
    linarith [abs_sub (g b) (g a), h3 a (sub (Set.left_mem_Icc.mpr ab.le)),
      h3 b (sub (Set.right_mem_Icc.mpr ab.le))]
  have n : |f t-f x| ≤ D*s := by
    have k := (convex_Icc l r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy => (hf y hy).hasDerivWithinAt)
      (C := D) (by intro y hy; rw [Real.norm_eq_abs]; exact h1 _ hy) hxr ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at k
    exact k.trans (mul_le_mul_of_nonneg_left (abs_le.mpr
      ⟨by linarith [hx.2],by linarith [hx.1]⟩) dp)
  linarith [abs_sub_abs_le_abs_sub (f t) (f x), abs_sub_abs_le_abs_sub (f x) (dg x),
    abs_sub_comm (f x) (dg x), h2 x hxr]

def signedK (M L : ℝ) := M*(timeK M L + 70*M)

namespace LocalSystem
variable {l r h M t L s : ℝ} {v Q W N B F Z : ScalarField} {A C : ℝ → ℝ}
  (u : LocalSystem l r h M v Q W N B F Z A C)
include u

lemma signed (ht : t ∈ Set.Icc l r) (e : RadiusOK h s) (lp : 0 < L)
    (cuts : ∀ c s, 0 < s → TestFn c s L (cutoff c s))
    (good : Good l r h s v) (c : Space) :
    |testInt s c (cutoff c s) v t| ≤ signedK M L*h*s^2 := by
  let w := cutoff c s
  have hw : TestFn c s L w := cuts c s e.pos
  have cp := hw.cd.continuous
  have hs := e.pos
  have mp := lt_of_lt_of_le zero_lt_one u.large
  have hh := u.small
  have hp : 0 < timeK M L := by unfold timeK energyK; positivity
  have fd (x) (hx : x ∈ Set.Icc l r) := test_der hw (u.derivF x hx)
  have zd (x) (hx : x ∈ Set.Icc l r) := test_der hw (u.derivZ x hx)
  have cf (x) (hx : x ∈ Set.Icc l r) := slice_cont (F := F) (t := x)
    (fun y => (u.derivF x hx y).continuousAt)
  have a (x) (hx : x ∈ Set.Icc l r) :
      |testInt s c w (coordD none F) x| ≤ timeK M L*h*s :=
    u.test_deriv_bd hx e lp hw (good x hx s hs le_rfl c)
      (u.charge hx e lp cuts (good x hx s hs le_rfl) c)
  have b (x) (hx : x ∈ Set.Icc l r) :
      |testInt s c w (coordD none Z) x-testInt s c w F x| ≤ 27*M*h*s^2 := by
    have cv := (u.ctrl x hx).1.continuous
    have z := test_cont (u.derivZ x hx)
    have j := small_test hw mp e cv (z.sub (cf x hx)) (good x hx s hs le_rfl c) (u.diffZ x hx)
    simp only [Pi.sub_apply, mul_sub, boxInt, integral_sub
      (box_int (show Continuous (fun y => w y*coordD none Z (x,y)) from cp.mul z))
      (box_int (show Continuous (fun y => w y*F (x,y)) from cp.mul (cf x hx)))] at j
    exact j
  have d (x) (hx : x ∈ Set.Icc l r) : |testInt s c w Z x| ≤ 8*s^3*(M*h) := by
    have cz := slice_cont (F := Z) (t := x) (fun y => (u.derivZ x hx y).continuousAt)
    rw [← box_const hs.le c]
    refine abs_box (cp.mul cz) continuous_const (fun y _ => ?_)
    rw [abs_mul,abs_of_nonneg (hw.unit y).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw.unit y).2).trans (u.sizeZ x hx y)
  have room : s ≤ (r-l)/2 := (Real.le_sqrt_of_sq_le e.sq).trans u.room
  have k := short_time hs room ht (by positivity : 0 ≤ timeK M L*h*s) fd zd a b d
  rw [show 2*(8*s^3*(M*h))/s = 16*M*h*s^2 by field_simp; ring] at k
  have cv := (u.ctrl t ht).1.continuous
  have j := small_test hw mp e cv ((cf t ht).sub (continuous_const.mul cv))
    (good t ht s hs le_rfl c) (u.diffF t ht)
  have m : |testInt s c w F t - A t*testInt s c w v t| ≤ 27*M*h*s^2 := by
    simp only [Pi.sub_apply, Pi.mul_apply, mul_sub, mul_left_comm (w _) (A t)] at j
    unfold testInt boxInt
    rw [← integral_const_mul, ← integral_sub (box_int (show Continuous (fun x => w x * F (t,x)) from cp.mul (cf t ht)))
      (box_int (show Continuous (fun x => A t * (w x * v (t,x))) from continuous_const.mul (cp.mul cv)))]
    exact j
  have r₁ := u.amin t ht
  have ap : 0 < A t := pos_of_mul_pos_right (by linarith : 0 < M*A t) mp.le
  have j' := abs_sub_abs_le_abs_sub (A t*testInt s c w v t) (testInt s c w F t)
  rw [abs_sub_comm,abs_mul, abs_of_pos ap] at j'
  have y : A t * |testInt s c w v t| ≤ (timeK M L+70*M)*h*s^2 := by linarith
  unfold signedK
  linarith only [mul_le_mul_of_nonneg_left y mp.le, mul_le_mul_of_nonneg_right r₁
    (abs_nonneg (testInt s c w v t))]

end LocalSystem

def absK (M L : ℝ) := 8*signedK M L + M*energyK M L

lemma LocalSystem.local_control {l r h M L : ℝ} {v Q W N B F Z : ScalarField}
    {A C : ℝ → ℝ} (u : LocalSystem l r h M v Q W N B F Z A C) (lp : 0 < L)
    (cuts : ∀ c s, 0 < s → TestFn c s L (cutoff c s)) :
    LocalControl l r h (absK M L) (M*energyK M L) v := by
  intro R _ rb good t ht
  refine ⟨_,u.ctrl t ht,?_⟩
  intro s hs le c
  have mp := lt_of_lt_of_le zero_lt_one u.large
  have hh := u.small
  have e : RadiusOK h s :=
    ⟨hs, (Real.le_sqrt hs.le hh.le).mp (le.trans rb), u.cap⟩
  have q : boxInt (2*s) c (fun x => M*Q (t,x)) ≤ M*energyK M L*h*s := by
    unfold boxInt
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (u.charge ht e lp cuts (good t ht s hs le) c) mp.le).trans
      (by apply le_of_eq; ring)
  refine ⟨?_, q⟩
  let f := fun x => v (t,x)
  let w := cutoff 0 s
  let m := blend w f s
  have hw : TestFn 0 s L w := cuts 0 s hs
  have cf : Continuous f := (u.ctrl t ht).1.continuous
  have cm : Continuous m := blend_cont hw.cd.continuous cf s
  have pw := hw.mass hs
  have wp := lt_of_lt_of_le (pow_pos hs 3) pw
  have a : Good l r h s v := fun x hx b p d => good x hx b p (d.trans le)
  have bm (x : Space) : |m x| ≤ signedK M L*h/s := by
    have k : 0 < signedK M L := by unfold signedK timeK energyK; positivity
    unfold m blend
    rw [abs_div, abs_of_pos wp, div_le_iff₀ wp]
    have eq : (fun z => w z*f (x+z)) = fun z => cutoff x s (z+x)*v (t,z+x) := by
      funext z
      simp [cutoff,rescale,w,f,add_comm x z]
    rw [eq,box_shift s 0 x (fun y => cutoff x s y * v (t,y)),zero_add]
    refine (u.signed ht e lp cuts a x).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left pw (by positivity : 0 ≤ signedK M L*h/s))
    field_simp
    exact le_rfl
  have d := blend_err (u.ctrl t ht) hw.cd.continuous (fun z => (hw.unit z).1) le_rfl wp c
  have k : boxInt s c (fun x => |f x|) ≤
      boxInt s c (fun x => |f x-m x| + signedK M L*h/s) := by
    refine box_mono cf.abs ((cf.sub cm).abs.add continuous_const) ?_
    intro x _
    linarith [bm x,abs_sub_abs_le_abs_sub (f x) (m x)]
  have b : Continuous (fun x => |f x-m x|) := (cf.sub cm).abs
  apply k.trans
  unfold boxInt
  rw [integral_add (box_int b) (box_int continuous_const), ← boxInt, ← boxInt,
    box_const hs.le]
  have r : 8*s^3*(signedK M L*h/s) = 8*s^2*signedK M L*h := by field_simp
  rw [r]
  have j : boxInt s c (fun x => |f x-m x|) ≤ s*(M*energyK M L*h*s) :=
    d.trans (mul_le_mul_of_nonneg_left q hs.le)
  unfold absK
  linarith only [j]

/-! ## Uniform bounds for the physical fields

Slab.system supplies the hypotheses of the local estimates with constants chosen independently of
the potentials.
-/

lemma hub_cd {a : ℝ → ℝ} {t : ℝ} (ap : 0 < a t) (ac : ContDiffAt ℝ 2 a t) :
    ContDiffAt ℝ 1 (hubble a) t := by
  have hd : ContDiffAt ℝ 1 (deriv a) t :=
    (ac.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).clm_apply
      (contDiffAt_const (c := (1:ℝ)))
  exact hd.div (ac.of_le (by norm_num)) ap.ne'

structure UniformBG (l r Λ K : ℝ) (a : ℝ → ℝ) : Prop where
  bg : Background l r a
  big : 2 ≤ K
  cosm : |Λ| ≤ K
  lower : ∀ t ∈ Set.Icc l r, 2 ≤ K * a t
  upper : ∀ t ∈ Set.Icc l r, 2*a t ≤ K
  rate : ∀ t ∈ Set.Icc l r, |hubble a t| ≤ K
  acc : ∀ t ∈ Set.Icc l r, |deriv (hubble a) t| ≤ K

lemma uniform_bg {l r : ℝ} {a : ℝ → ℝ} (ha : Background l r a) (Λ : ℝ) :
    ∃ K, UniformBG l r Λ K a := by
  let f (x : ℝ) := 2/a x + 2*a x + |hubble a x| + |deriv (hubble a) x|
  have cf : ContinuousOn f (Set.Icc l r) := by
    intro x hx
    obtain ⟨p,c⟩ := ha.2 x hx
    have h := hub_cd p c
    have d : ContinuousAt (deriv (hubble a)) x :=
      (h.fderiv_right (by norm_num : (0:WithTop ℕ∞)+1 ≤ 1)).continuousAt.clm_apply
        (continuousAt_const (y := (1:ℝ)))
    exact ((((continuousAt_const.div c.continuousAt p.ne').add
      (continuousAt_const.mul c.continuousAt)).add h.continuousAt.abs).add d.abs).continuousWithinAt
  obtain ⟨L,h⟩ := isCompact_Icc.exists_bound_of_continuousOn cf
  let K := max L (max 2 |Λ|)
  have e (x) (hx : x ∈ Set.Icc l r) : 2/a x + 2*a x + |hubble a x| + |deriv (hubble a) x| ≤ K :=
    (le_abs_self _).trans ((h x hx).trans (le_max_left _ _))
  refine ⟨K, ha, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _), ?_, ?_, ?_, ?_⟩
  all_goals
    intro x hx
    have a0 := (ha.2 x hx).1
    have u := e x hx
    have d : 0 < 2/a x := by positivity
    have g := abs_nonneg (hubble a x)
    have j := abs_nonneg (deriv (hubble a) x)
  · exact (div_le_iff₀ a0).mp (by linarith)
  all_goals linarith

structure Slab (l r Λ K h : ℝ) (a : ℝ → ℝ) (N b : ScalarField) : Prop where
  bg : UniformBG l r Λ K a
  cap : h ≤ 1/4
  small : 0 ≤ h
  nreg : ∀ t ∈ Set.Icc l r, ∀ x, Reg N (t,x)
  breg : ∀ t ∈ Set.Icc l r, ∀ x, Reg b (t,x)
  nper : Period N
  bper : Period b
  nc : ∀ t ∈ Set.Icc l r, ∀ x, |N (t,x) - 1| ≤ 2*h
  bc : ∀ t ∈ Set.Icc l r, ∀ x, |b (t,x)/a t - 1| ≤ 2*h
  dom : ∀ t ∈ Set.Icc l r, ∀ x, Dominant Λ (chart N b) (t,x)

lemma slab_adm {l r Λ K h : ℝ} {a : ℝ → ℝ} {Φ Ψ : ScalarField}
    (ha : UniformBG l r Λ K a) (hh : 0 ≤ h) (he : h ≤ 1/4)
    (d : Admissible l r Λ h a Φ Ψ) :
    Slab l r Λ K h a (lapse Φ) (spatialScale a Ψ) := by
  have f (t) (ht : t ∈ Set.Icc l r) (x : Space) := sqrt_close he (d.2.2 t ht x).1
  have g (t) (ht : t ∈ Set.Icc l r) (x : Space) := sqrt_close he
    (v := -Ψ (t,x)) (by rw [abs_neg]; exact (d.2.2 t ht x).2.1)
  simp only [mul_neg, ← sub_eq_add_neg] at g
  refine ⟨ha,he,hh,?_,?_,?_,?_,fun t ht x => (f t ht x).2,?_,fun t ht x => (d.2.2 t ht x).2.2⟩
  · intro t ht x
    refine ⟨Real.sqrt_pos.mpr (f t ht x).1, ContDiffAt.sqrt ?_ (f t ht x).1.ne'⟩
    exact contDiffAt_const.add (contDiffAt_const.mul ((d.1.1 2).contDiffAt))
  · intro t ht x
    obtain ⟨a0,ac⟩ := ha.bg.2 t ht
    refine ⟨mul_pos a0 (Real.sqrt_pos.mpr (g t ht x).1), (ac.comp (t,x) contDiffAt_fst).mul ?_⟩
    exact ContDiffAt.sqrt (contDiffAt_const.sub
      (contDiffAt_const.mul (d.2.1.1 2).contDiffAt)) (g t ht x).1.ne'
  · rintro ⟨t,x⟩ i
    simp [lapse,axisVector,d.1.2]
  · rintro ⟨t,x⟩ i
    simp [spatialScale,axisVector,d.2.1.2]
  · intro t ht x
    simp only [spatialScale,mul_div_cancel_left₀ _ (ha.bg.2 t ht).1.ne']
    exact (g t ht x).2

def deviation (a : ℝ → ℝ) (N b : ScalarField) (p : Event) :=
  expansion N b p - hubble a p.1

def chargeF (Λ : ℝ) (N b : ScalarField) (p : Event) :=
  b p^2 * rhoF Λ N b p + gradSq b p

def weighted (a : ℝ → ℝ) (N b : ScalarField) (p : Event) := b p^3*deviation a N b p
def volGap (a : ℝ → ℝ) (b : ScalarField) (p : Event) := (b p^3-a p.1^3)/3

lemma per_bound {l r : ℝ} {f : ScalarField} (per : Period f)
    (c : ∀ t ∈ Set.Icc l r, ∀ x, ContinuousAt f (t,x)) :
    ∃ D : ℝ, 0 < D ∧ ∀ t ∈ Set.Icc l r, ∀ x, |f (t,x)| ≤ D := by
  have cf : ContinuousOn f (Set.Icc l r ×ˢ Set.Icc (0:Space) 1) :=
    fun p h => (c p.1 h.1 p.2).continuousWithinAt
  obtain ⟨M,m⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn cf
  refine ⟨max M 1, by positivity, fun t ht x => ?_⟩
  have p (i : Fin 3) : Function.Periodic f (axisVector (some i)) := fun q => per q i
  let y := fun i => x i - (⌊x i⌋:ℤ)
  have hy : y ∈ Set.Icc (0:Space) 1 := by
    exact ⟨fun i => sub_nonneg.mpr (Int.floor_le _),
      fun i => (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le⟩
  have e : (t,y) = (t,x) - ⌊x 0⌋ • axisVector (some 0) -
      ⌊x 1⌋ • axisVector (some 1) - ⌊x 2⌋ • axisVector (some 2) := by
    ext i
    · simp [axisVector]
    · fin_cases i <;> norm_num [y, axisVector, Pi.single_apply]
  have d := m (t,y) ⟨ht,hy⟩
  rw [e,(p 2).sub_zsmul_eq,(p 1).sub_zsmul_eq,(p 0).sub_zsmul_eq, Real.norm_eq_abs] at d
  exact d.trans (le_max_left _ _)
namespace Slab
variable {l r Λ K h t : ℝ} {a : ℝ → ℝ} {N b : ScalarField} (u : Slab l r Λ K h a N b)
include u

lemma kp : 0 < K := by linarith [u.bg.big]
lemma ap (ht : t ∈ Set.Icc l r) : 0 < a t := (u.bg.bg.2 t ht).1
lemma bp (ht : t ∈ Set.Icc l r) (x : Space) : 0 < b (t,x) := (u.breg t ht x).pos
lemma nupper (ht : t ∈ Set.Icc l r) (x : Space) : N (t,x) ≤ 2 := by
  linarith [u.cap,(abs_le.mp (u.nc t ht x)).2]
lemma aupper (ht : t ∈ Set.Icc l r) : a t ≤ K := by linarith [u.bg.upper t ht,u.kp]
lemma bclose (ht : t ∈ Set.Icc l r) (x : Space) : |b (t,x)-a t| ≤ 2*h*a t := by
  have e := mul_le_mul_of_nonneg_right (u.bc t ht x) (u.ap ht).le
  rwa [← abs_of_pos (u.ap ht), ← abs_mul, abs_of_pos (u.ap ht), sub_mul,
    div_mul_cancel₀ _ (u.ap ht).ne', one_mul] at e

lemma bupper (ht : t ∈ Set.Icc l r) (x : Space) : b (t,x) ≤ K := by
  nlinarith [(abs_le.mp (u.bclose ht x)).2, u.bg.upper t ht, u.cap,u.ap ht]
lemma blower (ht : t ∈ Set.Icc l r) (x : Space) : 1 ≤ K*b (t,x) := by
  have e : a t ≤ 2*b (t,x) := by nlinarith [(abs_le.mp (u.bclose ht x)).1,u.cap,u.ap ht]
  linarith [mul_le_mul_of_nonneg_left e u.kp.le,u.bg.lower t ht]

lemma log_close (ht : t ∈ Set.Icc l r) (x : Space) :
    |logF b (t,x)-Real.log (a t)| ≤ 4*h := by
  have ap := u.ap ht
  have bp := u.bp ht x
  have c := abs_le.mp (u.bc t ht x)
  rw [logF,← Real.log_div bp.ne' ap.ne']
  let y := b (t,x)/a t
  have d : 1/2 ≤ y := by unfold y; linarith [c.1,u.cap]
  have e : 1-y ≤ 2*h := by unfold y; linarith [c.1]
  have p : 0 < y := by linarith
  have j := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [Real.log_inv] at j
  have k : y⁻¹ ≤ 4*h+1 := by
    rw [inv_le_iff_one_le_mul₀ p]
    nlinarith [u.small]
  change |Real.log y| ≤ _
  exact abs_le.mpr ⟨by linarith,by unfold y; linarith [Real.log_le_sub_one_of_pos (div_pos bp ap),c.2,u.small]⟩

lemma cube_close (ht : t ∈ Set.Icc l r) (x : Space) :
    |b (t,x)^3-a t^3| ≤ 6*K^3*h := by
  have bp := u.bp ht x
  have ap := u.ap ht
  have bu := u.bupper ht x
  have au := u.aupper ht
  have hh := u.small
  have k := u.kp
  have e : b (t,x)^2 + a t*b (t,x)+a t^2 ≤ 3*K^2 := by
    nlinarith [mul_le_mul au bu bp.le k.le]
  rw [show b (t,x)^3-a t^3 = (b (t,x)-a t)*(b (t,x)^2+a t*b (t,x)+a t^2) by ring,
    abs_mul, abs_of_pos (by positivity : 0 < b (t,x)^2+a t*b (t,x)+a t^2)]
  refine (mul_le_mul ((u.bclose ht x).trans
    (mul_le_mul_of_nonneg_left au (by positivity))) e (by positivity) (by positivity)).trans ?_
  apply le_of_eq; ring

lemma rho_pos (ht : t ∈ Set.Icc l r) (x : Space) : 0 ≤ rhoF Λ N b (t,x) :=
  normal_nonneg (u.dom t ht x)

lemma charge_pos (ht : t ∈ Set.Icc l r) (x : Space) : 0 ≤ chargeF Λ N b (t,x) :=
  add_nonneg (mul_nonneg (sq_nonneg _) (u.rho_pos ht x)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma rho_bound (ht : t ∈ Set.Icc l r) (x : Space) :
    rhoF Λ N b (t,x) ≤ K^2*chargeF Λ N b (t,x) := by
  have e := pow_le_pow_left₀ zero_le_one (u.blower ht x) 2
  have r := u.rho_pos ht x
  have g : 0 ≤ gradSq b (t,x) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold chargeF
  linarith only [mul_le_mul_of_nonneg_right e r, mul_nonneg (sq_nonneg K) g]

lemma hubreg (ht : t ∈ Set.Icc l r) : ContDiffAt ℝ 1 (hubble a) t :=
  hub_cd (u.ap ht) (u.bg.bg.2 t ht).2

lemma devreg (ht : t ∈ Set.Icc l r) (x : Space) : ContDiffAt ℝ 1 (deviation a N b) (t,x) :=
  (expansion_cd (u.nreg t ht x) (u.breg t ht x)).sub ((u.hubreg ht).comp (t,x) contDiffAt_fst)

lemma devper : Period (deviation a N b) := by
  intro p i
  unfold deviation expansion
  rw [u.nper p i,u.bper p i,u.bper.coord none p i]
  simp [axisVector]

lemma dev_bound : ∃ D : ℝ, 0 < D ∧ ∀ t ∈ Set.Icc l r, ∀ x, |deviation a N b (t,x)| ≤ D :=
  per_bound u.devper fun _ ht x => (u.devreg ht x).continuousAt

end Slab

lemma sd_slice {f : ScalarField} {t : ℝ} {x : Space} (h : DifferentiableAt ℝ f (t,x))
    (i : Fin 3) : sd i (fun y => f (t,y)) x = coordD (some i) f (t,x) := by
  have e := h.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  change fderiv ℝ (f ∘ (fun y => (t,y))) x _ = _
  rw [e.fderiv]
  rfl

lemma slice_cd {f : ScalarField} {n : WithTop ℕ∞} {t : ℝ}
    (h : ∀ x, ContDiffAt ℝ n f (t,x)) : ContDiff ℝ n (fun x => f (t,x)) :=
  contDiff_iff_contDiffAt.mpr fun x => (h x).comp x (contDiffAt_const.prodMk contDiffAt_id)

lemma slice_lap {f : ScalarField} {t : ℝ} (h : ∀ x, Reg f (t,x)) (x : Space) :
    wLap (fun y => logF f (t,y)) x = lap f (t,x) := by
  unfold wLap lap
  apply Finset.sum_congr rfl
  intro i _
  rw [show sd i (fun y => logF f (t,y)) = fun y => ld f (t,y) (some i) from
    funext fun y => sd_slice ((h y).log_jet (some i)).1 i]
  exact sd_slice ((h x).jet2 (some i) (some i)).1 i

lemma slice_flux {b N : ScalarField} {t : ℝ} (hb : ∀ x, Reg b (t,x)) (hn : ∀ x, Reg N (t,x))
    (x : Space) : spatialOp b N t x = fluxDiv N b (t,x) := by
  unfold spatialOp sdiv fluxDiv
  apply Finset.sum_congr rfl
  intro i _
  have e : (fun y => b (t,y)*sd i (fun z => N (t,z)) y) = fun y => lapseFlux N b i (t,y) := by
    funext y
    rw [sd_slice (hn y).diff, ((hn y).jet _).2]
    rfl
  dsimp only
  rw [e]
  exact sd_slice ((hb x).diff.mul ((hn x).diff.mul ((hn x).jet2 (some i) (some i)).1)) i

lemma direction_bound {f : Space → ℝ} {x : Space} {D : ℝ} (d : ∀ i, |sd i f x| ≤ D)
    (z : Space) : |fderiv ℝ f x z| ≤ ‖z‖*(3*D) := by
  have e : ∑ i : Fin 3, z i • (Pi.single i 1 : Space) = z := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  have a : fderiv ℝ f x z = ∑ i, z i * sd i f x := by
    conv_lhs => rw [← e]
    simp [map_sum,sd]
  rw [a]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have r (i : Fin 3) : |z i * sd i f x| ≤ ‖z‖ * D := by
    rw [abs_mul]
    exact mul_le_mul (norm_le_pi_norm z i) (d i) (abs_nonneg _) (norm_nonneg _)
  have u := Finset.sum_le_sum (s := Finset.univ) (fun i _ => r i)
  simpa [mul_left_comm] using u

namespace Slab
variable {l r Λ K h t : ℝ} {a : ℝ → ℝ} {N b : ScalarField} (u : Slab l r Λ K h a N b)
include u

lemma charge_eq (ht : t ∈ Set.Icc l r) (x : Space) :
    chargeF Λ N b (t,x) + 2*lap b (t,x) =
    b (t,x)^2 * (3*expansion N b (t,x)^2-Λ) := by
  have e := hamiltonian (u.nreg t ht x) (u.breg t ht x) Λ
  rw [curvature_split] at e
  unfold chargeF rhoF expansion
  linarith

lemma charge_cont (ht : t ∈ Set.Icc l r) : Continuous (fun x => chargeF Λ N b (t,x)) := by
  have d := slice_cont (F := expansion N b) (t := t) fun x =>
    (expansion_cd (u.nreg t ht x) (u.breg t ht x)).continuousAt
  have cb := slice_cont (F := b) (t := t) fun x => (u.breg t ht x).cd.continuousAt
  have e (x) := eq_sub_of_add_eq (u.charge_eq ht x)
  simp only [e]
  exact ((cb.pow 2).mul ((continuous_const.mul (d.pow 2)).sub continuous_const)).sub
    (continuous_const.mul (lap_cont (u.breg t ht)))

lemma controls {M : ℝ} (ht : t ∈ Set.Icc l r) (hm : 3*K*K^2 ≤ M) :
    Controls (fun x => deviation a N b (t,x)) (fun x => M*chargeF Λ N b (t,x)) := by
  have k := u.kp
  have d := slice_cd (u.devreg ht)
  refine ⟨d.differentiable (by norm_num),continuous_const.mul (u.charge_cont ht),
    fun x => mul_nonneg (le_trans (by positivity) hm) (u.charge_pos ht x), fun x z => ?_⟩
  have r (i) : |sd i (fun y => deviation a N b (t,y)) x| ≤ K*(K^2*chargeF Λ N b (t,x)) := by
    have c := energy_bounds (u.nreg t ht x) (u.breg t ht x) (u.dom t ht x) i
    have e : sd i (fun y => deviation a N b (t,y)) x =
        coordD (some i) (expansion N b) (t,x) := by
      rw [← sd_slice ((expansion_cd (u.nreg t ht x) (u.breg t ht x)).differentiableAt (by norm_num))]
      simp [sd,deviation,fderiv_sub_const]
    rw [e]
    exact le_trans (by linarith [c.1,abs_nonneg (coordD (some i) (expansion N b) (t,x))] :
      |coordD (some i) (expansion N b) (t,x)| ≤ b (t,x)*rhoF Λ N b (t,x))
      (mul_le_mul (u.bupper ht x) (u.rho_bound ht x) (u.rho_pos ht x) k.le)
  apply (direction_bound r z).trans
  exact mul_le_mul_of_nonneg_left (by linarith only [mul_le_mul_of_nonneg_right hm (u.charge_pos ht x)]) (norm_nonneg _)

lemma grad_bound {M : ℝ} (ht : t ∈ Set.Icc l r) (hm : K^2 ≤ M) (x : Space) (i : Fin 3) :
    |sd i (fun y => b (t,y)) x|^2 ≤ M*chargeF Λ N b (t,x) := by
  rw [sd_slice (u.breg t ht x).diff, ((u.breg t ht x).jet _).2, sq_abs, mul_pow]
  refine mul_le_mul ((pow_le_pow_left₀ (u.bp ht x).le (u.bupper ht x) 2).trans hm)
    ?_ (sq_nonneg _) ((sq_nonneg K).trans hm)
  exact (Finset.single_le_sum (f := fun j => ld b (t,x) (some j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (u.rho_pos ht x)))

end Slab

lemma Jet.pow3 {F : ScalarField} {p : Event} {i : Axis} {v : ℝ} (h : Jet p i F v) :
    Jet p i (fun q => F q^3) (3*F p^2*v) := by
  convert (h.mul h).mul h using 1
  · funext q; ring
  · ring

namespace Slab
variable {l r Λ K h t : ℝ} {a : ℝ → ℝ} {N b : ScalarField} (u : Slab l r Λ K h a N b)
include u

lemma da (ht : t ∈ Set.Icc l r) : HasDerivAt a (hubble a t*a t) t := by
  rw [hubble,div_mul_cancel₀ _ (u.ap ht).ne']
  exact ((u.bg.bg.2 t ht).2.differentiableAt (by norm_num)).hasDerivAt

lemma db (ht : t ∈ Set.Icc l r) (x : Space) :
    Jet (t,x) none (fun p => b p^3) (3*N (t,x)*expansion N b (t,x)*b (t,x)^3) := by
  convert ((u.breg t ht x).jet none).pow3 using 1
  rw [expansion_eq (u.nreg t ht x) (u.breg t ht x)]
  ring

lemma volD (ht : t ∈ Set.Icc l r) (x : Space) :
    coordD none (volGap a b) (t,x) =
    N (t,x)*expansion N b (t,x)*b (t,x)^3-hubble a t*a t^3 := by
  have j := ((u.db ht x).sub (Jet.time (p := (t,x)) (u.da ht) none).pow3).mul
    (Jet.const (t,x) none (3:ℝ)⁻¹)
  simp only [axisVector, mul_one] at j
  unfold volGap
  simp only [div_eq_mul_inv]
  rw [j.2]
  ring

lemma weightD (ht : t ∈ Set.Icc l r) (x : Space) :
    coordD none (weighted a N b) (t,x) - spatialOp b N t x/3 =
      b (t,x)^3 * (N (t,x)*(3*expansion N b (t,x)*deviation a N b (t,x) -
        expansion N b (t,x)^2 - normalRic N b (t,x)/3) - deriv (hubble a) t) := by
  have n := u.nreg t ht x
  have b' := u.breg t ht x
  have du : Jet (t,x) none (expansion N b) (coordD none (expansion N b) (t,x)) :=
    ⟨(expansion_cd n b').differentiableAt (by norm_num),rfl⟩
  have d := Jet.time (p := (t,x)) ((u.hubreg ht).differentiableAt (by norm_num)).hasDerivAt none
  have j := ((u.db ht x).mul (du.sub d)).2
  unfold weighted deviation
  rw [j,slice_flux (u.breg t ht) (u.nreg t ht), ← evolution n b']
  simp only [axisVector]
  ring

lemma gap_reg (ht : t ∈ Set.Icc l r) (x : Space) : ContDiffAt ℝ 1 (volGap a b) (t,x) :=
  ((((u.breg t ht x).cd.pow 3).sub (((u.bg.bg.2 t ht).2.comp (t,x) contDiffAt_fst).pow 3)).div
    contDiffAt_const (by norm_num : (3:ℝ) ≠ 0)).of_le (by norm_num)

lemma weight_reg (ht : t ∈ Set.Icc l r) (x : Space) :
    ContDiffAt ℝ 1 (weighted a N b) (t,x) :=
  (((u.breg t ht x).cd.pow 3).of_le (by norm_num)).mul (u.devreg ht x)

lemma exp_bd (ht : t ∈ Set.Icc l r) (x : Space) :
    expansion N b (t,x)^2 ≤ 2*deviation a N b (t,x)^2 + 2*K^2 := by
  have d := pow_le_pow_left₀ (abs_nonneg _) (u.bg.rate t ht) 2
  rw [sq_abs] at d
  simp only [deviation]
  nlinarith [sq_nonneg (expansion N b (t,x)-2*hubble a t)]

lemma spatial_bd (ht : t ∈ Set.Icc l r) (x : Space) :
    chargeF Λ N b (t,x)+2*wLap (fun y => logF b (t,y)) x ≤
      K^2*(6+6*K^2+K)*(1+deviation a N b (t,x)^2) := by
  rw [slice_lap (u.breg t ht), u.charge_eq ht x, mul_assoc (K^2)]
  have k := u.kp
  apply le_trans (b := b (t,x)^2 * ((6+6*K^2+K)*(1+deviation a N b (t,x)^2)))
  · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    linarith [u.exp_bd ht x, (abs_le.mp u.bg.cosm).1,
      show 0 ≤ (6*K^2+K)*deviation a N b (t,x)^2 by positivity]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (u.bp ht x).le (u.bupper ht x) 2) (by positivity)

lemma temporal_bd (ht : t ∈ Set.Icc l r) (x : Space) :
    |coordD none (weighted a N b) (t,x)-spatialOp b N t x/3| ≤
      K^3*(20+20*K^2+4*K)*(1+deviation a N b (t,x)^2+chargeF Λ N b (t,x)) := by
  have k := u.kp
  have q := u.charge_pos ht x
  have n := (u.nreg t ht x).pos
  have v := u.bp ht x
  have r := (ric_bound (u.nreg t ht x) (u.breg t ht x) (u.dom t ht x)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (u.rho_bound ht x) (by norm_num : (0:ℝ) ≤ 2))
      u.bg.cosm)
  rw [u.weightD ht,abs_mul,abs_of_pos (pow_pos v 3), mul_assoc (K^3)]
  refine mul_le_mul (pow_le_pow_left₀ v.le (u.bupper ht x) 3) ?_ (abs_nonneg _) (by positivity)
  let y := expansion N b (t,x)
  let z := deviation a N b (t,x)
  have e : |3*y*z-y^2-normalRic N b (t,x)/3| ≤
      8*z^2+6*K^2+K^2*chargeF Λ N b (t,x)+K := by
    have a : y^2 ≤ 2*z^2+2*K^2 := u.exp_bd ht x
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp r).1,(abs_le.mp r).2,
      sq_nonneg (y-z),sq_nonneg (y+z),sq_nonneg z,sq_nonneg y,
      mul_nonneg (sq_nonneg K) q,sq_nonneg K]
  have j := mul_le_mul (u.nupper ht x) e (abs_nonneg _) (by norm_num)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos n]
  change N (t,x)*|3*y*z-y^2-normalRic N b (t,x)/3| + _ ≤ (20+20*K^2+4*K)*(1+z^2+_)
  linarith only [j,u.bg.acc t ht,k,sq_nonneg K,sq_nonneg z,q,
    show 0 ≤ (20*K^2+4*K)*z^2 by positivity, show 0 ≤ (18*K^2+4*K)*chargeF Λ N b (t,x) by positivity]
end Slab

def localK (K : ℝ) :=
  4 + K + K^2 + K^3 + 3*K*K^2 + K^2*(6+6*K^2+K) +
    K^3*(20+20*K^2+4*K) + 6*K^3 + (2*K^3*(1+K)+6*K^4)

namespace Slab
variable {l r Λ K h t : ℝ} {a : ℝ → ℝ} {N b : ScalarField} (u : Slab l r Λ K h a N b)
include u

lemma gap_est (ht : t ∈ Set.Icc l r) (x : Space) :
    |coordD none (volGap a b) (t,x) - weighted a N b (t,x)| ≤
    (2*K^3*(1+K)+6*K^4)*h*(1+|deviation a N b (t,x)|) := by
  have k := u.kp
  have hh := u.small
  have hp := u.bg.rate t ht
  have vp := u.bp ht x
  have e : coordD none (volGap a b) (t,x)-weighted a N b (t,x) =
      (N (t,x)-1)*b (t,x)^3*expansion N b (t,x) + hubble a t*(b (t,x)^3-a t^3) := by
    rw [u.volD ht]
    simp only [weighted,deviation]
    ring
  let v := deviation a N b (t,x)
  have ub : |expansion N b (t,x)| ≤ (1+K)*(1+|v|) := by
    have d := abs_sub_abs_le_abs_sub (expansion N b (t,x)) (hubble a t)
    change _ ≤ |v| at d
    nlinarith [abs_nonneg v]
  rw [e]
  apply (abs_add_le _ _).trans
  simp only [abs_mul,abs_of_pos (pow_pos vp 3)]
  have c := mul_le_mul (mul_le_mul (u.nc t ht x)
    (pow_le_pow_left₀ vp.le (u.bupper ht x) 3) (by positivity) (by positivity)) ub
    (abs_nonneg _) (by positivity)
  have d := mul_le_mul hp (u.cube_close ht x) (abs_nonneg _) k.le
  change _ ≤ _ * (1+|v|)
  linarith only [c,d,show 0 ≤ K^4*h*|v| by positivity]

lemma weight_est (ht : t ∈ Set.Icc l r) (x : Space) :
    |weighted a N b (t,x) - a t^3*deviation a N b (t,x)| ≤
    6*K^3*h*(1+|deviation a N b (t,x)|) := by
  rw [weighted, ← sub_mul, abs_mul]
  exact mul_le_mul (u.cube_close ht x) (le_add_of_nonneg_left zero_le_one)
    (abs_nonneg _) (by have := u.kp; have := u.small; positivity)

lemma system (hh : 0 < h) (room : Real.sqrt h ≤ (r-l)/2) :
    LocalSystem l r h (localK K) (deviation a N b) (chargeF Λ N b) (logF b) N b
      (weighted a N b) (volGap a b) (fun t => a t^3) (fun t => Real.log (a t)) := by
  have k := u.kp
  have k2 := sq_nonneg K
  have k3 := pow_pos k 3
  have k4 := pow_pos k 4
  have k5 := pow_pos k 5
  have mk : 4 ≤ localK K := by unfold localK; linarith
  have m6 : 6*K^3 ≤ localK K := by unfold localK; linarith
  refine ⟨by linarith,hh,by linarith [u.cap],room,fun _ => u.weight_reg,fun _ => u.gap_reg,
    fun t ht => ⟨slice_cd (fun x => (u.breg t ht x).log_cd),
      slice_cd (fun x => (u.nreg t ht x).cd),
      slice_cd (fun x => (u.breg t ht x).cd.of_le (by norm_num))⟩,
    fun _ => u.charge_cont,fun t ht => u.controls ht (by unfold localK; linarith), ?_,fun _ => u.charge_pos,
    fun t ht x => (u.log_close ht x).trans (mul_le_mul_of_nonneg_right mk hh.le),
    fun t ht x => (u.nc t ht x).trans (mul_le_mul_of_nonneg_right (by linarith) hh.le),?_,
    fun t ht => u.grad_bound ht (by unfold localK; linarith),?_,?_,?_,?_,?_⟩
  · intro t ht
    have d := pow_le_pow_left₀ (by norm_num) (u.bg.lower t ht) 3
    rw [mul_pow] at d
    exact (by linarith : 1 ≤ K^3*a t^3).trans (mul_le_mul_of_nonneg_right
      (by linarith) (pow_pos (u.ap ht) 3).le)
  · intro t ht x
    rw [abs_of_pos (u.bp ht x)]
    exact (u.bupper ht x).trans (by unfold localK; linarith)
  · intro t ht x
    exact (u.spatial_bd ht x).trans (mul_le_mul_of_nonneg_right
      (by unfold localK; linarith) (by positivity))
  · intro t ht x
    have := u.charge_pos ht x
    exact (u.temporal_bd ht x).trans (mul_le_mul_of_nonneg_right
      (by unfold localK; linarith) (by positivity))
  · intro t ht x
    simp only [volGap, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 3)]
    linarith [u.cube_close ht x,mul_le_mul_of_nonneg_right m6 hh.le,
      mul_pos k3 hh]
  · intro t ht x
    exact (u.gap_est ht x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by unfold localK; linarith) hh.le) (by positivity))
  · intro t ht x
    exact (u.weight_est ht x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right m6 hh.le) (by positivity))

end Slab

/-- A. The all-slice mean-square estimate without an energy, density or derivative cap. -/
theorem mean_square (l r Λ : ℝ) (a : ℝ → ℝ) (ha : Background l r a) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧
      ∀ h : ℝ, 0 ≤ h → h ≤ δ → ∀ Φ Ψ : ScalarField,
        Admissible l r Λ h a Φ Ψ → ∀ t ∈ Set.Icc l r,
          sliceIntegral a Ψ t (fun p => (localRate a Φ Ψ p - hubble a t) ^ 2) ≤ C * h := by
  obtain ⟨K,uk⟩ := uniform_bg ha Λ
  obtain ⟨L,lp,cuts⟩ := cutoff_exists
  obtain ⟨U,up,ub⟩ := ramp_bound
  let M := localK K
  let J := absK M L
  let P := M*energyK M L
  let D := 128*J^2+64*J*U*P
  let C := 8*K^3*D
  let δ := min (1/4) (min (((r-l)/2)^2) (1/(27*D)))
  have kp : 0 < K := by linarith [uk.big]
  have mp : 0 < M := by unfold M localK; positivity
  have jp : 0 < J := by unfold J absK signedK timeK energyK; positivity
  have pp : 0 < P := by unfold P energyK; positivity
  have dp : 0 < D := by unfold D; positivity
  have cp : 0 < C := by unfold C; positivity
  have rl := sub_pos.mpr ha.1
  have sp : 0 < δ := by unfold δ; positivity
  have sq : δ ≤ 1/4 := min_le_left _ _
  refine ⟨C,cp,δ,sp,sq,?_⟩
  intro h hh he Φ Ψ adm t ht
  let I := sliceIntegral a Ψ t (fun p => (localRate a Φ Ψ p-hubble a t)^2)
  have bound (y : ℝ) (yp : 0 < y) (ye : y ≤ δ)
      (ad : Admissible l r Λ y a Φ Ψ) : I ≤ C*y := by
    have u := slab_adm uk yp.le (ye.trans sq) ad
    have room := Real.sqrt_le_iff.mpr
      ⟨(half_pos rl).le, (le_min_iff.mp (le_min_iff.mp ye).2).1⟩
    have sys := u.system yp room
    have lc := sys.local_control lp cuts
    have small : 27*D*y ≤ 1 := by
      have g : y ≤ 1/(27*D) := (le_min_iff.mp (le_min_iff.mp ye).2).2
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity)).mp g
    obtain ⟨b,hb,bd⟩ := u.dev_bound
    have cv := fun s hs => (sys.ctrl s hs).1.continuous
    have init := start_good hb yp cv bd
    have all := all_good yp small cv init
      (fun _ hr hs hg => improved_good jp ub lc yp hr hs hg)
    have cb := slice_cont (F := spatialScale a Ψ) (t := t) fun x => (u.breg t ht x).cd.continuousAt
    exact from_good yp (ye.trans sq) dp (pow_pos kp 3) all ht (cv t ht)
      (w := fun x => spatialScale a Ψ (t,x)^3) (cb.pow 3)
      (fun x => pow_le_pow_left₀ (u.bp ht x).le (u.bupper ht x) 3)
  rcases hh.eq_or_lt with e|p
  · subst h
    change I ≤ C*0
    by_contra! bad
    have ip : 0 < I := by linarith
    let y := min δ (I/(2*C))
    have yp : 0 < y := by unfold y; positivity
    have ad : Admissible l r Λ y a Φ Ψ := by
      refine ⟨adm.1,adm.2.1,?_⟩
      intro s hs x
      obtain ⟨f,g,d⟩ := adm.2.2 s hs x
      exact ⟨f.trans yp.le,g.trans yp.le,d⟩
    have k := bound y yp (min_le_left _ _) ad
    have j := (le_div_iff₀ (by positivity : 0 < 2*C)).mp (show y ≤ I/(2*C) from min_le_right _ _)
    linarith
  exact bound h p he adm

/-! ## Averaged rates

Moment V f a records the integral of f as a times V. The two zero fluxes in SliceData yield the
lower and upper Friedmann bounds.
-/

structure Moment (V : ℝ) (f : Space → ℝ) (a : ℝ) : Prop where
  int : IntegrableOn f cell
  eq : (∫ x in cell, f x) = a*V

namespace Moment
variable {V a b : ℝ} {f g : Space → ℝ}

lemma of_cont (h : Continuous f) (hv : 0 < V) :
    Moment V f ((∫ x in cell, f x)/V) :=
  ⟨cell_int h, (div_mul_cancel₀ _ hv.ne').symm⟩

lemma add (hf : Moment V f a) (hg : Moment V g b) :
    Moment V (fun x => f x + g x) (a+b) :=
  ⟨hf.int.add hg.int, by rw [integral_add hf.int hg.int, hf.eq, hg.eq, add_mul]⟩

lemma sub (hf : Moment V f a) (hg : Moment V g b) :
    Moment V (fun x => f x - g x) (a-b) :=
  ⟨hf.int.sub hg.int, by rw [integral_sub hf.int hg.int, hf.eq, hg.eq, sub_mul]⟩

lemma scale (hf : Moment V f a) (c : ℝ) :
    Moment V (fun x => c*f x) (c*a) :=
  ⟨hf.int.const_mul c, by rw [integral_const_mul, hf.eq, mul_assoc]⟩

lemma le (hf : Moment V f a) (hg : Moment V g b) (hv : 0 < V) (h : ∀ x, f x ≤ g x) :
    a ≤ b := by
  apply (mul_le_mul_iff_left₀ hv).mp
  rw [← hf.eq, ← hg.eq]
  exact integral_mono hf.int hg.int h

lemma abs_le' (hf : Moment V f a) (hg : Moment V g b) (hv : 0 < V) (h : ∀ x, |f x| ≤ g x) :
    |a| ≤ b := by
  have h1 := hf.le hg hv fun x => (abs_le.mp (h x)).2
  have h2 := (hf.scale (-1)).le hg hv (fun x => by linarith [(abs_le.mp (h x)).1])
  exact abs_le.mpr ⟨by linarith, h1⟩

end Moment

structure SliceData (h A Λ H V n d r e : ℝ) (B N u ρ L S : Space → ℝ) : Prop where
  apos : 0 < A
  bpos : ∀ x, 0 < B x
  bclose : ∀ x, A*(1-2*h) ≤ B x ∧ B x ≤ A*(1+2*h)
  nclose : ∀ x, |N x - 1| ≤ 2*h
  rpos : ∀ x, 0 ≤ ρ x
  spos : ∀ x, 0 ≤ S x
  ham : ∀ x, B x^2*(ρ x + Λ - 3*u x^2) = -(2*L x + S x)
  vol : Moment V (fun x => B x^3) 1
  first : Moment V (fun x => u x * B x^3) n
  deriv : Moment V (fun x => N x*u x*B x^3) d
  density : Moment V (fun x => ρ x*B x^3) r
  error : Moment V (fun x => (u x-H)^2*B x^3) e
  lap0 : Moment V L 0
  div0 : Moment V (fun x => B x*(L x+S x)) 0

lemma data_of_adm {l r Λ h t : ℝ} {a : ℝ → ℝ} {Φ Ψ : ScalarField}
    (ha : Background l r a) (he : h ≤ 1/4)
    (adm : Admissible l r Λ h a Φ Ψ) (ht : t ∈ Set.Icc l r) :
    let V := sliceVolume a Ψ t
    let H := hubble a t
    let e := sliceIntegral a Ψ t (fun p => (localRate a Φ Ψ p - H)^2) / V
    SliceData h (a t) Λ H V (normalMean a Φ Ψ t) (volumeRate a Ψ t) (meanDensity Λ a Φ Ψ t) e
      (fun x => spatialScale a Ψ (t,x)) (fun x => lapse Φ (t,x))
      (fun x => localRate a Φ Ψ (t,x)) (fun x => normalDensity Λ a Φ Ψ (t,x))
      (fun x => lap (spatialScale a Ψ) (t,x)) (fun x => gradSq (spatialScale a Ψ) (t,x)) := by
  let b := spatialScale a Ψ
  let N := lapse Φ
  let u := localRate a Φ Ψ
  let ρ := normalDensity Λ a Φ Ψ
  let V := sliceVolume a Ψ t
  obtain ⟨a0,ac⟩ := ha.2 t ht
  have f (x : Space) := sqrt_close he (adm.2.2 t ht x).1
  have g (x : Space) := sqrt_close he (v := -Ψ (t,x)) (by rw [abs_neg]; exact (adm.2.2 t ht x).2.1)
  simp only [mul_neg, ← sub_eq_add_neg] at g
  have nb (x : Space) : Reg N (t,x) := by
    refine ⟨Real.sqrt_pos.mpr (f x).1, ContDiffAt.sqrt ?_ (f x).1.ne'⟩
    exact contDiffAt_const.add (contDiffAt_const.mul ((adm.1.1 2).contDiffAt))
  have bb (x : Space) : Reg b (t,x) := by
    refine ⟨mul_pos a0 (Real.sqrt_pos.mpr (g x).1), (ac.comp (t,x) contDiffAt_fst).mul ?_⟩
    exact ContDiffAt.sqrt (contDiffAt_const.sub
      (contDiffAt_const.mul (adm.2.1.1 2).contDiffAt)) (g x).1.ne'
  have bc (x : Space) : a t*(1-2*h) ≤ b (t,x) ∧ b (t,x) ≤ a t*(1+2*h) := by
    obtain ⟨l₁,l₂⟩ := abs_le.mp (g x).2
    exact ⟨mul_le_mul_of_nonneg_left (by linarith) a0.le, mul_le_mul_of_nonneg_left (by linarith) a0.le⟩
  have cb := slice_cont (F := b) (t := t) fun x => (bb x).cd.continuousAt
  have cn := slice_cont (F := N) (t := t) fun x => (nb x).cd.continuousAt
  have cu : Continuous (fun x => u (t,x)) := by
    have c := slice_cont (F := coordD none b) (t := t) (fun x =>
      (coord_cd (m := 1) (by convert (bb x).cd using 1; norm_num) _).continuousAt)
    exact c.div (cn.mul cb) (fun x => (mul_pos (nb x).pos (bb x).pos).ne')
  have hv : (∫ x in cell, b (t,x)^3) = V := by simp [V, sliceVolume, sliceIntegral, b]
  have vp : 0 < V := by
    have p : 0 < a t*(1-2*h) := mul_pos a0 (by linarith)
    apply lt_of_lt_of_le (pow_pos p 3)
    rw [← hv, ← cell_const ((a t*(1-2*h))^3)]
    exact integral_mono (integrableOn_const (by rw [cell_vol]; simp)) (cell_int (cb.pow 3))
      fun x => pow_le_pow_left₀ p.le (bc x).1 _
  have hm (x : Space) : b (t,x)^2 * (ρ (t,x) + Λ - 3*u (t,x)^2) =
      -(2*lap b (t,x)+gradSq b (t,x)) := by
    rw [← curvature_split]
    exact hamiltonian (nb x) (bb x) Λ
  have cr : Continuous (fun x => ρ (t,x)) := by
    have e : (fun x => ρ (t,x)) = fun x =>
        -(2*lap b (t,x)+gradSq b (t,x))/b (t,x)^2 - Λ + 3*u (t,x)^2 := by
      funext x
      rw [← hm x, mul_div_cancel_left₀ _ (pow_ne_zero _ (bb x).pos.ne')]
      ring
    rw [e]
    exact ((((continuous_const.mul (lap_cont bb)).add (grad_cont bb)).neg.div
      (cb.pow 2) (fun x => pow_ne_zero _ (bb x).pos.ne')).sub continuous_const).add
      (continuous_const.mul (cu.pow 2))
  have per : Period b := by
    rintro ⟨s,x⟩ i
    simp [b, spatialScale, axisVector, adm.2.1.2]
  obtain ⟨il,idv⟩ := flux_integrals bb per
  refine ⟨a0, fun x => (bb x).pos, bc, fun x => (f x).2,
    fun x => normal_nonneg (N := N) (b := b) (adm.2.2 t ht x).2.2,
    fun x => Finset.sum_nonneg (fun _ _ => sq_nonneg _), hm,
    ⟨cell_int (cb.pow 3), by rw [one_mul]; exact hv⟩,
    Moment.of_cont (cu.mul (cb.pow 3)) vp, ?_, Moment.of_cont (cr.mul (cb.pow 3)) vp,
    Moment.of_cont (((cu.sub continuous_const).pow 2).mul (cb.pow 3)) vp,
    ⟨cell_int (lap_cont bb), by rw [zero_mul]; exact il⟩,
    ⟨cell_int (cb.mul ((lap_cont bb).add (grad_cont bb))), by rw [zero_mul]; exact idv⟩⟩
  have dv := time_integral (F := fun p => b p^3) (t := t) (fun x =>
    ((bb x).cd.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).pow 3)
  have ev : (fun s => ∫ x in cell, b (s,x)^3) = sliceVolume a Ψ := by
    simp [funext_iff, b, sliceVolume, sliceIntegral]
  have ed (x : Space) : coordD none (fun p => b p^3) (t,x) =
      3*(N (t,x)*u (t,x)*b (t,x)^3) := by
    have j : Jet (t,x) none b (coordD none b (t,x)) := ⟨(bb x).diff,rfl⟩
    have e := ((j.mul j).mul j).2
    simp only [← pow_two, ← pow_succ] at e
    rw [e]
    change _ = 3*(N (t,x)*(coordD none b (t,x)/(N (t,x)*b (t,x)))*b (t,x)^3)
    have n := (nb x).pos
    have v := (bb x).pos
    field_simp
    ring
  simp only [ev, ed, integral_const_mul] at dv
  refine ⟨cell_int ((cn.mul cu).mul (cb.pow 3)), ?_⟩
  rw [volumeRate, (dv.log vp.ne').deriv]
  change _ = _ / V / 3 * V
  field_simp
  rfl

lemma upper_corr {B A h r Λ u L S : ℝ} (a : 0 < A) (_b : 0 < B)
    (h0 : 0 ≤ h) (he : h ≤ 1/4) (bc : A*(1-2*h) ≤ B ∧ B ≤ A*(1+2*h))
    (rp : 0 ≤ r) (sp : 0 ≤ S) (ham : B^2*(r+Λ-3*u^2) = -(2*L+S)) :
    r*B^3 + Λ*B^3 - 3*(u^2*B^3) ≤
      8*h*(3*(u^2*B^3) + |Λ| *B^3) - 2*(A*(1+2*h))*L := by
  let c := A*(1+2*h)
  have cp : 0 < c := by unfold c; positivity
  have dc : 0 ≤ c-B := sub_nonneg.mpr bc.2
  have da : A ≤ 2*B := by nlinarith [bc.1]
  have db : c - B ≤ 8*h*B := by unfold c; nlinarith [bc.1]
  have e : (c-B)*(3*u^2-Λ-r) ≤ 8*h*B*(3*u^2+|Λ|) :=
    (mul_le_mul_of_nonneg_left (show 3*u^2-Λ-r ≤ 3*u^2+|Λ| by linarith [neg_le_abs Λ]) dc).trans
      (mul_le_mul_of_nonneg_right db (by positivity))
  change _ ≤ _ - 2*c*L
  linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg B),
    congrArg (fun y => c*y) ham, mul_nonneg cp.le sp, show c = A*(1+2*h) from rfl]

namespace SliceData
variable {h A Λ H V n d r e : ℝ} {B N u ρ L S : Space → ℝ}
  (s : SliceData h A Λ H V n d r e B N u ρ L S)
include s

lemma volume_lb (he : h ≤ 1/4) : (A/2)^3 ≤ V := by
  have p := s.apos
  have v := s.vol.eq
  rw [one_mul] at v
  rw [← v, ← cell_const ((A/2)^3)]
  refine integral_mono (integrableOn_const (by rw [cell_vol]; simp)) s.vol.int ?_
  exact fun x => pow_le_pow_left₀ (by positivity) (by nlinarith [(s.bclose x).1]) _

lemma second : Moment V (fun x => u x^2 * B x^3) (e + 2*H*n - H^2) := by
  have m := (s.error.add (s.first.scale (2*H))).sub (s.vol.scale (H^2))
  simpa only [mul_one, show (fun x => (u x-H)^2*B x^3 + 2*H*(u x*B x^3) - H^2*B x^3) =
    (fun x => u x^2*B x^3) by funext x; ring] using m

lemma estimates (h0 : 0 ≤ h) (he : h ≤ 1/4) (vp : 0 < V) :
    let M := e+2*H*n-H^2
    (n-H)^2 ≤ e ∧ M ≤ 2*e+2*H^2 ∧ |n-d| ≤ 2*h*(1+M) ∧
      0 ≤ (r+Λ)/3-n^2 ∧ (r+Λ)/3-n^2 ≤ e+8*h*(3*M+|Λ|) := by
  let M := e+2*H*n-H^2
  have lo : n^2 ≤ M := by
    have k := ((s.first.scale (2*n)).sub (s.vol.scale (n^2))).le s.second vp
      (fun x => by
        have p := s.bpos x
        linarith only [mul_nonneg (sq_nonneg (u x-n)) (pow_nonneg p.le 3)])
    unfold M
    linarith
  have np : 0 ≤ M := (sq_nonneg n).trans lo
  have eq : e = M - 2*H*n+H^2 := by unfold M; ring
  have z : (n-H)^2 ≤ e := by linarith
  refine ⟨z, by change M ≤ _; nlinarith [sq_nonneg (n-2*H)], ?_, ?_, ?_⟩
  · have k := (s.first.sub s.deriv).abs_le' ((s.vol.add s.second).scale (2*h)) vp (fun x => by
      have p := s.bpos x
      have a : |1-N x| ≤ 2*h := by rw [abs_sub_comm]; exact s.nclose x
      rw [show u x * B x ^ 3 - N x * u x * B x ^ 3 = (1-N x)*u x*B x^3 by ring,
        abs_mul, abs_mul, abs_of_pos (pow_pos p 3)]
      have b : |u x| ≤ 1 + u x^2 := by nlinarith [sq_abs (u x), sq_nonneg (|u x|-1)]
      linarith only [mul_le_mul_of_nonneg_right (mul_le_mul a b (abs_nonneg _) (by positivity))
        (pow_nonneg p.le 3)])
    exact k
  · have k := (s.second.scale 3).le
      ((s.density.add (s.vol.scale Λ)).add (s.div0.scale 2)) vp (fun x => by
        linarith only [congrArg (fun y => B x * y) (s.ham x), mul_nonneg (s.bpos x).le (s.spos x)])
    unfold M at lo
    linarith
  · have k := ((s.density.add (s.vol.scale Λ)).sub (s.second.scale 3)).le
      (((s.second.scale 3).add (s.vol.scale |Λ| ) |>.scale (8*h)).sub
        (s.lap0.scale (2*(A*(1+2*h))))) vp
      (fun x => upper_corr s.apos (s.bpos x) h0 he (s.bclose x) (s.rpos x) (s.spos x) (s.ham x))
    have p : 0 ≤ 8*h*(3*M+|Λ|) := by positivity
    unfold M at p
    linarith [sq_nonneg (n-H)]
end SliceData

lemma signed_bound (H n z : ℝ) (hz : 0 ≤ z - n^2) :
    let q := if H < 0 then -Real.sqrt z else Real.sqrt z
    |H| * |n-q| ≤ ((n-H)^2+(z-n^2))/2 := by
  have h := Real.sq_sqrt (show 0 ≤ z by nlinarith)
  have a : |n| ≤ Real.sqrt z := le_of_sq_le_sq (by rw [sq_abs,h]; linarith) (by positivity)
  have b := abs_le.mp a
  dsimp only
  split
  · rw [abs_of_neg (by assumption : H < 0), abs_of_nonneg (by linarith [b.1] :
      0 ≤ n - -Real.sqrt z)]
    nlinarith [sq_nonneg (H+Real.sqrt z)]
  · rw [abs_of_nonneg (by linarith : 0 ≤ H), abs_of_nonpos (sub_nonpos.mpr b.2)]
    nlinarith [sq_nonneg (H-Real.sqrt z)]

lemma background_bounds {l r : ℝ} {a : ℝ → ℝ} (ha : Background l r a) :
    ∃ m K : ℝ, 0 < m ∧ 0 < K ∧ ∀ t ∈ Set.Icc l r,
      m ≤ a t ∧ |hubble a t| ≤ K := by
  have ca : ContinuousOn a (Set.Icc l r) := fun t ht =>
    (ha.2 t ht).2.continuousAt.continuousWithinAt
  have ch : ContinuousOn (hubble a) (Set.Icc l r) := by
    intro t ht
    obtain ⟨a0,h⟩ := ha.2 t ht
    have hd : ContinuousAt (deriv a) t := by
      have d := (h.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).continuousAt
      exact d.clm_apply (continuousAt_const (y := (1:ℝ)))
    exact (hd.div h.continuousAt a0.ne').continuousWithinAt
  obtain ⟨u,hu,e⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr ha.1.le) ca
  obtain ⟨K,k⟩ := isCompact_Icc.exists_bound_of_continuousOn ch
  refine ⟨a u, max K 1, (ha.2 u hu).1, by positivity, fun t ht => ⟨e ht, ?_⟩⟩
  simpa using (k t ht).trans (le_max_left K 1)

def avgC (D K Λ : ℝ) :=
  let M := 2*D+2*K^2
  let J := 2*(1+M)
  let Q := D+8*(3*M+|Λ|)
  1 + Real.sqrt D + J + Q + (D+Q)/2 + K*J

lemma avgC_pos {D K Λ : ℝ} (hd : 0 < D) (hk : 0 < K) : 0 < avgC D K Λ := by
  unfold avgC
  dsimp only
  positivity

lemma bound_finish {h A Λ H V n d r e D K : ℝ} {B N u ρ L S : Space → ℝ}
    (s : SliceData h A Λ H V n d r e B N u ρ L S)
    (h0 : 0 ≤ h) (he : h ≤ 1/4) (vp : 0 < V)
    (hd : 0 < D) (hk : 0 < K) (hb : |H| ≤ K) (herr : e ≤ D*h) :
    let z := (r+Λ)/3
    let q := if H < 0 then -Real.sqrt z else Real.sqrt z
    let C := avgC D K Λ
    max |n-H| |d-H| ≤ C * Real.sqrt h ∧ |n-d| ≤ C*h ∧
      z-n^2 ∈ Set.Icc 0 (C*h) ∧ |H| * max |n-q| |d-q| ≤ C*h := by
  obtain ⟨a,b,c,f,g⟩ := s.estimates h0 he vp
  let M := 2*D+2*K^2
  let J := 2*(1+M)
  let Q := D+8*(3*M+|Λ|)
  let z := (r+Λ)/3
  let q := if H < 0 then -Real.sqrt z else Real.sqrt z
  have mp : 0 ≤ M := by unfold M; positivity
  have jp : 0 ≤ J := by unfold J; positivity
  have qp : 0 ≤ Q := by unfold Q; positivity
  have sp := Real.sqrt_nonneg D
  have kj := mul_nonneg hk.le jp
  have hm : e+2*H*n-H^2 ≤ M := by
    have u := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at u
    unfold M
    nlinarith
  have t : |n-d| ≤ J*h := by
    unfold J
    linarith only [c, mul_le_mul_of_nonneg_left hm h0]
  have y : z-n^2 ≤ Q*h := by
    unfold z Q
    linarith only [g,herr,mul_le_mul_of_nonneg_left hm h0]
  have sh : h ≤ Real.sqrt h := by nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg h]
  have p : |n-H| ≤ Real.sqrt D * Real.sqrt h := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, mul_pow, Real.sq_sqrt hd.le, Real.sq_sqrt h0]
    exact a.trans herr
  have w : |H| * |n-q| ≤ ((D+Q)/2)*h := by
    refine (signed_bound H n z f).trans ?_
    linarith only [a,herr,y]
  change max _ _ ≤ _ ∧ _ ∧ _ ∧ |H| * max |n-q| |d-q| ≤ _
  refine ⟨?_, t.trans (mul_le_mul_of_nonneg_right ?_ h0),
    ⟨f, y.trans (mul_le_mul_of_nonneg_right ?_ h0)⟩, ?_⟩
  · have i := t.trans (mul_le_mul_of_nonneg_left sh jp)
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (show Real.sqrt D + J ≤ avgC D K Λ by change _ ≤ 1+Real.sqrt D+J+Q+(D+Q)/2+K*J; linarith)
      (Real.sqrt_nonneg h))
    apply max_le
    · linarith [abs_nonneg (n-d)]
    · linarith [abs_sub_le d n H, abs_sub_comm d n]
  · change J ≤ 1+Real.sqrt D+J+Q+(D+Q)/2+K*J
    linarith
  · change Q ≤ 1+Real.sqrt D+J+Q+(D+Q)/2+K*J
    linarith
  · have j := mul_le_mul hb t (abs_nonneg _) hk.le
    have t' := mul_le_mul_of_nonneg_left (abs_sub_le d n q) (abs_nonneg H)
    rw [abs_sub_comm d n] at t'
    rw [mul_max_of_nonneg _ _ (abs_nonneg H)]
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (show (D+Q)/2 + K*J ≤ avgC D K Λ by change _ ≤ 1+Real.sqrt D+J+Q+(D+Q)/2+K*J; linarith) h0)
    exact max_le (by linarith [mul_nonneg kj h0]) (by linarith)
/-- B. Both averaged rates track the background. Their mutual discrepancy and the
Friedmann discrepancy from the mean density are linear in h. The last bound gives
the signed density comparison wherever the background rate is bounded away from zero. -/
theorem averaged_rates (l r Λ : ℝ) (a : ℝ → ℝ) (ha : Background l r a) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧
      ∀ h : ℝ, 0 ≤ h → h ≤ δ → ∀ Φ Ψ : ScalarField,
        Admissible l r Λ h a Φ Ψ → ∀ t ∈ Set.Icc l r,
          let H := hubble a t
          let n := normalMean a Φ Ψ t
          let d := volumeRate a Ψ t
          let z := (meanDensity Λ a Φ Ψ t + Λ) / 3
          let q := if H < 0 then -Real.sqrt z else Real.sqrt z
          0 < sliceVolume a Ψ t ∧
          max |n - H| |d - H| ≤ C * Real.sqrt h ∧
          |n - d| ≤ C * h ∧
          z - n ^ 2 ∈ Set.Icc 0 (C * h) ∧
          |H| * max |n - q| |d - q| ≤ C * h := by
  obtain ⟨C,c,δ,dp,de,mse⟩ := mean_square l r Λ a ha
  obtain ⟨m,K,mp,kp,hb⟩ := background_bounds ha
  let D := C/(m/2)^3
  have hd : 0 < D := by unfold D; positivity
  refine ⟨avgC D K Λ, avgC_pos hd kp, δ, dp, de, ?_⟩
  intro h h0 he Φ Ψ adm t ht
  have hq := he.trans de
  have s := data_of_adm ha hq adm ht
  obtain ⟨hm,hk⟩ := hb t ht
  have mv : (m/2)^3 ≤ sliceVolume a Ψ t :=
    (pow_le_pow_left₀ (by positivity) (by linarith : m/2 ≤ a t/2) 3).trans (s.volume_lb hq)
  have vp : 0 < sliceVolume a Ψ t := lt_of_lt_of_le (by positivity) mv
  refine ⟨vp, bound_finish s h0 hq vp hd kp hk ?_⟩
  rw [show D*h = C*h/(m/2)^3 by unfold D; ring]
  exact (div_le_div_of_nonneg_right (mse h h0 he Φ Ψ adm t ht) vp.le).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) mv)

/-! ## Separable metrics with unit lapse

Both sharpness families have spatial scale A(t) exp(k(x₀)). The connection depends on three
functions, and the volume factors into a time term and a fixed spatial integral.
-/

def flatG (B : ScalarField) (p : Event) : Form :=
  Matrix.diagonal (fun i => if i = none then -1 else B p)

def conn : Axis → Axis → Axis → ℝ → ℝ → ℝ → ℝ
  | none, some i, some j, a, _, _ => if i = j then a else 0
  | some k, none, some j, _, u, _ => if k = j then u else 0
  | some k, some i, none, _, u, _ => if k = i then u else 0
  | some k, some i, some j, _, _, v =>
    (if k = i ∧ j = 0 then v else 0) + (if k = j ∧ i = 0 then v else 0) -
      (if i = j ∧ k = 0 then v else 0)
  | _, _, _, _, _, _ => 0

lemma conn_jet {p : Event} {d : Axis} {A U V : ScalarField} {a u v : ℝ}
    (ha : Jet p d A a) (hu : Jet p d U u) (hv : Jet p d V v) (k i j : Axis) :
    Jet p d (fun q => conn k i j (A q) (U q) (V q)) (conn k i j a u v) := by
  have hz := Jet.const p d 0
  cases k <;> cases i <;> cases j <;> simp only [conn] <;>
    repeat' first | exact hz | exact ha | exact hu | exact hv | split | apply Jet.sub | apply Jet.add

def slope (B u v : ℝ) (i : Axis) : ℝ :=
  2 * B * (u * (axisVector i).1 + v * (axisVector i).2 0)

set_option maxHeartbeats 2000000 in
lemma flat_conn {B : ScalarField} {p : Event} {u v : ℝ} (hb : B p ≠ 0)
    (hd : ∀ i, coordD i B p = slope (B p) u v i) (k i j : Axis) :
    christoffel (flatG B) k i j p = conn k i j (B p*u) u v := by
  have ed (d a b : Axis) : coordD d (fun q => flatG B q a b) p =
      if a = b ∧ a ≠ none then slope (B p) u v d else 0 := by
    by_cases e : a = b
    · subst b
      by_cases f : a = none
      · simp [flatG, f, coordD]
      · simp [flatG, f, hd]
    · simp [flatG, e, coordD]
  unfold christoffel
  rw [ed, ed, ed]
  cases k <;> cases i <;> cases j
  all_goals
    simp [conn, slope, axisVector, flatG, Pi.single_apply, eq_comm (a := (0 : Fin 3))]
  all_goals split_ifs
  all_goals field_simp
  all_goals first | ring1 | grind

def flatR (b u v du dv : ℝ) (i j : Axis) : ℝ :=
  if i = j then
    if i = none then -3*(du+u^2)
    else b*(du+3*u^2) - if i = some 0 then 2*dv else dv+v^2
  else 0

set_option maxHeartbeats 3000000 in
lemma contract_conn (b u v du dv : ℝ) (i j : Axis) :
    (∑ k : Axis, (conn k i j (slope b u v k*u + b*(du*(axisVector k).1))
      (du*(axisVector k).1) (dv*(axisVector k).2 0) -
      conn k i k (slope b u v j*u + b*(du*(axisVector j).1))
      (du*(axisVector j).1) (dv*(axisVector j).2 0) +
      ∑ m : Axis, (conn k k m (b*u) u v * conn m i j (b*u) u v -
        conn k j m (b*u) u v * conn m i k (b*u) u v))) = flatR b u v du dv i j := by
  cases i <;> cases j
  all_goals repeat' first | rename_i i j; fin_cases i <;> fin_cases j | rename_i i; fin_cases i
  all_goals norm_num [Fintype.sum_option, Fin.sum_univ_three, conn, slope, axisVector,
    Pi.single_apply, flatR]
  all_goals ring

structure Sep (B : ScalarField) (U V : ℝ → ℝ) : Prop where
  pos : ∀ p : Event, 0 < p.1 → 0 < B p
  jet : ∀ p : Event, 0 < p.1 → ∀ i, Jet p i B (slope (B p) (U p.1) (V (p.2 0)) i)

lemma Sep.ric {B : ScalarField} {U V : ℝ → ℝ} (s : Sep B U V)
    {p : Event} (hp : 0 < p.1) {du dv : ℝ} (hu : HasDerivAt U du p.1)
    (hv : HasDerivAt V dv (p.2 0)) (i j : Axis) :
    ricci (flatG B) p i j = flatR (B p) (U p.1) (V (p.2 0)) du dv i j := by
  have e (k i j : Axis) : christoffel (flatG B) k i j =ᶠ[𝓝 p]
      fun q => conn k i j (B q * U q.1) (U q.1) (V (q.2 0)) := by
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hp)] with q h
    exact flat_conn (s.pos q h).ne' (fun d => (s.jet q h d).2) _ _ _
  have de (d k i j : Axis) : coordD d (christoffel (flatG B) k i j) p =
      conn k i j (slope (B p) (U p.1) (V (p.2 0)) d * U p.1 + B p * (du * (axisVector d).1))
        (du * (axisVector d).1) (dv * (axisVector d).2 0) := by
    unfold coordD
    rw [(e k i j).fderiv_eq]
    exact (conn_jet ((s.jet p hp d).mul (Jet.time hu d)) (Jet.time hu d) (Jet.space hv d) k i j).2
  have atp (k i j : Axis) := (e k i j).self_of_nhds
  simp only [ricci, Matrix.of_apply, de, atp]
  exact contract_conn _ _ _ _ _ _ _

def den (b u v dv : ℝ) := 3*u^2 + (-2*dv-v^2)/b

def press (b u v du dv : ℝ) (i : Fin 3) :=
  b*(-2*du-3*u^2) + if i = 0 then v^2 else dv

def diagForm (r : ℝ) (P : Fin 3 → ℝ) : Form :=
  Matrix.diagonal (fun i => i.elim r P)

lemma Sep.tensor {B : ScalarField} {U V : ℝ → ℝ} (s : Sep B U V)
    {p : Event} (hp : 0 < p.1) {du dv : ℝ} (hu : HasDerivAt U du p.1)
    (hv : HasDerivAt V dv (p.2 0)) :
    matter 0 (flatG B) p = diagForm (den (B p) (U p.1) (V (p.2 0)) dv)
      (press (B p) (U p.1) (V (p.2 0)) du dv) := by
  have hb := s.pos p hp
  ext i j
  by_cases h : i = j
  · subst j
    cases i with
    | none =>
      simp [matter, s.ric hp hu hv, Fintype.sum_option, Fin.sum_univ_three, flatR,
        diagForm, den, flatG]
      field_simp
      ring
    | some i =>
      by_cases e : i = 0 <;>
        simp [matter, s.ric hp hu hv, Fintype.sum_option, Fin.sum_univ_three, flatR,
          diagForm, press, flatG, e] <;> field_simp <;> ring
  · simp [matter, s.ric hp hu hv, diagForm, flatR, flatG, h]

lemma pair_diag (r : ℝ) (P : Fin 3 → ℝ) (X Y : Axis → ℝ) :
    pairing (diagForm r P) X Y =
      r*X none*Y none + ∑ i, P i*X (some i)*Y (some i) := by
  simp [pairing, diagForm, Matrix.diagonal_apply, ite_mul, Fintype.sum_option]

lemma causal_bd {B : ScalarField} {p : Event} {X : Axis → ℝ}
    (hx : FutureCausal (flatG B p) X) :
    B p * (∑ i : Fin 3, |X (some i)|^2) ≤ X none ^ 2 := by
  have h := hx.2
  have e : flatG B p = diagForm (-1) (fun _ => B p) := by
    unfold flatG diagForm
    congr 1
    funext i
    cases i <;> rfl
  rw [e, pair_diag] at h
  simp only [sq_abs]
  simp only [pow_two, Finset.mul_sum, ← mul_assoc]
  linarith

lemma diag_dom {B : ScalarField} {p : Event} {r : ℝ} {P : Fin 3 → ℝ}
    (hb : 0 < B p) (hr : 0 ≤ r) (hp : ∀ i, |P i| ≤ B p*r)
    (he : matter 0 (flatG B) p = diagForm r P) :
    Dominant 0 (flatG B) p := by
  intro X Y hx hy
  rw [he, pair_diag]
  have hm : B p * (∑ i : Fin 3, |X (some i)| * |Y (some i)|) ≤ X none*Y none := by
    apply le_of_sq_le_sq _ (mul_nonneg hx.1 hy.1)
    rw [mul_pow, mul_pow]
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq _
      (fun i => |X (some i)|) (fun i => |Y (some i)|)) (sq_nonneg _)) ?_
    rw [sq, mul_mul_mul_comm]
    exact mul_le_mul (causal_bd hx) (causal_bd hy) (by positivity) (sq_nonneg _)
  have h : |∑ i : Fin 3, P i*X (some i)*Y (some i)| ≤ r*X none*Y none := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm hr)
    simp only [Finset.mul_sum, abs_mul]
    apply Finset.sum_le_sum
    intro i _
    convert mul_le_mul_of_nonneg_right (hp i) (show 0 ≤ |X (some i)| * |Y (some i)| by positivity) using 1 <;> ring
  linarith [(abs_le.mp h).1]

def phase (h t : ℝ) := (t-3/2)/Real.sqrt h
def wave (h t : ℝ) := h/100 * Real.sin (phase h t)
def baseH (t : ℝ) := 2/(3*t)
def rate (h t : ℝ) := baseH t + Real.sqrt h / 100 * Real.cos (phase h t)
def accel (h t : ℝ) := -(3/2)*(baseH t)^2 - Real.sin (phase h t)/100
def amp (h t : ℝ) := dustScale t * Real.exp (wave h t)
def perturb (h : ℝ) (k : ℝ → ℝ) (p : Event) :=
  (1-Real.exp (2 * wave h p.1 + 2 * k (p.2 0)))/2
def lengthF (h : ℝ) (k : ℝ → ℝ) (p : Event) :=
  amp h p.1 * Real.exp (k (p.2 0))
def sqF (h : ℝ) (k : ℝ → ℝ) (p : Event) := lengthF h k p * lengthF h k p

lemma dust_pos (t : ℝ) : 0 < dustScale t := Real.exp_pos _
lemma len_pos (h : ℝ) (k : ℝ → ℝ) (p : Event) : 0 < lengthF h k p := by
  unfold lengthF amp dustScale
  positivity

lemma dust_der {t : ℝ} (ht : 0 < t) :
    HasDerivAt dustScale (baseH t * dustScale t) t := by
  convert ((Real.hasDerivAt_log ht.ne').const_mul (2/3)).exp using 1 <;> try rfl
  unfold baseH dustScale
  field_simp

lemma hub_eq {t : ℝ} (ht : 0 < t) : hubble dustScale t = baseH t := by
  rw [hubble, (dust_der ht).deriv, mul_div_cancel_right₀ _ (dust_pos _).ne']

lemma phase_der (h t : ℝ) : HasDerivAt (phase h) (1 / Real.sqrt h) t :=
  ((hasDerivAt_id' t).sub_const _).div_const _

lemma amp_der {t h : ℝ} (ht : 0 < t) (hh : 0 < h) :
    HasDerivAt (amp h) (rate h t * amp h t) t := by
  have hs := Real.sqrt_pos.mpr hh
  convert (dust_der ht).mul (((phase_der h t).sin.const_mul (h/100)).exp) using 1 <;> try rfl
  unfold amp wave rate
  field_simp
  linear_combination dustScale t *
    Real.cos (phase h t) * (Real.sq_sqrt hh.le)

lemma rate_der {t h : ℝ} (ht : 0 < t) (hh : 0 < h) :
    HasDerivAt (rate h) (accel h t) t := by
  have hs := Real.sqrt_pos.mpr hh
  have hd : HasDerivAt baseH (-(3/2)*baseH t^2) t := by
    convert (hasDerivAt_const t (2 : ℝ)).div ((hasDerivAt_id' t).const_mul 3)
      (by simp; positivity) using 1 <;> try rfl
    unfold baseH
    field_simp
    ring
  convert hd.add ((phase_der h t).cos.const_mul (Real.sqrt h/100)) using 1 <;> try rfl
  unfold accel
  field_simp
  ring

lemma len_eq (h : ℝ) (k : ℝ → ℝ) :
    spatialScale dustScale (perturb h k) = lengthF h k := by
  funext p
  unfold spatialScale perturb lengthF amp
  rw [show 1 - 2*((1-Real.exp (2*wave h p.1+2*k (p.2 0)))/2) =
    (Real.exp (wave h p.1) * Real.exp (k (p.2 0)))^2 by
      rw [← Real.exp_add, sq, ← Real.exp_add]
      ring_nf, Real.sqrt_sq (by positivity), mul_assoc]

lemma metric_eq (h : ℝ) (k : ℝ → ℝ) :
    metric dustScale (fun _ => 0) (perturb h k) = flatG (sqF h k) := by
  funext p
  simp [metric, lapse, len_eq, flatG, sqF, sq]

lemma len_der {h : ℝ} (hh : 0 < h) {k : ℝ → ℝ} {p : Event} (hp : 0 < p.1)
    {v : ℝ} (hv : HasDerivAt k v (p.2 0)) (i : Axis) :
    Jet p i (lengthF h k) (lengthF h k p *
      (rate h p.1 * (axisVector i).1 + v * (axisVector i).2 0)) := by
  convert (Jet.time (p := p) (amp_der hp hh) i).mul (Jet.space hv.exp i) using 1 <;> try rfl
  unfold lengthF
  ring

lemma sepF {h : ℝ} (hh : 0 < h) {k V : ℝ → ℝ}
    (hv : ∀ z, HasDerivAt k (V z) z) : Sep (sqF h k) (rate h) V := by
  constructor
  · exact fun p _ => mul_pos (len_pos _ _ p) (len_pos _ _ p)
  intro p hp i
  have d := len_der hh hp (hv _) i
  convert d.mul d using 1 <;> try rfl
  unfold slope sqF
  ring

lemma rate_eq {h : ℝ} (hh : 0 < h) {k V : ℝ → ℝ}
    (hv : ∀ z, HasDerivAt k (V z) z) {t : ℝ} (ht : 0 < t) (x : Space) :
    localRate dustScale (fun _ => 0) (perturb h k) (t,x) = rate h t := by
  unfold localRate
  rw [len_eq, (len_der hh (p := (t,x)) ht (hv _) none).2]
  simp [lapse, axisVector, mul_div_cancel_left₀ _ (len_pos h k (t,x)).ne']

lemma vol_formula (h : ℝ) (k : ℝ → ℝ) (t : ℝ) :
    sliceVolume dustScale (perturb h k) t =
      amp h t^3 * ∫ x in cell, Real.exp (k (x 0))^3 := by
  simp only [sliceVolume, sliceIntegral, len_eq, lengthF, one_mul, mul_pow, integral_const_mul]

lemma rate_pair {h : ℝ} (hh : 0 < h) {k V : ℝ → ℝ} (hv : ∀ z, HasDerivAt k (V z) z)
    {t : ℝ} (ht : 0 < t) (hp : 0 < sliceVolume dustScale (perturb h k) t) :
    normalMean dustScale (fun _ => 0) (perturb h k) t = rate h t ∧
    volumeRate dustScale (perturb h k) t = rate h t := by
  constructor
  · unfold normalMean
    have e : sliceIntegral dustScale (perturb h k) t
        (localRate dustScale (fun _ => 0) (perturb h k)) =
        rate h t * sliceVolume dustScale (perturb h k) t := by
      simp only [sliceVolume, sliceIntegral, rate_eq hh hv ht, one_mul, integral_const_mul]
    rw [e, mul_div_cancel_right₀ _ hp.ne']
  · have d : HasDerivAt (sliceVolume dustScale (perturb h k))
        (3 * rate h t * sliceVolume dustScale (perturb h k) t) t := by
      rw [funext (vol_formula h k)]
      convert ((amp_der ht hh).pow 3).mul_const
        (∫ x in cell, Real.exp (k (x 0))^3) using 1
      norm_num
      ring
    rw [volumeRate, (d.log hp.ne').deriv, mul_div_cancel_right₀ _ hp.ne']
    ring

lemma dust_cube {t : ℝ} (ht : 0 < t) : dustScale t ^ 3 = t^2 := by
  unfold dustScale
  rw [← Real.exp_nat_mul, show (↑(3:ℕ) : ℝ) * (2/3 * Real.log t) =
    Real.log t + Real.log t by norm_num; ring, Real.exp_add, Real.exp_log ht, sq]

lemma dust_bd {t : ℝ} (ht : t ∈ Set.Icc (1:ℝ) 2) :
    1 ≤ dustScale t ∧ dustScale t ≤ 2 := by
  have h := dust_cube (show 0 < t by linarith [ht.1])
  constructor
  · by_contra! e
    have := pow_lt_pow_left₀ e (dust_pos t).le (by decide : (3:ℕ) ≠ 0)
    nlinarith [ht.1]
  · by_contra! e
    have := pow_lt_pow_left₀ e (by norm_num) (by decide : (3:ℕ) ≠ 0)
    nlinarith [ht.1, ht.2]

lemma base_bd {t : ℝ} (ht : t ∈ Set.Icc (1:ℝ) 2) :
    1/3 ≤ baseH t ∧ baseH t ≤ 2/3 := by
  have hp : 0 < t := by linarith [ht.1]
  unfold baseH
  constructor <;> field_simp <;> linarith [ht.1, ht.2]

lemma rate_bd {t h : ℝ} (ht : t ∈ Set.Icc (1:ℝ) 2) (hh : h ≤ 1/4) :
    3/10 ≤ rate h t ∧ |(-2*accel h t-3*rate h t^2)| ≤ 1/16 := by
  have s : Real.sqrt h ≤ 1/2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have a : |rate h t - baseH t| ≤ 1/200 := by
    rw [rate, add_sub_cancel_left, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt h / 100)]
    nlinarith [Real.abs_cos_le_one (phase h t), Real.sqrt_nonneg h]
  obtain ⟨e,f⟩ := abs_le.mp a
  obtain ⟨g,j⟩ := base_bd ht
  refine ⟨by linarith, ?_⟩
  have b : |rate h t + baseH t| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have d := abs_le.mp (show |(rate h t-baseH t)*(rate h t+baseH t)| ≤ 1/200 * 2 by
    rw [abs_mul]; exact mul_le_mul a b (abs_nonneg _) (by norm_num))
  unfold accel
  apply abs_le.mpr
  constructor <;> linarith [d.1,d.2, Real.sin_le_one (phase h t), Real.neg_one_le_sin (phase h t)]

lemma wave_bd {h : ℝ} (hh : 0 < h) (t : ℝ) :
    |wave h t| ≤ h/100 := by
  rw [wave, abs_mul, abs_of_pos (by positivity : 0 < h/100)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

structure Profile (h : ℝ) (k V W : ℝ → ℝ) : Prop where
  smooth : ∀ n : ℕ, ContDiff ℝ n k
  per : ∀ z, k (z+1) = k z
  der : ∀ z, HasDerivAt k (V z) z
  der2 : ∀ z, HasDerivAt V (W z) z
  size : ∀ z, -(h/50) ≤ k z ∧ k z ≤ 0
  small : ∀ z, V z ^ 2 ≤ 1/1000 ∧ W z ≤ 1/1000

namespace Profile
variable {h t : ℝ} {k V W : ℝ → ℝ} (s : Profile h k V W)
include s

lemma smooth_per : SmoothPeriodic (perturb h k) := by
  constructor
  · intro n
    have := s.smooth n
    unfold perturb wave phase
    fun_prop
  · intro t x i
    by_cases hi : i = 0 <;> simp [perturb, hi, s.per, Ne.symm]

lemma shifted (hh : 0 < h) (t z : ℝ) : |wave h t + k z| ≤ 3*h/100 := by
  obtain ⟨a,b⟩ := abs_le.mp (wave_bd hh t)
  obtain ⟨c,d⟩ := s.size z
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma cap (hh : 0 < h) (he : h ≤ 1/4) (p : Event) : |perturb h k p| ≤ h := by
  have a := abs_le.mp (s.shifted hh p.1 (p.2 0))
  have e := abs_le.mp (Real.abs_exp_sub_one_le
    (x := 2*wave h p.1 + 2*k (p.2 0)) (abs_le.mpr ⟨by linarith [a.1], by linarith [a.2]⟩))
  have b : |2*wave h p.1 + 2*k (p.2 0)| ≤ h :=
    abs_le.mpr ⟨by linarith [a.1], by linarith [a.2]⟩
  unfold perturb
  exact abs_le.mpr ⟨by linarith [e.2], by linarith [e.1]⟩

lemma lengths (hh : 0 < h) (he : h ≤ 1/4) (ht : t ∈ Set.Icc (1:ℝ) 2) (x : Space) :
    1/2 ≤ lengthF h k (t,x) ∧ lengthF h k (t,x) ≤ 4 := by
  have a := s.shifted hh t (x 0)
  have b := abs_le.mp (Real.abs_exp_sub_one_le (a.trans (by linarith)))
  obtain ⟨c,d⟩ := dust_bd ht
  simp only [lengthF, amp, mul_assoc, ← Real.exp_add]
  exact ⟨by nlinarith [b.1], by nlinarith [b.2, Real.exp_pos (wave h t + k (x 0))]⟩

lemma vol_lower (hh : 0 < h) (he : h ≤ 1/4) (ht : t ∈ Set.Icc (1:ℝ) 2) :
    1/8 ≤ sliceVolume dustScale (perturb h k) t := by
  have hc := (s.smooth 1).continuous
  simp only [sliceVolume, sliceIntegral, len_eq, one_mul]
  rw [← cell_const (1/8)]
  apply integral_mono (integrableOn_const (by rw [cell_vol]; simp)) (cell_int (by simp only [lengthF]; fun_prop))
  intro x
  exact le_trans (by norm_num : (1:ℝ)/8 ≤ (1/2)^3)
    (pow_le_pow_left₀ (by norm_num) (s.lengths hh he ht x).1 _)

lemma pointwise (hh : 0 < h) (he : h ≤ 1/4) (ht : t ∈ Set.Icc (1:ℝ) 2) (x : Space) :
    1/4 ≤ den (sqF h k (t,x)) (rate h t) (V (x 0)) (W (x 0)) ∧
      ∀ i, |press (sqF h k (t,x)) (rate h t) (V (x 0)) (accel h t) (W (x 0)) i| ≤
        sqF h k (t,x) * den (sqF h k (t,x)) (rate h t) (V (x 0)) (W (x 0)) := by
  let B := sqF h k (t,x)
  have hb : 1/4 ≤ B := by unfold B sqF; nlinarith [(s.lengths hh he ht x).1]
  have b : 0 < B := by linarith
  obtain ⟨hu,hp⟩ := rate_bd ht he
  have e := mul_le_mul_of_nonneg_left (show (27:ℝ)/100 ≤ 3*rate h t^2 by nlinarith) b.le
  obtain ⟨hv,hw⟩ := s.small (x 0)
  have d : B * den B (rate h t) (V (x 0)) (W (x 0)) =
      B*(3*rate h t^2) + (-2*W (x 0)-V (x 0)^2) := by
    rw [den, mul_add, mul_div_cancel₀ _ b.ne']
  change 1/4 ≤ den B _ _ _ ∧ ∀ i, |press B _ _ _ _ i| ≤ B * den B _ _ _
  refine ⟨(mul_le_mul_iff_right₀ b).mp (by linarith), ?_⟩
  intro i
  have l := mul_le_mul_of_nonneg_left (abs_le.mp hp).1 b.le
  have u := mul_le_mul_of_nonneg_left (abs_le.mp hp).2 b.le
  unfold press
  split <;> apply abs_le.mpr <;> constructor <;> linarith [sq_nonneg (V (x 0))]

lemma tensor (hh : 0 < h) (ht : 0 < t) (x : Space) :
    matter 0 (flatG (sqF h k)) (t,x) =
      diagForm (den (sqF h k (t,x)) (rate h t) (V (x 0)) (W (x 0)))
        (press (sqF h k (t,x)) (rate h t) (V (x 0)) (accel h t) (W (x 0))) :=
  (sepF hh s.der).tensor (p := (t,x)) ht (rate_der ht hh) (s.der2 _)

lemma adm (hh : 0 < h) (he : h ≤ 1/4) :
    Admissible 1 2 0 h dustScale (fun _ => 0) (perturb h k) := by
  refine ⟨⟨fun _ => contDiff_const, fun _ _ _ => rfl⟩, s.smooth_per, ?_⟩
  intro t ht x
  refine ⟨by simpa using hh.le, s.cap hh he _, ?_⟩
  rw [metric_eq]
  have hp : 0 < t := by linarith [ht.1]
  obtain ⟨d,pr⟩ := s.pointwise hh he ht x
  exact diag_dom ((sepF hh s.der).pos _ hp) (by linarith) pr (s.tensor hh hp x)

lemma center (hh : 0 < h) (he : h ≤ 1/4) :
    normalMean dustScale (fun _ => 0) (perturb h k) (3/2) - hubble dustScale (3/2) =
        Real.sqrt h / 100 ∧
    volumeRate dustScale (perturb h k) (3/2) - hubble dustScale (3/2) =
        Real.sqrt h / 100 := by
  have ht : (3:ℝ)/2 ∈ Set.Icc (1:ℝ) 2 := by constructor <;> norm_num
  have hp : (0:ℝ) < 3/2 := by norm_num
  obtain ⟨a,b⟩ := rate_pair hh s.der hp (by linarith [s.vol_lower hh he ht])
  rw [a,b, hub_eq hp]
  simp [rate, phase]

end Profile
/-- C. An explicit admissible family attaining a square-root error in both rates. -/
theorem sharpness :
    Background 1 2 dustScale ∧
    ∀ h : ℝ, 0 < h → h ≤ 1 / 4 →
      Admissible 1 2 0 h dustScale (fun _ => 0) (ripple h) ∧
      normalMean dustScale (fun _ => 0) (ripple h) (3 / 2) - hubble dustScale (3 / 2) =
        Real.sqrt h / 100 ∧
      volumeRate dustScale (ripple h) (3 / 2) - hubble dustScale (3 / 2) =
        Real.sqrt h / 100 := by
  constructor
  · refine ⟨by norm_num, ?_⟩
    intro t ht
    have hp : t ≠ 0 := by linarith [ht.1]
    refine ⟨dust_pos _, ?_⟩
    unfold dustScale
    exact (contDiffAt_const.mul (contDiffAt_id.log hp)).exp
  intro h hh he
  have s : Profile h (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
    ⟨fun _ => contDiff_const, fun _ => rfl, fun _ => hasDerivAt_const _ _,
      fun _ => hasDerivAt_const _ _, fun _ => ⟨by linarith, le_rfl⟩, fun _ => by norm_num⟩
  have e : ripple h = perturb h (fun _ => 0) := by
    funext p
    unfold ripple perturb wave phase
    ring_nf
  rw [e]
  exact ⟨s.adm hh he, s.center hh he⟩

/-! ## Interior regularity and the spatial matter tensor

The dust background equation supplies the extra derivative needed for the conservation
calculation.
-/

lemma lift_regular {f g : ℝ → ℝ} {n : ℕ} {x : ℝ} (h : ContDiffAt ℝ n g x)
    (d : ∀ᶠ t in 𝓝 x, HasDerivAt f (g t) t) : ContDiffAt ℝ (n+1 : ℕ) f x := by
  rw [Nat.cast_add,Nat.cast_one,contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun t => (1:ℝ →L[ℝ] ℝ).smulRight (g t), ⟨_,d,fun _ ht => ht.hasFDerivAt⟩,?_⟩
  have e : (fun t => (1:ℝ →L[ℝ] ℝ).smulRight (g t)) = (fun t => g t • (1:ℝ →L[ℝ] ℝ)) := by
    funext t; ext; simp [mul_comm]
  rw [e]; exact h.smul contDiffAt_const

structure Third (f : ScalarField) (p : Event) : Prop extends Reg f p where
  c3 : ContDiffAt ℝ 3 f p

lemma dust_c3 {l r Λ t : ℝ} {a : ℝ → ℝ} (ha : Background l r a)
    (hp : DustBackground l r Λ a) (ht : t ∈ Set.Ioo l r) : ContDiffAt ℝ 3 a t := by
  have e := Ioo_mem_nhds ht.1 ht.2
  have f := fun y hy => ha.2 y (Set.Ioo_subset_Icc_self hy)
  have g := fun y hy => hub_cd (f y hy).1 (f y hy).2
  have H : ContDiffAt ℝ (2:ℕ) (hubble a) t := by
    have j : ContDiffAt ℝ (1:ℕ) (fun y => (Λ - 3*hubble a y^2)/2) t :=
      (contDiffAt_const.sub (contDiffAt_const.mul ((g t ht).pow 2))).div
        contDiffAt_const (by norm_num : (2:ℝ) ≠ 0)
    refine lift_regular j ?_
    filter_upwards [e] with y hy
    have k := hp y (Set.Ioo_subset_Icc_self hy)
    rw [show (Λ - 3*hubble a y^2)/2 = deriv (hubble a) y by linarith]
    exact ((g y hy).differentiableAt (by norm_num)).hasDerivAt
  have j : ContDiffAt ℝ (2:ℕ) (fun y => hubble a y * a y) t :=
    H.mul (by simpa using (f t ht).2)
  have h : ContDiffAt ℝ (3:ℕ) a t := by
    refine lift_regular j ?_
    filter_upwards [e] with y hy
    rw [hubble,div_mul_cancel₀ _ (f y hy).1.ne']
    exact ((f y hy).2.differentiableAt (by norm_num)).hasDerivAt
  simpa using h

lemma third_fields {l r Λ K h t : ℝ} {a : ℝ → ℝ} {Φ Ψ : ScalarField}
    (ha : UniformBG l r Λ K a) (hp : DustBackground l r Λ a)
    (hh : 0 ≤ h) (he : h ≤ 1/4) (d : Admissible l r Λ h a Φ Ψ)
    (ht : t ∈ Set.Ioo l r) (x : Space) :
    Third (lapse Φ) (t,x) ∧ Third (spatialScale a Ψ) (t,x) := by
  have u := slab_adm ha hh he d
  have ct := Set.Ioo_subset_Icc_self ht
  have f := sqrt_close he (d.2.2 t ct x).1
  have g := sqrt_close he (v := -Ψ (t,x)) (by rw [abs_neg]; exact (d.2.2 t ct x).2.1)
  simp only [mul_neg, ← sub_eq_add_neg] at g
  exact ⟨⟨u.nreg t ct x, (contDiffAt_const.add
    (contDiffAt_const.mul (d.1.1 3).contDiffAt)).sqrt f.1.ne'⟩,
    ⟨u.breg t ct x, ((dust_c3 ha.bg hp ht).comp (t,x) contDiffAt_fst).mul
      ((contDiffAt_const.sub (contDiffAt_const.mul (d.2.1.1 3).contDiffAt)).sqrt g.1.ne')⟩⟩

lemma commD {F : ScalarField} {p : Event} (h : ContDiffAt ℝ 2 F p) (i j : Axis) :
    coordD i (coordD j F) p = coordD j (coordD i F) p := by
  have d := (h.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).differentiableAt (by norm_num)
  have e (k : Axis) := (d.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (axisVector k) p)).fderiv
  unfold coordD
  rw [e j,e i]
  simpa using h.isSymmSndFDerivAt (by simp) (axisVector i) (axisVector j)

lemma Third.ldcd {F : ScalarField} {p : Event} (h : Third F p) (i : Axis) :
    ContDiffAt ℝ 2 (fun q => ld F q i) p :=
  coord_cd (m := 2) (by convert h.c3.log h.pos.ne' using 1 <;> rfl) i

lemma Third.jet3 {F : ScalarField} {p : Event} (h : Third F p) (d i j : Axis) :
    Jet p d (fun q => ld2 F q i j) (coordD d (fun q => ld2 F q i j) p) :=
  ⟨(coord_cd (m := 1) (by convert h.ldcd j using 1; norm_num) i).differentiableAt
    (by norm_num),rfl⟩

lemma Third.comm3 {F : ScalarField} {p : Event} (h : Third F p) (i j : Axis) :
    coordD j (fun q => ld2 F q i i) p = coordD i (fun q => ld2 F q i j) p := by
  change coordD j (coordD i (fun q => ld F q i)) p = _
  rw [commD (h.ldcd i)]
  have e : coordD j (fun q => ld F q i) =ᶠ[𝓝 p] fun q => ld2 F q i j := by
    filter_upwards [h.toReg.near] with q hq using hq.ld2_symm j i
  exact congrArg (fun f : Event →L[ℝ] ℝ => f (axisVector i)) e.fderiv_eq

lemma exp_c2 {N b : ScalarField} {p : Event} (n : Third N p) (v : Third b p) :
    ContDiffAt ℝ 2 (expansion N b) p :=
  (coord_cd (m := 2) (by convert v.c3 using 1; norm_num) none).div
    (n.cd.mul v.cd) (mul_pos n.pos v.pos).ne'

lemma Jet.sq {F : ScalarField} {p : Event} {i : Axis} {v : ℝ} (h : Jet p i F v) :
    Jet p i (fun q => F q^2) (2*F p*v) := by
  convert h.mul h using 1
  · funext q; ring
  · ring

lemma Jet.sum {ι : Type} [Fintype ι] {G : ι → ScalarField} {p : Event} {d : Axis}
    {v : ι → ℝ} (h : ∀ i, Jet p d (G i) (v i)) :
    Jet p d (fun q => ∑ i, G i q) (∑ i, v i) := by
  have j := HasFDerivAt.fun_sum (u := Finset.univ) (A := G) (x := p) fun i _ =>
    (h i).1.hasFDerivAt
  refine ⟨j.differentiableAt,?_⟩
  unfold coordD
  rw [j.fderiv,sum_apply]
  exact Finset.sum_congr rfl fun i _ => (h i).2

lemma coord_congr {F G : ScalarField} {p : Event} (h : F =ᶠ[𝓝 p] G) (i : Axis) :
    coordD i F p = coordD i G p := by unfold coordD; rw [h.fderiv_eq]

def spatialRem (A W : Axis → ℝ) (D E : Axis → Axis → ℝ) (i j : Axis) :=
  -E i j - D i j - A i*A j + W i*W j + W i*A j + W j*A i

def lapEntry (A : Axis → ℝ) (D E : Axis → Axis → ℝ) (i : Axis) :=
  E i i + D i i + A i^2

def pressN (Λ : ℝ) (N b : ScalarField) (p : Event) :=
  N p*(Λ-3*expansion N b p^2) - 2*coordD none (expansion N b) p

def diagPart (N b : ScalarField) (i : Axis) (p : Event) :=
  lapEntry (ld N p) (ld2 N p) (ld2 b p) i

def offPart (N b : ScalarField) (i j : Axis) (p : Event) :=
  spatialRem (ld N p) (ld b p) (ld2 N p) (ld2 b p) i j

def cEntry (b : ScalarField) (i : Axis) (p : Event) :=
  2*ld2 b p i i + ld b p i^2

def dEntry (N b : ScalarField) (i : Axis) (p : Event) :=
  ld2 N p i i + ld N p i^2 + ld b p i*ld N p i

set_option maxHeartbeats 3500000 in
lemma spatial_contract {n b : ℝ} (hn : 0 < n) (_hb : 0 < b) (A W : Axis → ℝ)
    (D E : Axis → Axis → ℝ) (i j : Fin 3)
    (ds : D (some i) (some j) = D (some j) (some i))
    (es : E (some i) (some j) = E (some j) (some i)) :
    compRic n b A W D E (some i) (some j) =
      (if i = j then b^2/n^2*(E none none-A none*W none+3*W none^2) -
        ∑ k : Fin 3, (E (some k) (some k)+W (some k)^2+W (some k)*A (some k)) else 0) +
      spatialRem A W D E (some i) (some j) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [compRic, Fintype.sum_option, Fin.sum_univ_three, dconnect, connect, gamma,
      spatialRem] at * <;>
    (try rw [ds]) <;> (try rw [es]) <;> (try field_simp) <;> ring

lemma pressure {N b : ScalarField} {p : Event} (n : Reg N p) (v : Reg b p)
    (Λ : ℝ) (i j : Fin 3) :
    N p*matter Λ (chart N b) p (some i) (some j) =
      (if i=j then b p^2*pressN Λ N b p + N p * ∑ k : Fin 3, diagPart N b (some k) p else 0) +
      N p * offPart N b (some i) (some j) p := by
  let R := ricci (chart N b) p
  let sc := Λ - (∑ k, R k k / chart N b p k k)/2
  have e : R (some i) (some j) = _ :=
    (chart_ric n v _ _).trans (spatial_contract n.pos v.pos _ _ _ _ i j
      (n.ld2_symm _ _) (v.ld2_symm _ _))
  change N p*(R (some i) (some j) + sc * chart N b p (some i) (some j)) = _
  rw [e]
  by_cases h : i = j
  · have np := n.pos
    have bp := v.pos
    have f : sc = R none none / N p^2 - rhoF Λ N b p := by
      have a : rhoF Λ N b p = (R none none + sc*chart N b p none none)/N p^2 := rfl
      rw [a,show chart N b p none none = -(N p^2) from Matrix.diagonal_apply_eq _ _]
      field_simp
      ring
    have r : R none none = _ :=
      (chart_ric n v none none).trans (time_contract np bp _ _ _ _)
    have g : rhoF Λ N b p = 3*expansion N b p^2-Λ-curvatureTerm b p/b p^2 := by
      have a := hamiltonian n v Λ
      change b p^2*(rhoF Λ N b p + Λ - 3*expansion N b p^2) = _ at a
      field_simp
      linarith
    rw [ite_eq_left h,ite_eq_left h,f,r,g,show chart N b p (some i) (some j) = b p^2 by simp [chart,h],
      expansion_d n v,expansion_eq n v]
    simp only [pressN,diagPart,lapEntry,curvatureTerm,offPart,Fin.sum_univ_three]
    field_simp
    ring
  · rw [ite_eq_right h,ite_eq_right h,show chart N b p (some i) (some j) = 0 by simp [chart,h]]
    simp [offPart]

lemma trace_pressure {N b : ScalarField} {p : Event} (n : Reg N p) (v : Reg b p)
    (Λ : ℝ) :
    N p*b p^2*stress Λ N b p =
    3*b p^2*pressN Λ N b p + N p*∑ i : Fin 3, (cEntry b (some i) p + 2*dEntry N b (some i) p) := by
  rw [stress,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ v.pos.ne'),Finset.mul_sum]
  simp only [pressure n v, ite_true, Fin.sum_univ_three, diagPart, offPart, lapEntry,
    spatialRem,cEntry,dEntry]
  ring

/-! ## Coordinate conservation

Split the weighted matter flux into time and spatial terms. For each spatial direction the third
derivatives cancel in space_corr and time_corr.
-/

def diagFlux (N b : ScalarField) (i : Axis) (p : Event) :=
  N p*b p*diagPart N b i p
def offFlux (N b : ScalarField) (i j : Axis) (p : Event) :=
  N p*b p*offPart N b i j p
def energyFlux (N b : ScalarField) (i : Axis) (p : Event) :=
  N p*b p*cEntry b i p
def momentumFlux (N b : ScalarField) (i : Axis) (p : Event) :=
  -2*N p^2*b p*coordD i (expansion N b) p
def correction (N b : ScalarField) (i j : Axis) (p : Event) :=
  N p*b p*(cEntry b i p*ld N p j + (cEntry b i p+2*dEntry N b i p)*ld b p j)
def bulk (Λ : ℝ) (N b : ScalarField) (j : Axis) (p : Event) :=
  b p^3*(N p*(Λ-3*expansion N b p^2)*ld N p j + 3*pressN Λ N b p * ld b p j)

lemma space_corr {N b : ScalarField} {p : Event} (n : Third N p) (v : Third b p)
    (i j : Axis) :
    coordD j (diagFlux N b i) p + coordD i (offFlux N b i j) p = correction N b i j p := by
  have d := ((n.jet j).mul (v.jet j)).mul
    (((v.jet3 j i i).add (n.jet3 j i i)).add (n.jet2 j i).sq)
  have f := ((n.jet i).mul (v.jet i)).mul
    (((((((Jet.const p i (-1)).mul (v.jet3 i i j)).sub (n.jet3 i i j)).sub
      ((n.jet2 i i).mul (n.jet2 i j))).add ((v.jet2 i i).mul (v.jet2 i j))).add
      ((v.jet2 i i).mul (n.jet2 i j))).add ((v.jet2 i j).mul (n.jet2 i i)))
  have h := f.2
  simp only [neg_one_mul] at h
  unfold diagFlux diagPart lapEntry offFlux offPart spatialRem
  rw [d.2,h,v.comm3 i j,n.comm3 i j,n.ld2_symm j i]
  unfold correction cEntry dEntry
  ring

lemma rate_jet {N b : ScalarField} {p : Event} (n : Reg N p) (v : Reg b p) (i : Axis) :
    Jet p i (expansion N b) (coordD i (expansion N b) p) :=
  ⟨(expansion_cd n v).differentiableAt (by norm_num),rfl⟩

lemma rate_jet2 {N b : ScalarField} {p : Event} (n : Third N p) (v : Third b p) (i j : Axis) :
    Jet p i (coordD j (expansion N b)) (coordD i (coordD j (expansion N b)) p) :=
  ⟨(coord_cd (m := 1) (exp_c2 n v) j).differentiableAt (by norm_num),rfl⟩

lemma time_corr {N b : ScalarField} {p : Event} (n : Third N p) (v : Third b p)
    (i : Axis) :
    coordD none (energyFlux N b i) p + coordD i (momentumFlux N b i) p =
      correction N b i none p := by
  have a := ((n.jet none).mul (v.jet none)).mul
    (((Jet.const p none 2).mul (v.jet3 none i i)).add (v.jet2 none i).sq)
  have d := ((((Jet.const p i (-2)).mul (n.jet i).sq).mul (v.jet i)).mul
    (rate_jet2 n v i i)).2
  have e : (fun q => ld2 b q i none) =ᶠ[𝓝 p]
      fun q => ld N q i * ld b q none + N q * coordD i (expansion N b) q := by
    filter_upwards [n.toReg.near,v.toReg.near] with q h k using expansion_d h k i
  have j := (((n.jet2 i i).mul (v.jet2 i none)).add ((n.jet i).mul (rate_jet2 n v i i))).2
  unfold energyFlux cEntry momentumFlux correction dEntry
  rw [a.2,d,v.comm3,coord_congr e,j,v.ld2_symm none i,expansion_d n.toReg v.toReg,
    expansion_eq n.toReg v.toReg]
  unfold cEntry
  ring

def timeMain (Λ : ℝ) (N b : ScalarField) (p : Event) :=
  b p^3*(N p*(Λ-3*expansion N b p^2))
def spaceMain (Λ : ℝ) (N b : ScalarField) (p : Event) :=
  b p^3*pressN Λ N b p
def timeMixed (N b : ScalarField) (i : Axis) (p : Event) :=
  2*b p^3*coordD i (expansion N b) p

lemma time_main {N b : ScalarField} {p : Event} (n : Reg N p) (v : Reg b p)
    (Λ : ℝ) : coordD none (timeMain Λ N b) p = bulk Λ N b none p := by
  have e := (v.jet none).pow3.mul ((n.jet none).mul ((Jet.const p none Λ).sub
    ((Jet.const p none 3).mul (rate_jet n v none).sq)))
  unfold timeMain bulk pressN
  rw [e.2,expansion_eq n v]
  ring

lemma space_main {N b : ScalarField} {p : Event} (n : Third N p) (v : Third b p)
    (Λ : ℝ) (j : Axis) :
    coordD none (timeMixed N b j) p + coordD j (spaceMain Λ N b) p = bulk Λ N b j p := by
  have e := ((Jet.const p none 2).mul (v.jet none).pow3).mul (rate_jet2 n v none j)
  have f := (v.jet j).pow3.mul (((n.jet j).mul ((Jet.const p j Λ).sub
    ((Jet.const p j 3).mul (rate_jet n.toReg v.toReg j).sq))).sub
      ((Jet.const p j 2).mul (rate_jet2 n v j none)))
  unfold timeMixed spaceMain bulk pressN
  rw [e.2,f.2,expansion_eq n.toReg v.toReg,commD (exp_c2 n v) none j]
  ring

def weightT (Λ : ℝ) (N b : ScalarField) (i j : Axis) (p : Event) :=
  N p*b p^3 * matter Λ (chart N b) p i j / chart N b p i i

lemma bianchi_rhs {N b : ScalarField} {p : Event} (n : Reg N p) (v : Reg b p)
    (Λ : ℝ) (j : Axis) :
    bulk Λ N b j p + ∑ i : Fin 3, correction N b (some i) j p =
      N p*b p^3*(-rhoF Λ N b p * ld N p j + stress Λ N b p * ld b p j) := by
  have a := hamiltonian n v Λ
  change b p^2*(rhoF Λ N b p + Λ - 3*expansion N b p^2) = -(∑ i : Fin 3, cEntry b (some i) p) at a
  have d := trace_pressure n v Λ
  unfold bulk correction
  simp only [← Finset.mul_sum,Finset.sum_add_distrib, ← Finset.sum_mul] at d ⊢
  linear_combination N p*b p*ld N p j*a - b p*ld b p j*d

lemma energy_repr {N b : ScalarField} {p : Event} (n : Reg N p) (v : Reg b p) (Λ : ℝ) :
    weightT Λ N b none none p =
      timeMain Λ N b p + ∑ i : Fin 3, energyFlux N b (some i) p := by
  have a := hamiltonian n v Λ
  change b p^2*(rhoF Λ N b p + Λ - 3*expansion N b p^2) = -(∑ i : Fin 3, cEntry b (some i) p) at a
  rw [weightT,show chart N b p none none = -(N p^2) by simp [chart],
    show N p*b p^3 * matter Λ (chart N b) p none none / -(N p^2) =
      -(N p*b p^3)*rhoF Λ N b p by unfold rhoF; ring]
  unfold timeMain energyFlux
  rw [← Finset.mul_sum]
  linear_combination -N p*b p*a

lemma space_repr {N b : ScalarField} {p : Event} (n : Reg N p) (v : Reg b p)
    (Λ : ℝ) (i j : Fin 3) :
    weightT Λ N b (some i) (some j) p = offFlux N b (some i) (some j) p +
      if i=j then spaceMain Λ N b p + ∑ k : Fin 3, diagFlux N b (some k) p else 0 := by
  have bp := v.pos
  have e : weightT Λ N b (some i) (some j) p = b p*(N p*matter Λ (chart N b) p (some i) (some j)) := by
    rw [weightT,show chart N b p (some i) (some i) = b p^2 by simp [chart]]
    field_simp
  rw [e,pressure n v]
  unfold offFlux diagFlux spaceMain
  rw [← Finset.mul_sum]
  split <;> ring

lemma dsum {ι : Type} [Fintype ι] {G : ι → ScalarField} {p : Event} (d : Axis)
    (h : ∀ i, DifferentiableAt ℝ (G i) p) :
    coordD d (fun q => ∑ i, G i q) p = ∑ i, coordD d (G i) p :=
  (Jet.sum (G := G) (d := d) (v := fun i => coordD d (G i) p)
    (fun i => ⟨h i,rfl⟩)).2

lemma dadd {f g : ScalarField} {p : Event} (d : Axis)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    coordD d (fun q => f q + g q) p = coordD d f p + coordD d g p :=
  ((show Jet p d f _ from ⟨hf,rfl⟩).add (show Jet p d g _ from ⟨hg,rfl⟩)).2

lemma bianchi_time {N b : ScalarField} {p : Event} (n : Third N p) (v : Third b p) (Λ : ℝ) :
    (∑ i, coordD i (weightT Λ N b i none) p) =
      bulk Λ N b none p + ∑ i : Fin 3, correction N b (some i) none p := by
  have e : weightT Λ N b none none =ᶠ[𝓝 p]
      fun q => timeMain Λ N b q + ∑ i : Fin 3, energyFlux N b (some i) q := by
    filter_upwards [n.toReg.near,v.toReg.near] with q hn hv using energy_repr hn hv Λ
  have f (i : Fin 3) : weightT Λ N b (some i) none =ᶠ[𝓝 p] momentumFlux N b (some i) := by
    filter_upwards [n.toReg.near,v.toReg.near] with q hn hv
    rw [weightT,(momentum hn hv Λ i).2,show chart N b q (some i) (some i) = b q^2 by simp [chart],
      momentumFlux]
    have := hv.pos
    field_simp
  have a : DifferentiableAt ℝ (timeMain Λ N b) p :=
    (v.diff.pow 3).mul (n.diff.mul ((differentiableAt_const _).sub
      ((differentiableAt_const _).mul ((rate_jet n.toReg v.toReg none).1.pow 2))))
  have g (i : Fin 3) : DifferentiableAt ℝ (energyFlux N b (some i)) p :=
    (n.diff.mul v.diff).mul (((differentiableAt_const _).mul (v.jet3 none (some i) (some i)).1).add
      ((v.jet2 none (some i)).1.pow 2))
  rw [Fintype.sum_option,coord_congr e, dadd _ a (DifferentiableAt.fun_sum (fun i _ => g i)),
    dsum (G := fun i => energyFlux N b (some i)) _ g,time_main n.toReg v.toReg,add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [coord_congr (f i), time_corr n v]

lemma bianchi_space {N b : ScalarField} {p : Event} (n : Third N p) (v : Third b p)
    (Λ : ℝ) (j : Fin 3) :
    (∑ i, coordD i (weightT Λ N b i (some j)) p) =
      bulk Λ N b (some j) p + ∑ i : Fin 3, correction N b (some i) (some j) p := by
  have e : weightT Λ N b none (some j) =ᶠ[𝓝 p] timeMixed N b (some j) := by
    filter_upwards [n.toReg.near,v.toReg.near] with q hn hv
    rw [weightT,(momentum hn hv Λ j).1,show chart N b q none none = -(N q^2) by simp [chart],
      timeMixed]
    have := hn.pos
    field_simp
  have a : DifferentiableAt ℝ (spaceMain Λ N b) p :=
    (v.diff.pow 3).mul ((n.diff.mul ((differentiableAt_const _).sub
      ((differentiableAt_const _).mul ((rate_jet n.toReg v.toReg none).1.pow 2)))).sub
      ((differentiableAt_const _).mul (rate_jet2 n v none none).1))
  have g (i : Fin 3) : DifferentiableAt ℝ (diagFlux N b (some i)) p :=
    (n.diff.mul v.diff).mul (((v.jet3 none (some i) (some i)).1.add
      (n.jet3 none (some i) (some i)).1).add ((n.jet2 none (some i)).1.pow 2))
  have d : DifferentiableAt ℝ (offFlux N b (some j) (some j)) p := by
    have u := (v.jet2 none (some j)).1
    have w := (n.jet2 none (some j)).1
    exact (n.diff.mul v.diff).mul (((((((v.jet3 none (some j) (some j)).1.neg.sub
      (n.jet3 none (some j) (some j)).1).sub (w.mul w)).add (u.mul u)).add (u.mul w)).add (u.mul w)))
  have f (i : Fin 3) : coordD (some i) (weightT Λ N b (some i) (some j)) p =
      coordD (some i) (offFlux N b (some i) (some j)) p +
      if i=j then coordD (some j) (spaceMain Λ N b) p +
        ∑ k : Fin 3, coordD (some j) (diagFlux N b (some k)) p else 0 := by
    have h : weightT Λ N b (some i) (some j) =ᶠ[𝓝 p] fun q =>
        offFlux N b (some i) (some j) q +
        if i=j then spaceMain Λ N b q + ∑ k : Fin 3, diagFlux N b (some k) q else 0 := by
      filter_upwards [n.toReg.near,v.toReg.near] with q hn hv using space_repr hn hv Λ i j
    rw [coord_congr h]
    by_cases ij : i=j
    · subst i
      simp only [ite_true]
      have z := DifferentiableAt.fun_sum (u := Finset.univ) (fun i _ => g i)
      rw [dadd _ d (show DifferentiableAt ℝ (fun q => spaceMain Λ N b q + ∑ k, diagFlux N b (some k) q) p from a.add z), dadd _ a z, dsum (G := fun i => diagFlux N b (some i)) _ g]
    · simp [ij]
  rw [Fintype.sum_option,coord_congr e]
  simp only [f,Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← space_corr n v, ← space_main n v]
  ring

lemma bianchi {N b : ScalarField} {p : Event} (n : Third N p) (v : Third b p)
    (Λ : ℝ) (j : Axis) :
    (∑ i, coordD i (weightT Λ N b i j) p) =
      N p*b p^3*(-rhoF Λ N b p * ld N p j + stress Λ N b p * ld b p j) := by
  rw [← bianchi_rhs n.toReg v.toReg]
  cases j
  · exact bianchi_time n v Λ
  · exact bianchi_space n v Λ _

/-! ## Dust current and rest mass

Contract the conservation law with the velocity and differentiate its unit norm. The resulting
identity does not divide by the density.
-/

def entry (N b : ScalarField) (i : Axis) (p : Event) := chart N b p i i
def lower (N b : ScalarField) (U : Event → Axis → ℝ) (i : Axis) (p : Event) :=
  entry N b i p * U p i

def current (N b μ : ScalarField) (U : Event → Axis → ℝ) (i : Axis) (p : Event) :=
  N p*b p^3*μ p*U p i

lemma entry_time (N b : ScalarField) : entry N b none = fun p => -(N p^2) := by
  funext p; simp [entry,chart]
lemma entry_space (N b : ScalarField) (i : Fin 3) : entry N b (some i) = fun p => b p^2 := by
  funext p; simp [entry,chart]

structure DustFlow (l r Λ : ℝ) (N b μ : ScalarField) (U : Event → Axis → ℝ) : Prop where
  sm : SmoothPeriodic μ
  vel : ∀ i, SmoothPeriodic (fun p => U p i)
  pos : ∀ t ∈ Set.Icc l r, ∀ x, 0 ≤ μ (t,x) ∧ 0 < U (t,x) none
  unit : ∀ t ∈ Set.Icc l r, ∀ x, ∑ i, U (t,x) i * lower N b U i (t,x) = -1
  mat : ∀ t ∈ Set.Icc l r, ∀ x i j, matter Λ (chart N b) (t,x) i j =
    μ (t,x)*lower N b U i (t,x)*lower N b U j (t,x)

lemma dust_flow {l r Λ : ℝ} {N b : ScalarField} (d : IsDust l r Λ (chart N b)) :
    ∃ μ U, DustFlow l r Λ N b μ U := by
  obtain ⟨μ,U,sm,vel,h⟩ := d
  refine ⟨μ,U,sm,vel,fun t ht x => ⟨(h t ht x).1,(h t ht x).2.1⟩,?_,?_⟩
  · intro t ht x
    have e := (h t ht x).2.2.1
    simp [pairing,chart,Matrix.diagonal_apply,ite_mul] at e
    simpa [lower,entry,chart,mul_comm,mul_left_comm,mul_assoc] using e
  · intro t ht x i j
    rw [(h t ht x).2.2.2 i j]
    simp [lower,entry,chart,Matrix.diagonal_apply,ite_mul]

lemma entry_diff {N b : ScalarField} {p : Event} (n : Reg N p) (v : Reg b p) (i : Axis) :
    DifferentiableAt ℝ (entry N b i) p := by
  cases i
  · rw [entry_time]; exact (n.diff.pow 2).neg
  · rw [entry_space]; exact v.diff.pow 2

lemma entry_ne {N b : ScalarField} {p : Event} (n : Reg N p) (v : Reg b p) (i : Axis) :
    entry N b i p ≠ 0 := by
  cases i <;> simp [entry,chart,n.pos.ne',v.pos.ne']

lemma interior {l r t : ℝ} (ht : t ∈ Set.Ioo l r) (x : Space) :
    ∀ᶠ p : Event in 𝓝 (t,x), p.1 ∈ Set.Icc l r :=
  continuous_fst.continuousAt.eventually (Icc_mem_nhds ht.1 ht.2)

namespace DustFlow
variable {l r Λ t : ℝ} {N b μ : ScalarField} {U : Event → Axis → ℝ}
  (d : DustFlow l r Λ N b μ U)
include d

lemma vdiff (p : Event) (i : Axis) : DifferentiableAt ℝ (fun q => U q i) p :=
  ((d.vel i).1 1).differentiable (by norm_num) _

lemma curr_cd {p : Event} (n : Reg N p) (v : Reg b p) (i : Axis) :
    ContDiffAt ℝ 1 (current N b μ U i) p :=
  (((n.cd.mul (v.cd.pow 3)).of_le (by norm_num)).mul
    (d.sm.1 1).contDiffAt).mul ((d.vel i).1 1).contDiffAt

lemma unit_der {x : Space} (ht : t ∈ Set.Ioo l r) (n : Reg N (t,x)) (v : Reg b (t,x))
    (i : Axis) :
    (∑ j, U (t,x) j * coordD i (lower N b U j) (t,x)) =
      ∑ j, U (t,x) j^2 * coordD i (entry N b j) (t,x)/2 := by
  let p := (t,x)
  let H := fun j q => U q j * lower N b U j q
  have e : (fun q => ∑ j, H j q) =ᶠ[𝓝 p] fun _ => -1 := by
    filter_upwards [interior ht x] with q hq using d.unit q.1 hq q.2
  have u (j) : Jet p i (fun q => U q j) (coordD i (fun q => U q j) p) := ⟨d.vdiff _ _,rfl⟩
  have g (j) : Jet p i (entry N b j) (coordD i (entry N b j) p) := ⟨entry_diff n v j,rfl⟩
  have z : (∑ j, coordD i (H j) p) = 0 := by
    rw [← dsum (G := H) i (fun j => ((u j).mul ((g j).mul (u j))).1), coord_congr e]
    exact (Jet.const p i _).2
  have k (j) : U p j * coordD i (lower N b U j) p =
      U p j^2 * coordD i (entry N b j) p/2 + (1/2)*coordD i (H j) p := by
    unfold H lower
    rw [((u j).mul ((g j).mul (u j))).2,((g j).mul (u j)).2]
    ring
  change (∑ j, U p j * coordD i (lower N b U j) p) = _
  simp only [k, Finset.sum_add_distrib, ← Finset.mul_sum,z,mul_zero,add_zero]
  rfl

lemma wt_eq {x : Space} (ht : t ∈ Set.Icc l r) (n : Reg N (t,x)) (v : Reg b (t,x))
    (i j : Axis) : weightT Λ N b i j (t,x) =
      current N b μ U i (t,x) * lower N b U j (t,x) := by
  rw [weightT,d.mat t ht]
  change _ / entry N b i (t,x) = _
  unfold current lower
  have e := entry_ne n v i
  field_simp

lemma rhs {x : Space} (ht : t ∈ Set.Icc l r) (n : Reg N (t,x)) (v : Reg b (t,x))
    (i : Axis) :
    -rhoF Λ N b (t,x)*ld N (t,x) i + stress Λ N b (t,x)*ld b (t,x) i =
      μ (t,x) * ∑ j, U (t,x) j^2*coordD i (entry N b j) (t,x)/2 := by
  have np := n.pos
  have bp := v.pos
  have a : coordD i (entry N b none) (t,x) = -(2*N (t,x)*(N (t,x)*ld N (t,x) i)) := by
    have e := ((Jet.const (t,x) i (-1)).mul (n.jet i).sq).2
    rw [entry_time]
    simpa using e
  have q (j) : coordD i (entry N b (some j)) (t,x) = 2*b (t,x)*(b (t,x)*ld b (t,x) i) := by
    rw [entry_space]; exact (v.jet i).sq.2
  simp only [rhoF,stress,d.mat t ht,Fintype.sum_option,Fin.sum_univ_three,a,q,lower]
  simp only [
    entry_time,entry_space]
  field_simp

lemma current_div {x : Space} (ht : t ∈ Set.Ioo l r) (n : Third N (t,x)) (v : Third b (t,x)) :
    (∑ i, coordD i (current N b μ U i) (t,x)) = 0 := by
  let p := (t,x)
  let J := current N b μ U
  let V := lower N b U
  let D := fun i => coordD i (J i) p
  let R := fun i => ∑ j, U p j^2 * coordD i (entry N b j) p / 2
  have h := Set.Ioo_subset_Icc_self ht
  have eq (i j) : coordD i (weightT Λ N b i j) p =
      D i * V j p + J i p * coordD i (V j) p := by
    have e : weightT Λ N b i j =ᶠ[𝓝 p] fun q => J i q * V j q := by
      filter_upwards [interior ht x,n.toReg.near,v.toReg.near] with q hq nq vq
      exact d.wt_eq hq nq vq i j
    rw [coord_congr e]
    have a : Jet p i (J i) (D i) :=
      ⟨(d.curr_cd n.toReg v.toReg i).differentiableAt (by norm_num),rfl⟩
    have b' : Jet p i (V j) (coordD i (V j) p) :=
      ⟨(entry_diff n.toReg v.toReg j).mul (d.vdiff _ _),rfl⟩
    exact (a.mul b').2
  have k (j) : (∑ i, U p j*(D i * V j p + J i p * coordD i (V j) p)) = J j p*R j := by
    simp only [← eq, ← Finset.mul_sum]
    unfold p
    rw [bianchi n v, d.rhs h n.toReg v.toReg]
    unfold J R current
    ring
  have w := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => k j)
  rw [Finset.sum_comm] at w
  have l (i) : (∑ j, U p j*(D i * V j p + J i p * coordD i (V j) p)) =
      -D i + J i p * R i := by
    have a : (∑ j, U p j * V j p) = -1 := d.unit t h x
    have e : (∑ j, U p j * coordD i (V j) p) = R i := d.unit_der ht n.toReg v.toReg i
    rw [← e, show -D i = D i * (∑ j, U p j * V j p) by rw [a]; ring,
      Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [l,Finset.sum_add_distrib,Finset.sum_neg_distrib] at w
  change (∑ i, D i) = 0
  linarith
end DustFlow

lemma const_interval {l r : ℝ} {f : ℝ → ℝ}
    (cf : ContinuousOn f (Set.Icc l r))
    (df : ∀ t ∈ Set.Ioo l r, HasDerivAt f 0 t)
    {t : ℝ} (ht : t ∈ Set.Icc l r) : f t = f l := by
  rcases ht.1.eq_or_lt with e|e
  · rw [e]
  obtain ⟨s,hs,d⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) e
    (cf.mono (Set.Icc_subset_Icc le_rfl ht.2)) (fun x hx =>
      df _ ⟨hx.1,hx.2.trans_le ht.2⟩)
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp d.symm).resolve_right (sub_pos.mpr e).ne')

def restMass (N b μ : ScalarField) (U : Event → Axis → ℝ) (t : ℝ) :=
  ∫ x in cell, current N b μ U none (t,x)

namespace DustFlow
variable {l r Λ t K h : ℝ} {N b μ : ScalarField} {U : Event → Axis → ℝ}
    {a : ℝ → ℝ} (d : DustFlow l r Λ N b μ U) (s : Slab l r Λ K h a N b)
include d s

lemma mass_const (third : ∀ t ∈ Set.Ioo l r, ∀ x, Third N (t,x) ∧ Third b (t,x))
    (ht : t ∈ Set.Icc l r) : restMass N b μ U t = restMass N b μ U l := by
  have j (y) (hy : y ∈ Set.Icc l r) (i) (x) := d.curr_cd (s.nreg y hy x) (s.breg y hy x) i
  have hd (y) (hy : y ∈ Set.Icc l r) := time_integral (j y hy none)
  apply const_interval (f := restMass N b μ U)
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt) _ ht
  intro y hy
  have hx := Set.Ioo_subset_Icc_self hy
  have e (i : Fin 3) : Period (current N b μ U (some i)) := by
    intro p k
    unfold current
    rw [s.nper p k,s.bper p k]
    rcases p with ⟨t,x⟩
    have a := (d.vel (some i)).2 t x k
    simp [axisVector,d.sm.2,a]
  have f := cell_div y (fun i => current N b μ U (some i)) (fun i => j y hx (some i)) e
  have z (x : Space) : coordD none (current N b μ U none) (y,x) =
      -∑ i : Fin 3, coordD (some i) (current N b μ U (some i)) (y,x) := by
    have k := d.current_div hy (third y hy x).1 (third y hy x).2
    rw [Fintype.sum_option] at k
    exact eq_neg_of_add_eq_zero_left k
  have g := hd y hx
  simp only [z,integral_neg,f,neg_zero] at g
  exact g

lemma slice_id (ht : t ∈ Set.Icc l r) (x : Space) :
    let g := N (t,x)*U (t,x) none
    1 ≤ g ∧ rhoF Λ N b (t,x) = μ (t,x)*g^2 ∧
      stress Λ N b (t,x) = μ (t,x)*(g^2-1) := by
  have n := (s.nreg t ht x).pos
  have b0 := s.bp ht x
  have a := d.unit t ht x
  simp only [Fintype.sum_option,lower,entry_time,entry_space] at a
  have e : (N (t,x)*U (t,x) none)^2-1 =
      ∑ i : Fin 3, b (t,x)^2*U (t,x) (some i)^2 := by
    simp only [Fin.sum_univ_three] at a ⊢
    linarith
  refine ⟨?_,?_,?_⟩
  · have p : 0 ≤ ∑ i : Fin 3, b (t,x)^2*U (t,x) (some i)^2 :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    nlinarith [mul_pos n (d.pos t ht x).2]
  · simp only [rhoF,d.mat t ht,lower,entry_time]
    field_simp
  · simp only [stress,d.mat t ht,lower,entry_space,e,Fin.sum_univ_three]
    field_simp

lemma mass_cmp (ht : t ∈ Set.Icc l r) :
    let E := ∫ x in cell, rhoF Λ N b (t,x)*b (t,x)^3
    let S := ∫ x in cell, stress Λ N b (t,x)*b (t,x)^3
    let R := restMass N b μ U t
    0 ≤ E-R ∧ E-R ≤ S ∧ S ≤ 2*(E-R) := by
  let g := fun x => N (t,x)*U (t,x) none
  let E := fun x => rhoF Λ N b (t,x)*b (t,x)^3
  let S := fun x => stress Λ N b (t,x)*b (t,x)^3
  let R := fun x => current N b μ U none (t,x)
  have cm := slice_cont (F := μ) (t := t) fun x => (d.sm.1 1).continuous.continuousAt
  have cb := slice_cont (F := b) (t := t) fun x => (s.breg t ht x).cd.continuousAt
  have cg : Continuous g := (slice_cont (F := N) (t := t) fun x =>
    (s.nreg t ht x).cd.continuousAt).mul (slice_cont (F := fun p => U p none)
      (t := t) fun x => (d.vdiff _ _).continuousAt)
  have cy : Continuous (fun x => μ (t,x)*b (t,x)^3) := cm.mul (cb.pow 3)
  have e (x) : E x = μ (t,x)*b (t,x)^3*g x^2 := by
    unfold E g; rw [(d.slice_id s ht x).2.1]; ring
  have f (x) : S x = μ (t,x)*b (t,x)^3*(g x^2-1) := by
    unfold S g; rw [(d.slice_id s ht x).2.2]; ring
  have r (x) : R x = μ (t,x)*b (t,x)^3*g x := by unfold R current g; ring
  have ei : IntegrableOn E cell := by rw [funext e]; exact cell_int (cy.mul (cg.pow 2))
  have si : IntegrableOn S cell := by rw [funext f]; exact cell_int (cy.mul ((cg.pow 2).sub continuous_const))
  have ri : IntegrableOn R cell := by rw [funext r]; exact cell_int (cy.mul cg)
  have q (x) : R x ≤ E x ∧ E x-R x ≤ S x ∧ S x ≤ 2*(E x-R x) := by
    rw [e,f,r]
    have gp : 1 ≤ g x := (d.slice_id s ht x).1
    have p := mul_nonneg (d.pos t ht x).1 (pow_pos (s.bp ht x) 3).le
    exact ⟨mul_le_mul_of_nonneg_left (by nlinarith) p,
      by linarith only [mul_le_mul_of_nonneg_left gp p],
      by linarith only [mul_nonneg p (sq_nonneg (g x-1))]⟩
  have eq := integral_sub ei ri
  have z := integral_mono (ei.sub ri) si (fun x => (q x).2.1)
  have g' := integral_mono si ((ei.sub ri).const_mul 2) (fun x => (q x).2.2)
  rw [integral_const_mul] at g'
  change (∫ x in cell, E x-R x) ≤ _ at z
  change _ ≤ 2*(∫ x in cell, E x-R x) at g'
  rw [eq] at z g'
  exact ⟨sub_nonneg.mpr (integral_mono ri ei (fun x => (q x).1)),z,g'⟩
end DustFlow

/-! ## Integrated dust equations

Keep the integrals unnormalized so that differentiating the weighted deviation introduces a
spatial divergence with zero integral.
-/

def rawV (b : ScalarField) (t : ℝ) := ∫ x in cell, b (t,x)^3
def rawF (a : ℝ → ℝ) (N b : ScalarField) (t : ℝ) := ∫ x in cell, weighted a N b (t,x)
def rawZ (a : ℝ → ℝ) (b : ScalarField) (t : ℝ) := ∫ x in cell, volGap a b (t,x)
def rawD (a : ℝ → ℝ) (N b : ScalarField) (t : ℝ) :=
  ∫ x in cell, coordD none (weighted a N b) (t,x)
def rawZ' (a : ℝ → ℝ) (b : ScalarField) (t : ℝ) :=
  ∫ x in cell, coordD none (volGap a b) (t,x)
def rawE (Λ : ℝ) (N b : ScalarField) (t : ℝ) := ∫ x in cell, rhoF Λ N b (t,x)*b (t,x)^3
def rawS (Λ : ℝ) (N b : ScalarField) (t : ℝ) := ∫ x in cell, stress Λ N b (t,x)*b (t,x)^3
def rawSq (a : ℝ → ℝ) (N b : ScalarField) (t : ℝ) :=
  ∫ x in cell, deviation a N b (t,x)^2*b (t,x)^3
def rawN (N b : ScalarField) (t : ℝ) :=
  (∫ x in cell, expansion N b (t,x)*b (t,x)^3)/rawV b t
def mismatch (Λ : ℝ) (a : ℝ → ℝ) (N b : ScalarField) (t : ℝ) :=
  rawE Λ N b t - (3*hubble a t^2-Λ)*rawV b t - 6*hubble a t*rawF a N b t

lemma unnorm {f : Space → ℝ} (h : Continuous f) : Moment 1 f (∫ x in cell, f x) :=
  ⟨cell_int h, by rw [mul_one]⟩

lemma slice_rawV (a : ℝ → ℝ) (Ψ : ScalarField) (t : ℝ) :
    sliceVolume a Ψ t = rawV (spatialScale a Ψ) t := by
  simp [sliceVolume,sliceIntegral,rawV]

namespace Slab
variable {l r Λ K h t : ℝ} {a : ℝ → ℝ} {N b : ScalarField} (u : Slab l r Λ K h a N b)
include u

lemma cb (ht : t ∈ Set.Icc l r) : Continuous (fun x => b (t,x)) :=
  slice_cont (F := b) fun x => (u.breg t ht x).cd.continuousAt

lemma cv (ht : t ∈ Set.Icc l r) : Continuous (fun x => deviation a N b (t,x)) :=
  slice_cont (F := deviation a N b) fun x => (u.devreg ht x).continuousAt

lemma cρ (ht : t ∈ Set.Icc l r) : Continuous (fun x => rhoF Λ N b (t,x)) := by
  have e (x) : rhoF Λ N b (t,x) =
      (chargeF Λ N b (t,x) - gradSq b (t,x))/b (t,x)^2 := by
    rw [chargeF,add_sub_cancel_right,mul_div_cancel_left₀ _ (pow_ne_zero _ (u.bp ht x).ne')]
  simp only [e]
  exact ((u.charge_cont ht).sub (grad_cont (u.breg t ht))).div ((u.cb ht).pow 2)
    (fun x => pow_ne_zero _ (u.bp ht x).ne')

lemma vol_bounds (ht : t ∈ Set.Icc l r) :
    0 < rawV b t ∧ 1 ≤ K^3*rawV b t ∧ rawV b t ≤ K^3 ∧ |rawV b t-a t^3| ≤ 6*K^3*h := by
  have c : Continuous (fun x => b (t,x)^3) := (u.cb ht).pow 3
  have j := unnorm c
  have const (y : ℝ) : Moment 1 (fun _ => y) y :=
    ⟨cell_int continuous_const, by rw [cell_const,mul_one]⟩
  have m : 1 ≤ K^3*rawV b t := (const 1).le (j.scale (K^3)) zero_lt_one (by
    intro x; rw [← mul_pow]; exact one_le_pow₀ (u.blower ht x))
  exact ⟨pos_of_mul_pos_right (zero_lt_one.trans_le m) (pow_pos u.kp 3).le,m,
    j.le (const _) zero_lt_one (fun x => pow_le_pow_left₀ (u.bp ht x).le (u.bupper ht x) _),
    (j.sub (const _)).abs_le' (const _) zero_lt_one (u.cube_close ht)⟩

lemma rawF_eq (ht : t ∈ Set.Icc l r) :
    rawF a N b t = (rawN N b t-hubble a t)*rawV b t := by
  have d := slice_cont (F := expansion N b) (t := t) fun x =>
    (expansion_cd (u.nreg t ht x) (u.breg t ht x)).continuousAt
  rw [rawN,sub_mul,div_mul_cancel₀ _ (u.vol_bounds ht).1.ne']
  unfold rawF rawV
  have e : Continuous (fun x => expansion N b (t,x)*b (t,x)^3) := d.mul ((u.cb ht).pow 3)
  have f : Continuous (fun x => hubble a t*b (t,x)^3) := continuous_const.mul ((u.cb ht).pow 3)
  rw [← integral_const_mul,← integral_sub (cell_int e) (cell_int f)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [weighted,deviation]
  ring

lemma flux_zero (ht : t ∈ Set.Icc l r) :
    Moment 1 (fun x => fluxDiv N b (t,x)) 0 := by
  have e (i : Fin 3) : Period (lapseFlux N b i) := by
    have w : Period (logF N) := fun p j => congrArg Real.log (u.nper p j)
    intro p j
    unfold lapseFlux ld
    rw [u.bper p j,u.nper p j,w.coord _ p j]
  have d (i : Fin 3) (x) : ContDiffAt ℝ 1 (lapseFlux N b i) (t,x) :=
    ((u.breg t ht x).cd.of_le (by norm_num)).mul (((u.nreg t ht x).cd.of_le
      (by norm_num)).mul (ld_cd (u.nreg t ht x) _))
  have c (i : Fin 3) : Continuous (fun x => coordD (some i) (lapseFlux N b i) (t,x)) :=
    slice_cont (F := coordD (some i) (lapseFlux N b i)) fun x =>
      (coord_cd (m := 0) (by simpa using d i x) _).continuousAt
  exact ⟨cell_int (continuous_finsetSum _ (fun i _ => c i)),by
    rw [zero_mul]; exact cell_div t (lapseFlux N b) d e⟩

lemma rawder (ht : t ∈ Set.Icc l r) :
    HasDerivAt (rawF a N b) (rawD a N b t) t ∧ HasDerivAt (rawZ a b) (rawZ' a b t) t :=
  ⟨time_integral (u.weight_reg ht),time_integral (u.gap_reg ht)⟩

lemma sq_pos (ht : t ∈ Set.Icc l r) : 0 ≤ rawSq a N b t :=
  integral_nonneg fun x => mul_nonneg (sq_nonneg _) (pow_pos (u.bp ht x) 3).le

lemma rawZ_bd (ht : t ∈ Set.Icc l r) : |rawZ a b t| ≤ 2*K^3*h := by
  have c := slice_cont (F := volGap a b) (t := t) fun x => (u.gap_reg ht x).continuousAt
  have g := unnorm c
  have p : Moment 1 (fun _ => 2*K^3*h) (2*K^3*h) :=
    ⟨cell_int continuous_const, by rw [cell_const,mul_one]⟩
  refine g.abs_le' p zero_lt_one (fun x => ?_)
  simp only [volGap,abs_div,abs_of_pos (by norm_num : (0:ℝ)<3)]
  linarith [u.cube_close ht x]

end Slab

def gapK (K : ℝ) := 2*K^3*(1+K)+6*K^4
def sourceK (K : ℝ) := 8+6*K^2+K

namespace Slab
variable {l r Λ K h t : ℝ} {a : ℝ → ℝ} {N b : ScalarField} (u : Slab l r Λ K h a N b)
include u

lemma gap_deriv (ht : t ∈ Set.Icc l r) :
    |rawZ' a b t - rawF a N b t| ≤ gapK K*h*(2+K^3*rawSq a N b t) := by
  have d := unnorm (test_cont (u.gap_reg ht))
  have f := unnorm (slice_cont (F := weighted a N b) (t := t)
    (fun x => (u.weight_reg ht x).continuousAt))
  have sq : Moment 1 (fun x => deviation a N b (t,x)^2*b (t,x)^3) (rawSq a N b t) :=
    unnorm (((u.cv ht).pow 2).mul ((u.cb ht).pow 3))
  have c : Moment 1 (fun _ => 2) 2 := ⟨cell_int continuous_const,by rw [cell_const,mul_one]⟩
  refine (d.sub f).abs_le' ((c.add (sq.scale (K^3))).scale (gapK K*h)) zero_lt_one ?_
  intro x
  have k := u.kp
  have hh := u.small
  have ax : 1 ≤ K^3*b (t,x)^3 := by rw [← mul_pow]; exact one_le_pow₀ (u.blower ht x)
  have m := mul_le_mul_of_nonneg_left ax (sq_nonneg (deviation a N b (t,x)))
  apply (u.gap_est ht x).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith [sq_abs (deviation a N b (t,x)),sq_nonneg (|deviation a N b (t,x)|-1)]

lemma source_bound (ht : t ∈ Set.Icc l r) (x : Space) :
    |3*expansion N b (t,x)*deviation a N b (t,x)-expansion N b (t,x)^2 -
      normalRic N b (t,x)/3| ≤
      sourceK K*(1+deviation a N b (t,x)^2)+rhoF Λ N b (t,x) := by
  have k := u.kp
  have r := abs_le.mp ((ric_bound (u.nreg t ht x) (u.breg t ht x) (u.dom t ht x)).trans
    (add_le_add le_rfl u.bg.cosm))
  let y := expansion N b (t,x)
  let z := deviation a N b (t,x)
  have e : y^2 ≤ 2*z^2+2*K^2 := u.exp_bd ht x
  change |3*y*z-y^2-_| ≤ sourceK K*(1+z^2)+_
  unfold sourceK
  apply abs_le.mpr
  constructor <;> linarith only [e,r.1,r.2, u.rho_pos ht x,k,sq_nonneg K,
    sq_nonneg (y-z),sq_nonneg (y+z),sq_nonneg z,sq_nonneg y,
    show 0 ≤ (6*K^2+K)*z^2 by positivity]

lemma point_error (hp : DustBackground l r Λ a) (ht : t ∈ Set.Icc l r) (x : Space) :
    |coordD none (weighted a N b) (t,x) - (1/3)*fluxDiv N b (t,x) +
      (1/6)*(stress Λ N b (t,x)*b (t,x)^3) -
      2*(deviation a N b (t,x)^2*b (t,x)^3) +
      (1/6)*(rhoF Λ N b (t,x)*b (t,x)^3 -
        (3*hubble a t^2-Λ)*b (t,x)^3 - 6*hubble a t*weighted a N b (t,x))| ≤
      2*h*(sourceK K*(b (t,x)^3+deviation a N b (t,x)^2*b (t,x)^3)+
        rhoF Λ N b (t,x)*b (t,x)^3) := by
  have hd : deriv (hubble a) t = (Λ-3*hubble a t^2)/2 := by linarith [hp t ht]
  have w := u.weightD ht x
  rw [slice_flux (u.breg t ht) (u.nreg t ht)] at w
  let y := expansion N b (t,x)
  let z := deviation a N b (t,x)
  let V := b (t,x)^3
  have vp := pow_pos (u.bp ht x) 3
  have az : weighted a N b (t,x) = V*z := rfl
  have v := mul_le_mul (u.nc t ht x) (u.source_bound ht x) (abs_nonneg _) (by linarith [u.small])
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right v vp.le).trans (by apply le_of_eq; ring))
  conv_rhs => rw [← abs_of_pos vp, ← abs_mul, ← abs_mul]
  congr 1
  rw [show (1:ℝ)/3*fluxDiv N b (t,x) = fluxDiv N b (t,x)/3 by ring,w,hd,az,
    trace_eq (u.nreg t ht x) (u.breg t ht x) Λ]
  unfold V z deviation
  simp only
  ring

end Slab

def reference (Λ : ℝ) (a : ℝ → ℝ) (t : ℝ) := (3*hubble a t^2-Λ)*a t^3
def misK (K C : ℝ) := (3*C+3*C^2)*K^3
def massK (K C : ℝ) := misK K C + (3*K^2+K)*6*K^3
def enK (K C : ℝ) := misK K C + (3*K^2+K)*K^3 + 6*K*(C*K^3)
def coefD (K C : ℝ) :=
  1 + 2*K^3 + gapK K*(2+K^3*C) + massK K C + 6*K +
    (2*(sourceK K*(K^3+C)+enK K C)+2*C+misK K C/6)

structure DustEst (l r h D m m₀ : ℝ) (F Z F' Z' E S : ℝ → ℝ) : Prop where
  dp : 0 < D
  hp : 0 ≤ h
  lr : l < r
  df : ∀ t ∈ Set.Icc l r, HasDerivAt F (F' t) t
  dz : ∀ t ∈ Set.Icc l r, HasDerivAt Z (Z' t) t
  z : ∀ t ∈ Set.Icc l r, |Z t| ≤ D*h
  z' : ∀ t ∈ Set.Icc l r, |Z' t-F t| ≤ D*h
  f' : ∀ t ∈ Set.Icc l r, |F' t+S t/6| ≤ D*h
  energy : ∀ t ∈ Set.Icc l r, |E t-m₀| ≤ D*(h+|F t|)
  mass : ∀ t ∈ Set.Icc l r, 0 ≤ E t-m ∧ E t-m ≤ S t ∧ S t ≤ 2*(E t-m)

structure SliceEst (Λ h C : ℝ) (a : ℝ → ℝ) (N b : ScalarField) (t : ℝ) : Prop where
  sq : rawSq a N b t ≤ C*h
  rate : |rawN N b t-hubble a t| ≤ C*Real.sqrt h
  den : (rawE Λ N b t/rawV b t+Λ)/3 - rawN N b t^2 ∈ Set.Icc 0 (C*h)

namespace Slab
variable {l r Λ K h t : ℝ} {a : ℝ → ℝ} {N b : ScalarField} (u : Slab l r Λ K h a N b)
include u

lemma hub_bound (ht : t ∈ Set.Icc l r) : |3*hubble a t^2-Λ| ≤ 3*K^2+K := by
  have e := pow_le_pow_left₀ (abs_nonneg _) (u.bg.rate t ht) 2
  rw [sq_abs] at e
  apply abs_le.mpr
  constructor <;> linarith [sq_nonneg (hubble a t),(abs_le.mp u.bg.cosm).1,(abs_le.mp u.bg.cosm).2]

lemma ref_const (hp : DustBackground l r Λ a) (ht : t ∈ Set.Icc l r) :
    reference Λ a t = reference Λ a l := by
  have d (x) (hx : x ∈ Set.Icc l r) : HasDerivAt (reference Λ a) 0 x := by
    have c := ((u.hubreg hx).differentiableAt (by norm_num)).hasDerivAt
    convert ((((c.pow 2).const_mul 3).sub_const Λ).mul ((u.da hx).pow 3)) using 1 <;> try rfl
    rw [show deriv (hubble a) x = (Λ-3*hubble a x^2)/2 by linarith [hp x hx]]
    norm_num
    ring
  exact const_interval (fun x hx => (d x hx).continuousAt.continuousWithinAt)
    (fun x hx => d x (Set.Ioo_subset_Icc_self hx)) ht

lemma mis_bound {C : ℝ} (ht : t ∈ Set.Icc l r) (s : SliceEst Λ h C a N b t) :
    0 ≤ mismatch Λ a N b t ∧ mismatch Λ a N b t ≤ misK K C * h := by
  obtain ⟨vp,_,vu,_⟩ := u.vol_bounds ht
  let n := rawN N b t
  let z := (rawE Λ N b t/rawV b t+Λ)/3
  have e : mismatch Λ a N b t =
      (3*(z-n^2)+3*(n-hubble a t)^2)*rawV b t := by
    unfold mismatch z n
    rw [u.rawF_eq ht]
    field_simp
    ring
  have d : (n-hubble a t)^2 ≤ C^2*h := by
    have w := pow_le_pow_left₀ (abs_nonneg _) s.rate 2
    rw [sq_abs,mul_pow,Real.sq_sqrt u.small] at w
    exact w
  have j : z-n^2 ∈ Set.Icc 0 (C*h) := s.den
  have p : 0 ≤ 3*(z-n^2)+3*(n-hubble a t)^2 := by nlinarith [j.1]
  rw [e]
  refine ⟨mul_nonneg p vp.le, ?_⟩
  have q : 3*(z-n^2)+3*(n-hubble a t)^2 ≤ (3*C+3*C^2)*h := by linarith [j.2]
  exact (mul_le_mul q vu vp.le (p.trans q)).trans (by unfold misK; apply le_of_eq; ring)

lemma en_bound {C : ℝ} (cp : 0 < C) (ht : t ∈ Set.Icc l r) (s : SliceEst Λ h C a N b t) :
    rawE Λ N b t ≤ enK K C ∧
    |rawE Λ N b t - reference Λ a t| ≤ massK K C*h + 6*K*|rawF a N b t| := by
  have k := u.kp
  have hh := u.small
  have he : h ≤ 1 := by linarith [u.cap]
  have m := u.mis_bound ht s
  obtain ⟨vp,_,vu,vc⟩ := u.vol_bounds ht
  have e : |rawF a N b t| ≤ C*K^3 := by
    rw [u.rawF_eq ht,abs_mul,abs_of_pos vp]
    exact mul_le_mul (s.rate.trans (mul_le_of_le_one_right cp.le
      (Real.sqrt_le_iff.mpr ⟨zero_le_one,by linarith⟩))) vu vp.le cp.le
  have d : |6*hubble a t*rawF a N b t| ≤ 6*K*|rawF a N b t| := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<6)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (u.bg.rate t ht) (by norm_num))
      (abs_nonneg _)
  have a₁ : |(3*hubble a t^2-Λ)*rawV b t| ≤ (3*K^2+K)*K^3 := by
    rw [abs_mul,abs_of_pos vp]
    exact mul_le_mul (u.hub_bound ht) vu vp.le (by positivity)
  have a₂ : |(3*hubble a t^2-Λ)*(rawV b t-a t^3)| ≤ (3*K^2+K)*(6*K^3*h) := by
    rw [abs_mul]
    exact mul_le_mul (u.hub_bound ht) vc (abs_nonneg _) (by positivity)
  unfold mismatch at m
  constructor
  · unfold enK
    have l := mul_le_mul_of_nonneg_left he (show 0 ≤ misK K C by unfold misK; positivity)
    linarith only [m.2,l,(abs_le.mp d).2,(abs_le.mp a₁).2,
      mul_le_mul_of_nonneg_left e (show 0 ≤ 6*K by positivity)]
  unfold reference massK
  apply abs_le.mpr
  constructor <;> linarith only [m.1,m.2,(abs_le.mp d).1,(abs_le.mp d).2,
    (abs_le.mp a₂).1,(abs_le.mp a₂).2]

end Slab

namespace Slab
variable {l r Λ K h t : ℝ} {a : ℝ → ℝ} {N b μ : ScalarField} {U : Event → Axis → ℝ}
  (u : Slab l r Λ K h a N b) (d : DustFlow l r Λ N b μ U)
include u d

lemma stress_cont (ht : t ∈ Set.Icc l r) : Continuous (fun x => stress Λ N b (t,x)) := by
  have e (x) := (d.slice_id u ht x).2.2
  simp only [e]
  have c := slice_cont (F := N) (t := t) fun x => (u.nreg t ht x).cd.continuousAt
  have v := slice_cont (F := fun p => U p none) (t := t) fun x => (d.vdiff _ _).continuousAt
  exact (slice_cont (F := μ) (t := t) (fun x => (d.sm.1 1).continuous.continuousAt)).mul
    (((c.mul v).pow 2).sub continuous_const)

lemma integrate_point_error (hp : DustBackground l r Λ a) (ht : t ∈ Set.Icc l r) :
    |rawD a N b t+rawS Λ N b t/6-2*rawSq a N b t+mismatch Λ a N b t/6| ≤
      2*h*(sourceK K*(rawV b t+rawSq a N b t)+rawE Λ N b t) := by
  have a₁ : Moment 1 (fun x => coordD none (weighted a N b) (t,x)) (rawD a N b t) :=
    unnorm (test_cont (u.weight_reg ht))
  have s : Moment 1 (fun x => stress Λ N b (t,x)*b (t,x)^3) (rawS Λ N b t) :=
    unnorm ((u.stress_cont d ht).mul ((u.cb ht).pow 3))
  have v : Moment 1 (fun x => b (t,x)^3) (rawV b t) := unnorm ((u.cb ht).pow 3)
  have m : Moment 1 (fun x => rhoF Λ N b (t,x)*b (t,x)^3) (rawE Λ N b t) :=
    unnorm ((u.cρ ht).mul ((u.cb ht).pow 3))
  have f : Moment 1 (fun x => weighted a N b (t,x)) (rawF a N b t) :=
    unnorm (slice_cont (F := weighted a N b) (t := t) fun x => (u.weight_reg ht x).continuousAt)
  have q : Moment 1 (fun x => deviation a N b (t,x)^2*b (t,x)^3) (rawSq a N b t) :=
    unnorm (((u.cv ht).pow 2).mul ((u.cb ht).pow 3))
  have y := (m.sub (v.scale (3*hubble a t^2-Λ))).sub (f.scale (6*hubble a t))
  have z := ((((a₁.sub ((u.flux_zero ht).scale (1/3))).add (s.scale (1/6))).sub
    (q.scale 2)).add (y.scale (1/6))).abs_le'
      ((((v.add q).scale (sourceK K)).add m).scale (2*h)) zero_lt_one (u.point_error hp ht)
  simpa only [mismatch,mul_zero,sub_zero,mul_one,div_eq_inv_mul] using z

lemma dynamics {C : ℝ} (cp : 0 < C) (hp : DustBackground l r Λ a)
    (third : ∀ t ∈ Set.Ioo l r, ∀ x, Third N (t,x) ∧ Third b (t,x))
    (s : ∀ t ∈ Set.Icc l r, SliceEst Λ h C a N b t) :
    DustEst l r h (coefD K C) (restMass N b μ U l) (reference Λ a l)
      (rawF a N b) (rawZ a b) (rawD a N b) (rawZ' a b) (rawE Λ N b) (rawS Λ N b) := by
  have k := u.kp
  have hh := u.small
  have he : h ≤ 1 := by linarith [u.cap]
  have g : 0 < gapK K := by unfold gapK; positivity
  have y : 0 < sourceK K := by unfold sourceK; positivity
  have m : 0 < misK K C := by unfold misK; positivity
  have e : 0 < enK K C := by unfold enK; positivity
  have p : 0 < massK K C := by unfold massK; positivity
  have k3 := pow_pos k 3
  have g₁ : 0 < gapK K*(2+K^3*C) := by positivity
  have g₂ : 0 < 2*(sourceK K*(K^3+C)+enK K C)+2*C+misK K C/6 := by positivity
  have sq (t) (ht : t ∈ Set.Icc l r) := (s t ht).sq.trans (mul_le_of_le_one_right cp.le he)
  refine ⟨by unfold coefD; positivity,hh,u.bg.bg.1,fun _ ht => (u.rawder ht).1,
    fun _ ht => (u.rawder ht).2,?_,?_,?_,?_,?_⟩
  · intro t ht
    exact (u.rawZ_bd ht).trans (mul_le_mul_of_nonneg_right
      (by unfold coefD; linarith only [g₁,g₂,k,p]) hh)
  · intro t ht
    refine (u.gap_deriv ht).trans ?_
    apply le_trans (b := gapK K*h*(2+K^3*C))
    · exact mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left (sq t ht) k3.le) _) (by positivity)
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by unfold coefD; linarith only [g₂,k,p,k3]) hh
  · intro t ht
    have v := (u.vol_bounds ht).2.2.1
    have j := (u.en_bound cp ht (s t ht)).1
    have b := (u.integrate_point_error d hp ht).trans
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
        (add_le_add v (sq t ht)) y.le) j) (by positivity))
    have w := u.mis_bound ht (s t ht)
    have r : 2*(sourceK K*(K^3+C)+enK K C)+2*C+misK K C/6 ≤ coefD K C := by
      unfold coefD; linarith only [k3,g₁,p,k]
    apply le_trans _ (mul_le_mul_of_nonneg_right r hh)
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp b).1,(abs_le.mp b).2,
      (s t ht).sq, u.sq_pos ht, w.1,w.2]
  · intro t ht
    rw [← u.ref_const hp ht,mul_add]
    exact (u.en_bound cp ht (s t ht)).2.trans (add_le_add
      (mul_le_mul_of_nonneg_right (by unfold coefD; linarith only [k3,g₁,g₂,k]) hh)
      (mul_le_mul_of_nonneg_right (by unfold coefD; linarith only [k3,g₁,g₂,p]) (abs_nonneg _)))
  · intro t ht
    rw [← d.mass_const u third ht]
    exact d.mass_cmp u ht
end Slab

/-! ## Propagation to the endpoints

A mean-value point bounds the constant mass discrepancy in terms of the maximum P of |F|. The
derivative bound then holds everywhere. Choosing a short fixed interval at a maximizer absorbs
the term P/2.
-/

def propK (l r D : ℝ) := 20*D + 24/(r-l)
def lengthT (l r D : ℝ) := min ((r-l)/2) (1/(2*propK l r D))
def rateK (l r D : ℝ) := 2*(1 + D + 2*D/lengthT l r D)

namespace DustEst
variable {l r h D m m₀ : ℝ} {F Z F' Z' E S : ℝ → ℝ}
  (u : DustEst l r h D m m₀ F Z F' Z' E S)
include u

lemma prop_pos : 0 < propK l r D := by
  have := u.dp
  have := sub_pos.mpr u.lr
  unfold propK; positivity

lemma len_pos : 0 < lengthT l r D := by
  have := u.prop_pos
  have := sub_pos.mpr u.lr
  unfold lengthT; positivity

lemma rate_pos : 0 < rateK l r D := by
  have := u.dp
  have := u.len_pos
  unfold rateK; positivity

lemma contF : ContinuousOn F (Set.Icc l r) :=
  fun t ht => (u.df t ht).continuousAt.continuousWithinAt

lemma propagate {P : ℝ} (bd : ∀ t ∈ Set.Icc l r, |F t| ≤ P) :
    ∀ t ∈ Set.Icc l r, S t ∈ Set.Icc 0 (propK l r D*(h+P)) ∧
      |F' t| ≤ propK l r D*(h+P) := by
  have hp := u.hp
  have dp := u.dp
  have lr := sub_pos.mpr u.lr
  have l₁ := bd l (Set.left_mem_Icc.mpr u.lr.le)
  have r₁ := bd r (Set.right_mem_Icc.mpr u.lr.le)
  have pp := (abs_nonneg _).trans l₁
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope F F' u.lr u.contF
    (fun t ht => u.df t (Set.Ioo_subset_Icc_self ht))
  have xi := Set.Ioo_subset_Icc_self hx
  have j : |F' x| ≤ 2*P/(r-l) := by
    rw [e,abs_div,abs_of_pos lr]
    exact div_le_div_of_nonneg_right (by linarith [abs_sub (F r) (F l)]) lr.le
  have k : S x ≤ 6*D*h + 12/(r-l)*P := by
    simp only [div_eq_mul_inv] at j ⊢
    linarith only [(abs_le.mp j).1,(abs_le.mp (u.f' x xi)).2]
  have a (t) (ht : t ∈ Set.Icc l r) := abs_le.mp ((u.energy t ht).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (bd t ht) h) dp.le))
  have b : m₀-m ≤ D*(h+P)+6*D*h+12/(r-l)*P := by
    linarith only [(u.mass x xi).2.1,(a x xi).1,k]
  intro t ht
  obtain ⟨p,q,z⟩ := u.mass t ht
  have w := p.trans q
  have g : S t ≤ 20*D*(h+P)+24/(r-l)*P := by
    simp only [div_eq_mul_inv] at b ⊢
    linarith only [z,(a t ht).2,b,mul_nonneg dp.le pp,mul_nonneg dp.le hp]
  have r₀ : 0 ≤ (r-l)⁻¹*h := by positivity
  have r₁ : 0 ≤ (r-l)⁻¹*P := by positivity
  unfold propK
  simp only [div_eq_mul_inv] at g ⊢
  refine ⟨⟨w,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;>
    linarith only [w,g,r₀,r₁,mul_nonneg dp.le pp,mul_nonneg dp.le hp,
      (abs_le.mp (u.f' t ht)).1,(abs_le.mp (u.f' t ht)).2]

lemma boundF : ∀ t ∈ Set.Icc l r, |F t| ≤ rateK l r D*h := by
  obtain ⟨x,hx,b⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr u.lr.le) u.contF.abs
  let P := |F x|
  let G := propK l r D
  let s := lengthT l r D
  have pp : 0 ≤ P := abs_nonneg _
  have gp : 0 < G := u.prop_pos
  have hp := u.hp
  have sp : 0 < s := u.len_pos
  have a : G*s ≤ 1/2 := by
    have e : s ≤ 1/(2*G) := min_le_right _ _
    linarith [(le_div_iff₀ (by positivity : 0 < 2*G)).mp e]
  have k := short_time sp (min_le_left _ _) hx
    (by positivity : 0 ≤ G*(h+P)) u.df u.dz
    (fun t ht => (u.propagate (P := P) (fun y hy => b hy) t ht).2) u.z' u.z
  intro t ht
  apply (show |F t| ≤ P from b ht).trans
  change P ≤ 2*(1 + D + 2*D/s)*h
  change P ≤ G*(h+P)*s + D*h + 2*(D*h)/s at k
  simp only [div_eq_mul_inv] at k ⊢
  linarith only [k,hp,mul_le_mul_of_nonneg_right a hp,mul_le_mul_of_nonneg_right a pp]

end DustEst
/-- D. For a dust comparison and smooth single-stream dust, both rates, the total
energy error and the integrated spatial stress have linear bounds through the ends.
There is no prescribed rest-mass match or restriction to comoving dust. -/
theorem dust_linear (l r Λ : ℝ) (a : ℝ → ℝ) (ha : Background l r a)
    (hp : DustBackground l r Λ a) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧
      ∀ h : ℝ, 0 ≤ h → h ≤ δ → ∀ Φ Ψ : ScalarField,
        Admissible l r Λ h a Φ Ψ → IsDust l r Λ (metric a Φ Ψ) →
          ∀ t ∈ Set.Icc l r,
            let H := hubble a t
            max |normalMean a Φ Ψ t - H| |volumeRate a Ψ t - H| ≤ C * h ∧
            |totalEnergy Λ a Φ Ψ t - (3 * H ^ 2 - Λ) * a t ^ 3| ≤ C * h ∧
            totalStress Λ a Φ Ψ t ∈ Set.Icc 0 (C * h) := by
  obtain ⟨K,bg⟩ := uniform_bg ha Λ
  obtain ⟨X,xp,δ,dp,de,sq⟩ := mean_square l r Λ a ha
  obtain ⟨Y,yp,ε,ep,_,avg⟩ := averaged_rates l r Λ a ha
  let C := max X Y
  have cp : 0 < C := xp.trans_le (le_max_left _ _)
  have k : 0 < K := by linarith [bg.big]
  let D := coefD K C
  let T := rateK l r D
  let G := propK l r D
  have p : 0 < D := by
    unfold D coefD gapK sourceK enK massK misK
    positivity
  have lr := sub_pos.mpr ha.1
  have gp : 0 < G := by unfold G propK; positivity
  have tp : 0 < T := by unfold T rateK lengthT propK; positivity
  let R := K^3*T+C+D*(1+T)+G*(1+T)
  refine ⟨R, by unfold R; positivity, min δ ε, by positivity,(min_le_left _ _).trans de, ?_⟩
  intro h hh he Φ Ψ adm dust
  let N := lapse Φ
  let b := spatialScale a Ψ
  have hd := he.trans (min_le_left _ _)
  have hu := he.trans (min_le_right _ _)
  have hq := hd.trans de
  have s : Slab l r Λ K h a N b := slab_adm bg hh hq adm
  obtain ⟨μ,U,d⟩ := dust_flow (N := N) (b := b) dust
  have rate_eq (t : ℝ) : normalMean a Φ Ψ t = rawN N b t := by
    rw [normalMean,slice_rawV]; rfl
  have den_eq (t : ℝ) : meanDensity Λ a Φ Ψ t = rawE Λ N b t/rawV b t := by
    rw [meanDensity,slice_rawV]; rfl
  have est (t) (ht : t ∈ Set.Icc l r) : SliceEst Λ h C a N b t := by
    obtain ⟨_,z,_,w,_⟩ := avg h hh hu Φ Ψ adm t ht
    rw [rate_eq] at z
    rw [rate_eq,den_eq] at w
    exact ⟨(sq h hh hd Φ Ψ adm t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hh),
      ((le_max_left _ _).trans z).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.sqrt_nonneg _)),w.1,w.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hh)⟩
  have u := s.dynamics d cp hp (fun t ht x => third_fields bg hp hh hq adm ht x) est
  intro t ht
  have f : |rawF a N b t| ≤ T*h := u.boundF t ht
  have r : |rawN N b t-hubble a t| ≤ K^3*T*h := by
    rw [s.rawF_eq ht,abs_mul,abs_of_pos (s.vol_bounds ht).1] at f
    linarith only [mul_le_mul_of_nonneg_left f (pow_pos k 3).le,
      mul_le_mul_of_nonneg_left (s.vol_bounds ht).2.1 (abs_nonneg (rawN N b t-hubble a t))]
  have n := (avg h hh hu Φ Ψ adm t ht).2.2.1.trans
    (mul_le_mul_of_nonneg_right (show Y ≤ C from le_max_right _ _) hh)
  rw [rate_eq] at n
  have a₁ : K^3*T+C ≤ R := by
    unfold R
    linarith [show 0 < D*(1+T) by positivity, show 0 < G*(1+T) by positivity]
  have a₂ : D*(1+T) ≤ R := by
    unfold R
    linarith [show 0 < K^3*T by positivity,
      show 0 < G*(1+T) by positivity]
  have a₃ : G*(1+T) ≤ R := by
    unfold R
    linarith [show 0 < K^3*T by positivity,
      show 0 < D*(1+T) by positivity]
  refine ⟨?_,?_,?_⟩
  · rw [rate_eq]
    refine le_trans (max_le ?_ ?_) (mul_le_mul_of_nonneg_right a₁ hh)
    · linarith only [r,mul_nonneg cp.le hh]
    · linarith only [r,n,abs_sub_comm (rawN N b t) (volumeRate a Ψ t),
        abs_sub_le (volumeRate a Ψ t) (rawN N b t) (hubble a t)]
  · change |rawE Λ N b t-reference Λ a t| ≤ R*h
    rw [s.ref_const hp ht]
    refine (u.energy t ht).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add_right f h) p.le).trans ?_
    exact le_trans (by apply le_of_eq; ring) (mul_le_mul_of_nonneg_right a₂ hh)
  · have j := (u.propagate u.boundF t ht).1
    exact ⟨j.1,j.2.trans (le_trans (by change G*(h+T*h) ≤ G*(1+T)*h; apply le_of_eq; ring)
      (mul_le_mul_of_nonneg_right a₃ hh))⟩

/-! ## Concentrated profile

The upper bound on the second derivative controls transverse pressure. Its value at the origin
supplies the lower bound on peak density.
-/

def freq : ℝ := 2*Real.pi
def sn (z : ℝ) := Real.sin (freq*z)
def cs (z : ℝ) := Real.cos (freq*z)*freq
def radius (h z : ℝ) := Real.sqrt ((h^3)^2 + sn z ^ 2)
def shapeD (h z : ℝ) := -(h/100) * (sn z * cs z / radius h z)
def shapeDD (h z : ℝ) :=
  h/100 * (freq^2 * (sn z^2/radius h z) - (h^3)^2 * cs z^2/radius h z^3)

lemma freq_bd : 2 ≤ freq ∧ freq ≤ 8 := by
  unfold freq
  constructor <;> linarith [Real.pi_gt_three, Real.pi_le_four]

lemma rad_pos {h : ℝ} (hh : 0 < h) (z : ℝ) : 0 < radius h z := by
  unfold radius
  positivity

lemma sn_der (z : ℝ) : HasDerivAt sn (cs z) z := by
  unfold sn cs
  simpa using ((hasDerivAt_id' z).const_mul freq).sin

lemma cs_der (z : ℝ) : HasDerivAt cs (-freq^2 * sn z) z := by
  convert (((hasDerivAt_id' z).const_mul freq).cos.mul_const freq) using 1 <;> try rfl
  unfold sn
  ring

lemma rad_der {h : ℝ} (hh : 0 < h) (z : ℝ) :
    HasDerivAt (radius h) (sn z * cs z / radius h z) z := by
  convert (((sn_der z).pow 2).const_add ((h^3)^2)).sqrt
    (by dsimp; positivity) using 1 <;> try rfl
  unfold radius
  norm_num
  ring

lemma shape_der {h : ℝ} (hh : 0 < h) (z : ℝ) :
    HasDerivAt (spatialProfile h) (shapeD h z) z :=
  (rad_der hh z).const_mul _

lemma shape_der2 {h : ℝ} (hh : 0 < h) (z : ℝ) :
    HasDerivAt (shapeD h) (shapeDD h z) z := by
  have hr := rad_pos hh z
  convert (((sn_der z).mul (cs_der z)).div (rad_der hh z) hr.ne').const_mul (-(h/100))
    using 1 <;> try rfl
  have r : radius h z ^ 2 = (h^3)^2 + sn z ^ 2 := Real.sq_sqrt (by positivity)
  simp only [shapeDD, Pi.mul_apply]
  field_simp
  linear_combination cs z^2 * r

lemma rad_bd {h : ℝ} (hh : 0 < h) (he : h ≤ 1/10000) (z : ℝ) :
    |sn z| ≤ radius h z ∧ radius h z ≤ 2 := by
  have a : |sn z| ≤ 1 := Real.abs_sin_le_one _
  have b : h^3 ≤ 1 := pow_le_one₀ hh.le (by linarith)
  have c : (h^3)^2 ≤ 1 := pow_le_one₀ (by positivity) b
  constructor
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  · unfold radius
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith [sq_abs (sn z), abs_nonneg (sn z)]

lemma shape_bd {h : ℝ} (hh : 0 < h) (he : h ≤ 1/10000) (z : ℝ) :
    |shapeD h z| ≤ h ∧ shapeDD h z ≤ h := by
  have a := (rad_bd hh he z).1
  have b := rad_pos hh z
  have c : |cs z| ≤ 8 := by
    rw [cs, abs_mul, abs_of_nonneg (by linarith [freq_bd.1] : 0 ≤ freq)]
    nlinarith [Real.abs_cos_le_one (freq*z), freq_bd.1, freq_bd.2]
  have d : sn z ^ 2 / radius h z ≤ 1 := by
    rw [div_le_iff₀ b]
    nlinarith [Real.abs_sin_le_one (freq*z), show |sn z| ≤ 1 from Real.abs_sin_le_one _,
      sq_abs (sn z), abs_nonneg (sn z)]
  constructor
  · rw [shapeD, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < h/100),
      abs_div, abs_mul, abs_of_pos b]
    have f : |sn z| * |cs z| / radius h z ≤ 8 :=
      (div_le_iff₀ b).mpr (by nlinarith [abs_nonneg (cs z)])
    nlinarith
  · have e : freq^2 ≤ 64 := by nlinarith [freq_bd.1, freq_bd.2]
    have g := mul_le_mul_of_nonneg_left d (sq_nonneg freq)
    have j : 0 ≤ (h^3)^2*cs z^2/radius h z^3 := by positivity
    unfold shapeDD
    nlinarith [mul_le_mul_of_nonneg_left (show freq^2 * (sn z^2/radius h z) -
      (h^3)^2 * cs z^2/radius h z^3 ≤ 64 by linarith) hh.le]

lemma shaped {h : ℝ} (hh : 0 < h) (he : h ≤ 1/10000) :
    Profile h (spatialProfile h) (shapeD h) (shapeDD h) := by
  refine ⟨?_, ?_, shape_der hh, shape_der2 hh, ?_, ?_⟩
  · intro n
    unfold spatialProfile
    exact contDiff_const.mul (ContDiff.sqrt (by fun_prop) (by intro; dsimp; positivity))
  · intro z
    simp [spatialProfile, mul_add, Real.sin_add_two_pi]
  · intro z
    change -(h/50) ≤ -(h/100)*radius h z ∧ -(h/100)*radius h z ≤ 0
    constructor <;> nlinarith [rad_pos hh z, (rad_bd hh he z).2]
  · intro z
    obtain ⟨a,b⟩ := shape_bd hh he z
    refine ⟨?_, by linarith⟩
    nlinarith [sq_abs (shapeD h z), abs_nonneg (shapeD h z)]

lemma shape_origin {h : ℝ} (hh : 0 < h) :
    shapeD h 0 = 0 ∧ shapeDD h 0 = -(freq^2 / (100*h^2)) := by
  have hr : radius h 0 = h^3 := by
    simp [radius, sn, Real.sqrt_sq (by positivity : 0 ≤ h^3)]
  simp [shapeD, shapeDD, hr, sn, cs]
  field_simp

lemma shape_cont {h : ℝ} (hh : 0 < h) : Continuous (shapeDD h) := by
  have hn := fun z => (rad_pos hh z).ne'
  have hs : Continuous sn := by unfold sn; fun_prop
  have hc : Continuous cs := by unfold cs; fun_prop
  have hr : Continuous (radius h) := by unfold radius; fun_prop
  unfold shapeDD
  fun_prop (disch := intro z; first | exact hn z | exact pow_ne_zero _ (hn z))

lemma clump_eq (h : ℝ) : clumpedRipple h = perturb h (spatialProfile h) := by
  funext p
  unfold clumpedRipple perturb wave phase
  ring_nf

/-! ## Total energy of the concentrated profile

Adding twice the derivative of b k′ removes k″ from the integrand. The added term integrates to
zero by periodicity.
-/

def fluxD (h t z : ℝ) :=
  amp h t * Real.exp (spatialProfile h z) * (shapeD h z ^ 2 + shapeDD h z)

lemma flux_cont {h : ℝ} (hh : 0 < h) (t : ℝ) : Continuous (fluxD h t) := by
  have c : Continuous (spatialProfile h) := continuous_iff_continuousAt.mpr
    (fun z => (shape_der hh z).continuousAt)
  have d : Continuous (shapeD h) := continuous_iff_continuousAt.mpr
    (fun z => (shape_der2 hh z).continuousAt)
  have e := shape_cont hh
  unfold fluxD
  fun_prop

lemma flux_zero {h : ℝ} (hh : 0 < h) (t : ℝ) :
    (∫ x in cell, fluxD h t (x 0)) = 0 := by
  let f := fun z => amp h t * Real.exp (spatialProfile h z) * shapeD h z
  have d (z : ℝ) : HasDerivAt f (fluxD h t z) z := by
    convert ((shape_der hh z).exp.const_mul (amp h t)).mul (shape_der2 hh z) using 1
    unfold fluxD
    ring
  rw [cell_eval _ (flux_cont hh t), integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => d z)
      ((flux_cont hh t).intervalIntegrable _ _)]
  simp [f, shapeD, sn, freq, Real.sin_two_pi]

lemma cube_upper {t h : ℝ} (hh : 0 < h) (he : h ≤ 1/10000) (x : Space) :
    lengthF h (spatialProfile h) (t,x) ^ 3 ≤ dustScale t^3 * (1+1/10000) := by
  simp only [lengthF, amp, mul_assoc, ← Real.exp_add, mul_pow, ← Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (dust_pos t).le _)
  have a := (shaped hh he).shifted hh t (x 0)
  have b : |(↑(3:ℕ) : ℝ) * (wave h t + spatialProfile h (x 0))| ≤ 1/20000 := by
    rw [abs_mul]
    norm_num
    linarith
  have g := (abs_le.mp (Real.abs_exp_sub_one_le (b.trans (by norm_num)))).2
  norm_num at b g ⊢
  linarith

lemma rate_upper {t h : ℝ} (ht : t ∈ Set.Icc (1:ℝ) 2) (he : h ≤ 1/10000) :
    rate h t ^ 2 ≤ (baseH t * (1+3/10000))^2 := by
  have s : Real.sqrt h ≤ 1/100 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  apply pow_le_pow_left₀ (by linarith [(rate_bd ht (show h ≤ 1/4 by linarith)).1])
  unfold rate
  nlinarith [(base_bd ht).1, Real.cos_le_one (phase h t), Real.sqrt_nonneg h]

lemma energy_bd {t h : ℝ} (ht : t ∈ Set.Icc (1:ℝ) 2) (hh : 0 < h) (he : h ≤ 1/10000)
    (x : Space) :
    3 * rate h t^2 * lengthF h (spatialProfile h) (t,x)^3 +
      lengthF h (spatialProfile h) (t,x) * shapeD h (x 0)^2 ≤ 67/50 := by
  have hp : 0 < t := by linarith [ht.1]
  have e : 3 * baseH t^2 * dustScale t^3 = 4/3 := by
    rw [dust_cube hp, baseH]
    field_simp
    ring
  have f := mul_le_mul (mul_le_mul_of_nonneg_left (rate_upper ht he) (by norm_num : (0:ℝ) ≤ 3))
    (cube_upper (t := t) hh he x) (pow_nonneg (len_pos _ _ _).le _) (by positivity)
  have a := ((shape_bd hh he (x 0)).1.trans he)
  have b := pow_le_pow_left₀ (abs_nonneg _) a 2
  rw [sq_abs] at b
  have c := mul_le_mul ((shaped hh he).lengths hh (by linarith) ht x).2 b
    (sq_nonneg _) (by norm_num)
  linarith only [e, f, c]

lemma density_formula {t h : ℝ} (ht : t ∈ Set.Icc (1:ℝ) 2) (hh : 0 < h)
    (he : h ≤ 1/10000) (x : Space) :
    normalDensity 0 dustScale (fun _ => 0) (perturb h (spatialProfile h)) (t,x) =
      den (sqF h (spatialProfile h) (t,x)) (rate h t) (shapeD h (x 0)) (shapeDD h (x 0)) := by
  have hp : 0 < t := by linarith [ht.1]
  rw [normalDensity, metric_eq, (shaped hh he).tensor hh hp]
  simp [diagForm, lapse]

lemma total_bd {t h : ℝ} (ht : t ∈ Set.Icc (1:ℝ) 2) (hh : 0 < h)
    (he : h ≤ 1/10000) :
    totalEnergy 0 dustScale (fun _ => 0) (perturb h (spatialProfile h)) t ∈
      Set.Icc (1/32) (67/50) := by
  let k := spatialProfile h
  let F (x : Space) := den (sqF h k (t,x)) (rate h t) (shapeD h (x 0)) (shapeDD h (x 0)) *
    lengthF h k (t,x)^3
  have hs := shaped hh he
  have e : h ≤ 1/4 := by linarith
  have c : Continuous k := (hs.smooth 1).continuous
  have d : Continuous (shapeD h) := continuous_iff_continuousAt.mpr
    (fun z => (shape_der2 hh z).continuousAt)
  have w := shape_cont hh
  have bl : Continuous (fun x : Space => lengthF h k (t,x)) := by
    simp only [lengthF]; fun_prop
  have ib : Continuous (fun x : Space => sqF h k (t,x)) := bl.mul bl
  have nz (x : Space) : sqF h k (t,x) ≠ 0 := ((sepF hh hs.der).pos (t,x) (by
    dsimp; linarith [ht.1])).ne'
  have intF : IntegrableOn F cell := by
    apply cell_int
    unfold F den
    fun_prop (disch := exact nz)
  simp only [totalEnergy, sliceIntegral, density_formula ht hh he, len_eq]
  change (∫ x in cell, F x) ∈ _
  constructor
  · rw [← cell_const (1/32)]
    apply integral_mono (integrableOn_const (by rw [cell_vol]; simp)) intF
    intro x
    refine le_trans (by norm_num : (1:ℝ)/32 ≤ 1/4 * (1/2)^3) ?_
    exact mul_le_mul (hs.pointwise hh e ht x).1
      (pow_le_pow_left₀ (by norm_num) (hs.lengths hh e ht x).1 _) (by norm_num)
      (by linarith [(hs.pointwise hh e ht x).1])
  · have i : IntegrableOn (fun x : Space => fluxD h t (x 0)) cell :=
      cell_int ((flux_cont hh t).comp (continuous_apply 0))
    have u : (∫ x in cell, F x + 2 * fluxD h t (x 0)) ≤ ∫ _ : Space in cell, (67:ℝ)/50 := by
      apply integral_mono (intF.add (i.const_mul 2)) (integrableOn_const (by rw [cell_vol]; simp))
      intro x
      have a := len_pos h k (t,x)
      change F x + 2 * fluxD h t (x 0) ≤ 67/50
      apply le_trans _ (energy_bd ht hh he x)
      apply le_of_eq
      change _ + 2 * (lengthF h k (t,x) * (shapeD h (x 0)^2 + shapeDD h (x 0))) =
        3*rate h t^2*lengthF h k (t,x)^3 + lengthF h k (t,x)*shapeD h (x 0)^2
      unfold F den sqF
      field_simp
      ring
    rw [integral_add intF (i.const_mul 2), integral_const_mul, flux_zero hh, cell_const] at u
    simpa using u

lemma peak_bd {t h : ℝ} (ht : t ∈ Set.Icc (1:ℝ) 2) (hh : 0 < h)
    (he : h ≤ 1/10000) :
    11 / h ≤ normalDensity 0 dustScale (fun _ => 0) (perturb h (spatialProfile h)) (t,0) := by
  rw [density_formula ht hh he, Pi.zero_apply, (shape_origin hh).1, (shape_origin hh).2, den]
  apply le_add_of_nonneg_of_le (by positivity)
  let b := lengthF h (spatialProfile h) (t,0)
  have bp : 0 < b := len_pos _ _ _
  have bu : b ≤ 4 := ((shaped hh he).lengths hh (by linarith) ht 0).2
  change 11/h ≤ (-2 * -(freq^2/(100*h^2))-0^2)/(b*b)
  have a : b*b ≤ 16 := by nlinarith
  have c := mul_le_mul_of_nonneg_left a hh.le
  have d : 4 ≤ freq^2 := by nlinarith [freq_bd.1]
  field_simp
  nlinarith

/-- E. Sharpness with bounded total energy and diverging density contrast.
The density at the spatial origin alone is at least m² times the positive slice
mean. Both scaled rate errors are exactly 1/100. -/
theorem concentrated_sharpness :
    ∀ m : ℕ, 100 ≤ m →
      let h : ℝ := 1 / (m : ℝ) ^ 2
      let Ψ := clumpedRipple h
      Admissible 1 2 0 h dustScale (fun _ => 0) Ψ ∧
      (∀ t ∈ Set.Icc (1 : ℝ) 2,
        totalEnergy 0 dustScale (fun _ => 0) Ψ t ≤ 67 / 50 ∧
        0 < meanDensity 0 dustScale (fun _ => 0) Ψ t ∧
        (m : ℝ) ^ 2 * meanDensity 0 dustScale (fun _ => 0) Ψ t ≤
          normalDensity 0 dustScale (fun _ => 0) Ψ (t, 0)) ∧
      (m : ℝ) * (normalMean dustScale (fun _ => 0) Ψ (3 / 2) -
        hubble dustScale (3 / 2)) = 1 / 100 ∧
      (m : ℝ) * (volumeRate dustScale Ψ (3 / 2) -
        hubble dustScale (3 / 2)) = 1 / 100 := by
  intro m hm
  have a : (100:ℝ) ≤ m := by exact_mod_cast hm
  have b : (0:ℝ) < m := by linarith
  let h := 1 / (m:ℝ)^2
  have hh : 0 < h := by unfold h; positivity
  have he : h ≤ 1/10000 := by
    unfold h
    field_simp
    nlinarith
  have e : h ≤ 1/4 := by linarith
  have s := shaped hh he
  have root : Real.sqrt h = 1/(m:ℝ) := by
    rw [show h = (1/(m:ℝ))^2 by rw [div_pow, one_pow], Real.sqrt_sq (by positivity)]
  dsimp only
  rw [clump_eq]
  refine ⟨s.adm hh e, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨l,u⟩ := total_bd ht hh he
    have v := s.vol_lower hh e ht
    have vp : 0 < sliceVolume dustScale (perturb h (spatialProfile h)) t := by linarith
    refine ⟨u, div_pos (by linarith) vp, le_trans ?_ (peak_bd ht hh he)⟩
    have md : meanDensity 0 dustScale (fun _ => 0) (perturb h (spatialProfile h)) t ≤ 11 :=
      (div_le_iff₀ vp).mpr (by linarith)
    rw [show 11/h = (m:ℝ)^2 * 11 by unfold h; field_simp]
    exact mul_le_mul_of_nonneg_left md (sq_nonneg _)
  · rw [(s.center hh e).1, root]
    field_simp
  · rw [(s.center hh e).2, root]
    field_simp

end WeakFieldExpansion
