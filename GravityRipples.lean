module
public import Mathlib
@[expose] public section
noncomputable section

namespace GravityRipples

open scoped ContDiff

/-- Null coordinates u,v, a boost coordinate b, and a translational coordinate Z. -/
abbrev Point := Fin 4 → ℝ

/-- A scalar field of the two null coordinates. -/
abbrev Profile := ℝ × ℝ → ℝ

/-- The four possibly nonzero metric entries, in order uv, vu, bb, ZZ. -/
abbrev MetricData := Point → Point

/-- The other index of the nonzero entry in each row of the metric. -/
def mate : Fin 4 → Fin 4 := ![1, 0, 2, 3]

/-- The coordinate derivative in direction i. -/
def dCoord (i : Fin 4) (f : Point → ℝ) (p : Point) : ℝ :=
  deriv (fun x : ℝ => f (fun j => p j + (if j = i then x else 0))) 0

/-- The first null derivative of a profile. -/
def du (f : Profile) : Profile := fun p => deriv (fun x => f (x, p.2)) p.1

/-- The second null derivative of a profile. -/
def dv (f : Profile) : Profile := fun p => deriv (fun y => f (p.1, y)) p.2

/-- The location of the wave onset in each null coordinate. -/
def onset (B : ℝ) : ℝ := Real.exp (-3 * B) / 8

/-- The left endpoint for the characteristic data. -/
def edge (B : ℝ) : ℝ := -(onset B) / 4

/-- The closed interval used for constructing the two-variable fields. -/
def domain (B : ℝ) : Set ℝ := Set.Icc (edge B) (4 * Real.exp B)

/-- The common open wave chart. Its flat end overlaps the observer's Cartesian chart. -/
def slab (B : ℝ) : Set Point :=
  {p | p 0 ∈ Set.Ioo (edge B) (4 * Real.exp B) ∧
       p 1 ∈ Set.Ioo (edge B) (4 * Real.exp B) ∧
       0 < p 0 + p 1 ∧ |p 2| < B + 8 / onset B ∧ |p 3| < 3}

/-- The flat chart coordinates T,X,Y,Z expressed in the wave chart near the observer.
The observer is at the Cartesian origin and its future vector is minus the T axis. -/
def cartesian (p : Point) : Point :=
  ![(p 0 + p 1) / 2 * Real.cosh (p 2), (p 0 - p 1) / 2,
    (p 0 + p 1) / 2 * Real.sinh (p 2), p 3]

/-- The Minkowski metric in the wave chart, obtained from the displayed Cartesian map. -/
def flat : MetricData := fun p => ![-1 / 2, -1 / 2, ((p 0 + p 1) / 2) ^ 2, 1]

/-- Equality with the flat metric on the common initial region. -/
def FlatStart (B : ℝ) (g : MetricData) : Prop :=
  ∀ p ∈ slab B, p 0 < onset B → p 1 < onset B → g p = flat p

/-- The full matrix entry represented by the sparse metric data. -/
def entry (g : MetricData) (i j : Fin 4) (p : Point) : ℝ :=
  if j = mate i then g p i else 0

/-- Pairing of two vectors in the coordinate metric. -/
def pairing (g : MetricData) (p v w : Point) : ℝ :=
  ∑ i : Fin 4, g p i * v i * w (mate i)

/-- Smoothness, symmetry and Lorentz signature in the wave chart. -/
def Lorentz (B : ℝ) (g : MetricData) : Prop :=
  (∀ i : Fin 4, ContDiffOn ℝ ∞ (fun p => g p i) (slab B)) ∧
  ∀ p ∈ slab B, g p 0 = g p 1 ∧ g p 0 < 0 ∧ 0 < g p 2 ∧ 0 < g p 3

/-- The Levi-Civita coefficient with upper index k and lower indices i,j. -/
def christoffel (g : MetricData) (k i j : Fin 4) (p : Point) : ℝ :=
  (g p (mate k))⁻¹ / 2 *
    (dCoord i (entry g j (mate k)) p + dCoord j (entry g i (mate k)) p -
      dCoord (mate k) (entry g i j) p)

/-- Coordinate Ricci tensor obtained by contracting the curvature of the connection. -/
def ricci (g : MetricData) (i j : Fin 4) (p : Point) : ℝ :=
  ∑ k : Fin 4,
    (dCoord k (christoffel g k i j) p - dCoord j (christoffel g k i k) p +
      ∑ l : Fin 4,
        (christoffel g k k l p * christoffel g l i j p -
         christoffel g k j l p * christoffel g l k i p))

/-- The one-sided smooth exponential used to switch on the waves. -/
def rise (x : ℝ) : ℝ := if 0 < x then Real.exp (-(1 / x)) else 0

/-- A smooth envelope, zero up to the onset and one from twice the onset onwards. -/
def envelope (B x : ℝ) : ℝ :=
  let y := x / onset B - 1
  rise y / (rise y + rise (1 - y))

/-- The null-coordinate scale function obtained by integrating the averaged wave energy. -/
def lineScale (B ε x : ℝ) : ℝ :=
  x - 2 * ε ^ 2 * (∫ y in (0 : ℝ)..x, ∫ z in (0 : ℝ)..y, envelope B z ^ 2)

/-- The product of the two spatial orbit scale factors. -/
def radius (B ε u v : ℝ) : ℝ := (lineScale B ε u + lineScale B ε v) / 2

/-- Oscillatory characteristic data for the rescaled wave field. -/
def signal (B ε h x : ℝ) : ℝ :=
  if onset B < x then ε * h * x * envelope B x * Real.sin (Real.log x / h) else 0

/-- The polarized wave equation, its two metric constraints, the flat initial corner,
and incoming characteristic data. P is the polarization and G the base exponent. -/
def Wave (B ε h : ℝ) (P G : Profile) : Prop :=
  0 < h ∧
  (∀ u ∈ domain B, ∀ v ∈ domain B,
    ContDiffAt ℝ ∞ P (u, v) ∧ ContDiffAt ℝ ∞ G (u, v) ∧
    (u ≤ onset B → v ≤ onset B → P (u, v) = 0 ∧ G (u, v) = 0) ∧
    4 * radius B ε u v * du (dv P) (u, v) +
      deriv (lineScale B ε) v * du P (u, v) +
      deriv (lineScale B ε) u * dv P (u, v) = 0 ∧
    deriv (lineScale B ε) u * du G (u, v) =
      2 * radius B ε u v * du P (u, v) ^ 2 - ε ^ 2 * envelope B u ^ 2 ∧
    deriv (lineScale B ε) v * dv G (u, v) =
      2 * radius B ε u v * dv P (u, v) ^ 2 - ε ^ 2 * envelope B v ^ 2) ∧
  ∀ x ∈ domain B, onset B < x →
    Real.sqrt (radius B ε x (edge B)) * P (x, edge B) = signal B ε h x ∧
    Real.sqrt (radius B ε (edge B) x) * P (edge B, x) = signal B ε h x

/-- The metric with a boost symmetry and a translation symmetry. -/
def ripple (B ε : ℝ) (P G : Profile) : MetricData := fun p =>
  let w := P (p 0, p 1)
  let A := G (p 0, p 1) + w
  let R := radius B ε (p 0) (p 1)
  ![-Real.exp (2 * A) / 2, -Real.exp (2 * A) / 2,
    R ^ 2 * Real.exp (2 * w), Real.exp (-2 * w)]

/-- The smooth comparison metric, retaining the averaged orbit scale. -/
def background (B ε : ℝ) : MetricData := ripple B ε (fun _ => 0) (fun _ => 0)

/-- Uniform component error and first and second coordinate derivative bounds. -/
def MetricBounds (B h C : ℝ) (g g₀ : MetricData) : Prop :=
  ∀ p ∈ slab B, ∀ i : Fin 4,
    |g p i - g₀ p i| ≤ C * h ∧
    (∀ j : Fin 4, |dCoord j (fun x => g x i) p| ≤ C) ∧
    ∀ j k : Fin 4, |dCoord k (dCoord j (fun x => g x i)) p| ≤ C / h

/-- The acceleration in the affine geodesic equation. -/
def acceleration (g : MetricData) (p v : Point) : Point := fun k =>
  -(∑ i : Fin 4, ∑ j : Fin 4, christoffel g k i j p * v i * v j)

/-- Two open sky patches, using the two signs of the translational velocity. -/
def Direction (B σ a b : ℝ) : Prop := (σ = 1 ∨ σ = -1) ∧ |a| < B ∧ |b| < B

/-- The initial Cartesian time derivative with respect to the parameter z = |Z|. -/
def frequency (a b : ℝ) : ℝ := Real.cosh a * Real.cosh b

/-- The initial ray in the flat part of the wave chart, with its limiting label at z = 0. -/
def initialPath (σ a b z : ℝ) : Point :=
  ![Real.exp a * z, Real.exp (-a) * z, b, σ * z]

/-- Its affine velocity at unit observed frequency, in wave coordinates. -/
def launch (σ a b : ℝ) : Point :=
  (frequency a b)⁻¹ • ![Real.exp a, Real.exp (-a), 0, σ]

/-- Ray positions, affine velocities and elapsed affine lengths indexed by σ,a,b,z. -/
structure Fan where
  pos : ℝ → ℝ → ℝ → ℝ → Point
  vel : ℝ → ℝ → ℝ → ℝ → Point
  clock : ℝ → ℝ → ℝ → ℝ → ℝ

/-- The cut at affine length s, with z restricted to the interval of construction. -/
def AtLength (F : Fan) (σ a b s z : ℝ) : Prop :=
  z ∈ Set.Icc (0 : ℝ) 2 ∧ F.clock σ a b z = s

/-- Affine null geodesics using z = |Z| as independent variable, with genuine angle
derivatives. The common flat segment fixes the observer, launch and normalization. -/
def Rays (B : ℝ) (g : MetricData) (F : Fan) : Prop :=
  ∀ σ a b : ℝ, Direction B σ a b →
    (∀ z ∈ Set.Icc (0 : ℝ) 2, z * Real.exp B ≤ onset B / 2 →
      F.pos σ a b z = initialPath σ a b z ∧ F.vel σ a b z = launch σ a b ∧
      F.clock σ a b z = frequency a b * z) ∧
    (∀ z ∈ Set.Ioc (0 : ℝ) 2,
      F.pos σ a b z ∈ slab B ∧ F.pos σ a b z 3 = σ * z ∧
      0 < F.vel σ a b z 0 ∧ 0 < F.vel σ a b z 1 ∧ 0 < σ * F.vel σ a b z 3 ∧
      pairing g (F.pos σ a b z) (F.vel σ a b z) (F.vel σ a b z) = 0 ∧
      HasDerivAt (F.clock σ a b) (σ * F.vel σ a b z 3)⁻¹ z ∧
      HasDerivAt (F.pos σ a b) ((σ * F.vel σ a b z 3)⁻¹ • F.vel σ a b z) z ∧
      HasDerivAt (F.vel σ a b)
        ((σ * F.vel σ a b z 3)⁻¹ • acceleration g (F.pos σ a b z) (F.vel σ a b z)) z ∧
      DifferentiableAt ℝ (fun x => F.pos σ x b z) a ∧
      DifferentiableAt ℝ (fun y => F.pos σ a y z) b) ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃! z : ℝ, AtLength F σ a b s z

/-- The first angular variation on the cut of constant z. -/
def firstVariation (F : Fan) (σ a b z : ℝ) : Point :=
  deriv (fun x => F.pos σ x b z) a

/-- The second angular variation on the cut of constant z. -/
def secondVariation (F : Fan) (σ a b z : ℝ) : Point :=
  deriv (fun y => F.pos σ a y z) b

/-- Gram area divided by solid angle. The sky density in a,b is 1/(cosh a cosh² b). -/
def distanceSq (g : MetricData) (F : Fan) (σ a b z : ℝ) : ℝ :=
  if z = 0 then 0 else
    let p := F.pos σ a b z
    let v := firstVariation F σ a b z
    let w := secondVariation F σ a b z
    Real.cosh a * Real.cosh b ^ 2 *
      Real.sqrt (pairing g p v v * pairing g p w w - pairing g p v w ^ 2)

/-! ## Cutoff, scale derivatives and positivity of the radius -/

open Set Filter Topology

variable {B ε h x u v : ℝ} {P G : Profile} {p : Point}

theorem onset_pos (B : ℝ) : 0 < onset B := by unfold onset; positivity

theorem onset_le (hB : 0 < B) : onset B ≤ 1 / 8 := by
  unfold onset
  gcongr
  exact Real.exp_le_one_iff.mpr (by linarith)

theorem edge_neg (B : ℝ) : edge B < 0 := by
  unfold edge
  linarith [onset_pos B]

theorem envelope_eq (B x : ℝ) :
    envelope B x = Real.smoothTransition (x / onset B - 1) := by
  have e : rise = expNegInvGlue := by
    ext t
    simp only [rise, expNegInvGlue, one_div, ← not_le, ite_not]
  simp [envelope, Real.smoothTransition, e]

theorem envelope_smooth (B : ℝ) : ContDiff ℝ ∞ (envelope B) := by
  simp_rw [show envelope B = _ from funext (envelope_eq B)]
  fun_prop

theorem envelope_zero (hx : x ≤ onset B) : envelope B x = 0 := by
  rw [envelope_eq]
  exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr
    ((div_le_one (onset_pos B)).mpr hx))

theorem envelope_one (hx : 2 * onset B ≤ x) : envelope B x = 1 := by
  rw [envelope_eq]
  apply Real.smoothTransition.one_of_one_le
  linarith [(le_div_iff₀ (onset_pos B)).mpr hx]

theorem envelope_mem (B x : ℝ) : envelope B x ∈ Icc (0 : ℝ) 1 := by
  rw [envelope_eq]
  exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

def primitive (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, f t

theorem primitive_deriv {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (primitive f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem primitive_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (primitive f) := by
  have hd := primitive_deriv hf.continuous
  exact contDiff_infty_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt,
    by rwa [show deriv (primitive f) = f from funext fun t => (hd t).deriv]⟩

theorem primitive_zero {f : ℝ → ℝ} (hf : ∀ t ≤ onset B, f t = 0)
    (hx : x ≤ onset B) : primitive f x = 0 := by
  unfold primitive
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))
    (fun t ht => hf t (ht.2.trans (sup_le (onset_pos B).le hx)))]
  simp

def energy (B : ℝ) := primitive fun x => envelope B x ^ 2

theorem energy_smooth (B : ℝ) : ContDiff ℝ ∞ (energy B) :=
  primitive_smooth ((envelope_smooth B).pow 2)

theorem energy_zero (hx : x ≤ onset B) : energy B x = 0 :=
  primitive_zero (fun t ht => by simp [envelope_zero ht]) hx

theorem scale_eq (ε : ℝ) (hx : x ≤ onset B) : lineScale B ε x = x := by
  change x - 2 * ε ^ 2 * primitive (energy B) x = x
  rw [primitive_zero (fun _ ht => energy_zero ht) hx]
  ring

theorem scale_smooth (B ε : ℝ) : ContDiff ℝ ∞ (lineScale B ε) :=
  contDiff_id.sub (contDiff_const.mul (primitive_smooth (energy_smooth B)))

theorem scale_deriv (B ε : ℝ) :
    deriv (lineScale B ε) = fun x => 1 - 2 * ε ^ 2 * energy B x := by
  ext x
  exact ((hasDerivAt_id' x).sub ((primitive_deriv
    (energy_smooth B).continuous x).const_mul (2 * ε ^ 2))).deriv

theorem scale_second (B ε x : ℝ) :
    HasDerivAt (deriv (lineScale B ε)) (-2 * ε ^ 2 * envelope B x ^ 2) x := by
  rw [scale_deriv]
  convert ((primitive_deriv ((envelope_smooth B).pow 2).continuous x).const_mul
    (2 * ε ^ 2)).const_sub 1 using 1
  · rfl
  ring

def Small (B ε : ℝ) : Prop := 2 * ε ^ 2 * (4 * Real.exp B) ≤ 1 / 4

theorem eventually_small (B : ℝ) : ∃ e : ℝ, 0 < e ∧ ∀ ε ∈ Ioo (0 : ℝ) e, Small B ε := by
  have hc : Continuous (fun ε : ℝ => 2 * ε ^ 2 * (4 * Real.exp B)) := by fun_prop
  have he := hc.continuousAt (x := 0) |>.eventually (gt_mem_nhds
    (show 2 * (0 : ℝ) ^ 2 * (4 * Real.exp B) < 1 / 4 by norm_num))
  obtain ⟨e, ep, h⟩ := Metric.eventually_nhds_iff.mp he
  exact ⟨e, ep, fun ε hε => (h (y := ε) (by simpa [Real.dist_eq, abs_of_pos hε.1]
    using hε.2)).le⟩

theorem Small.slope (hs : Small B ε) (hx : x ≤ 4 * Real.exp B) :
    deriv (lineScale B ε) x ∈ Icc (3 / 4 : ℝ) 1 := by
  rw [scale_deriv]
  have hem : energy B x ∈ Icc (0 : ℝ) (4 * Real.exp B) := by
    by_cases ht : x ≤ onset B
    · rw [energy_zero ht]; exact ⟨le_rfl, by positivity⟩
    have h0 := (onset_pos B).le.trans (le_of_not_ge ht)
    refine ⟨intervalIntegral.integral_nonneg h0 (fun t _ => sq_nonneg _), ?_⟩
    have H := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) h0
      (((envelope_smooth B).pow 2).continuous.intervalIntegrable 0 x)
      (continuous_const (y := (1 : ℝ)) |>.intervalIntegrable 0 x)
      (fun t _ => by
        obtain ⟨hl, hu⟩ := envelope_mem B t
        nlinarith)
    exact le_trans H (by simpa using hx)
  unfold Small at hs
  constructor
  · linarith [mul_le_mul_of_nonneg_left hem.2 (show 0 ≤ 2 * ε ^ 2 by positivity)]
  · exact sub_le_self _ (mul_nonneg (by positivity) hem.1)

theorem Small.lower (hs : Small B ε) (hp : 0 ≤ x) (hx : x ≤ 4 * Real.exp B) :
    3 / 4 * x ≤ lineScale B ε x := by
  have hf := scale_smooth B ε
  have H := (convex_Icc (0 : ℝ) x).mul_sub_le_image_sub_of_le_deriv
    hf.continuous.continuousOn (hf.differentiable (by simp)).differentiableOn
    (fun _ ht => (hs.slope ((interior_subset ht).2.trans hx)).1)
    0 ⟨le_rfl, hp⟩ x ⟨hp, le_rfl⟩ hp
  simpa only [scale_eq ε (onset_pos B).le, sub_zero] using H

theorem Small.edge_le (hs : Small B ε) (hx : x ∈ domain B) : edge B ≤ lineScale B ε x := by
  rcases le_total x (onset B) with h | h
  · rw [scale_eq ε h]; exact hx.1
  · have hp := (onset_pos B).le.trans h
    linarith [edge_neg B, hs.lower hp hx.2]

theorem Small.radius_pos (hs : Small B ε) (hu : u ∈ domain B) (hv : v ∈ domain B)
    (huv : 0 < u + v) : 0 < radius B ε u v := by
  have aux : ∀ x ∈ domain B, onset B ≤ x → -edge B < lineScale B ε x := by
    intro x hx h
    unfold edge
    linarith [hs.lower ((onset_pos B).le.trans h) hx.2, onset_pos B]
  unfold radius
  rcases le_total u (onset B) with a | a
  · rcases le_total v (onset B) with b | b
    · rw [scale_eq ε a, scale_eq ε b]; positivity
    · linarith [hs.edge_le hu, aux v hv b]
  · linarith [hs.edge_le hv, aux u hu a]

variable {t : ℝ × ℝ} {f g : Profile} {a b c d e : ℝ}

/-! ## Coordinate calculus for profiles

The two gradients in Hess share their mixed entry. Symmetry of the second Fréchet
derivative supplies that equality at each smooth point. -/

structure Grad (f : Profile) (t : ℝ × ℝ) (a b : ℝ) : Prop where
  fst : HasDerivAt (fun x => f (x, t.2)) a t.1
  snd : HasDerivAt (fun y => f (t.1, y)) b t.2

theorem Grad.left (hf : Grad f t a b) : du f t = a := hf.fst.deriv
theorem Grad.right (hf : Grad f t a b) : dv f t = b := hf.snd.deriv

theorem Grad.congr (hf : Grad f t a b) (h : g =ᶠ[𝓝 t] f) : Grad g t a b :=
  ⟨hf.fst.congr_of_eventuallyEq ((continuous_id.prodMk (continuous_const (y := t.2)))
    |>.tendsto t.1 |>.eventually h),
   hf.snd.congr_of_eventuallyEq (((continuous_const (y := t.1)).prodMk continuous_id)
    |>.tendsto t.2 |>.eventually h)⟩

theorem grad_const (k : ℝ) : Grad (fun _ => k) t 0 0 :=
  ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩

theorem Grad.add (hf : Grad f t a b) (hg : Grad g t c d) :
    Grad (fun z => f z + g z) t (a+c) (b+d) :=
  ⟨hf.fst.add hg.fst, hf.snd.add hg.snd⟩

theorem Grad.neg (hf : Grad f t a b) : Grad (fun z => -f z) t (-a) (-b) :=
  ⟨hf.fst.neg, hf.snd.neg⟩

theorem Grad.sub (hf : Grad f t a b) (hg : Grad g t c d) :
    Grad (fun z => f z - g z) t (a-c) (b-d) :=
  ⟨hf.fst.sub hg.fst, hf.snd.sub hg.snd⟩

theorem Grad.mul (hf : Grad f t a b) (hg : Grad g t c d) :
    Grad (fun z => f z * g z) t (a*g t + f t*c) (b*g t + f t*d) :=
  ⟨hf.fst.mul hg.fst, hf.snd.mul hg.snd⟩

theorem Grad.scale (hf : Grad f t a b) (k : ℝ) :
    Grad (fun z => k * f z) t (k*a) (k*b) :=
  ⟨hf.fst.const_mul _, hf.snd.const_mul _⟩

theorem Grad.exp (hf : Grad f t a b) :
    Grad (fun z => Real.exp (f z)) t (Real.exp (f t)*a) (Real.exp (f t)*b) :=
  ⟨hf.fst.exp, hf.snd.exp⟩

structure Hess (f : Profile) (t : ℝ × ℝ) (a b c d e : ℝ) : Prop where
  base : Grad f t a b
  fst : Grad (du f) t c d
  snd : Grad (dv f) t d e

theorem grad_fderiv (hf : DifferentiableAt ℝ f t) :
    Grad f t (fderiv ℝ f t (1,0)) (fderiv ℝ f t (0,1)) :=
  ⟨hf.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_id' t.1).prodMk (hasDerivAt_const _ t.2)),
   hf.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const _ t.1).prodMk (hasDerivAt_id' t.2))⟩

theorem hess_smooth (hf : ContDiffAt ℝ ∞ f t) :
    Hess f t (du f t) (dv f t) (du (du f) t) (du (dv f) t) (dv (dv f) t) := by
  have h := grad_fderiv (hf.differentiableAt (by simp))
  have hd : DifferentiableAt ℝ (fderiv ℝ f) t :=
    (hf.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have aux (w : ℝ × ℝ) : Grad (fun z => fderiv ℝ f z w) t
      (fderiv ℝ (fderiv ℝ f) t (1,0) w) (fderiv ℝ (fderiv ℝ f) t (0,1) w) := by
    constructor
    · simpa only [Function.comp_def, map_zero, add_zero] using (hd.hasFDerivAt.comp_hasDerivAt (f := fun x => (x, t.2)) (f' := (1,0)) t.1
        ((hasDerivAt_id' t.1).prodMk (hasDerivAt_const _ t.2))).clm_apply (hasDerivAt_const _ w)
    · simpa only [Function.comp_def, map_zero, add_zero] using (hd.hasFDerivAt.comp_hasDerivAt (f := fun y => (t.1,y)) (f' := (0,1)) t.2
        ((hasDerivAt_const _ t.1).prodMk (hasDerivAt_id' t.2))).clm_apply (hasDerivAt_const _ w)
  have ev := (hf.of_le (m := 1) (by simp)).eventually (by simp)
  have hu := (aux (1,0)).congr (g := du f) (ev.mono fun z hz =>
    (grad_fderiv (hz.differentiableAt one_ne_zero)).left)
  have hv := (aux (0,1)).congr (g := dv f) (ev.mono fun z hz =>
    (grad_fderiv (hz.differentiableAt one_ne_zero)).right)
  rw [hf.isSymmSndFDerivAt (by simp) (0,1) (1,0)] at hu
  rw [hu.left, hv.left, hv.right, h.left, h.right]
  exact ⟨h, hu, hv⟩

theorem hess_const (k : ℝ) : Hess (fun _ => k) t 0 0 0 0 0 := by
  simpa [du, dv] using hess_smooth (t := t) (f := fun _ => k) contDiffAt_const

def rad (B ε : ℝ) : Profile := fun z => radius B ε z.1 z.2

theorem rad_smooth (B ε : ℝ) : ContDiff ℝ ∞ (rad B ε) :=
  (((scale_smooth B ε).comp contDiff_fst).add
    ((scale_smooth B ε).comp contDiff_snd)).div_const _

theorem scale_hd (B ε x : ℝ) : HasDerivAt (lineScale B ε) (deriv (lineScale B ε) x) x :=
  ((scale_smooth B ε).differentiable (by simp) x).hasDerivAt

theorem rad_grad (B ε : ℝ) (t : ℝ × ℝ) :
    Grad (rad B ε) t (deriv (lineScale B ε) t.1 / 2) (deriv (lineScale B ε) t.2 / 2) :=
  ⟨((scale_hd B ε t.1).add_const (lineScale B ε t.2)).div_const 2, ((scale_hd B ε t.2).const_add (lineScale B ε t.1)).div_const 2⟩

theorem rad_hess (B ε : ℝ) (t : ℝ × ℝ) :
    Hess (rad B ε) t (deriv (lineScale B ε) t.1 / 2) (deriv (lineScale B ε) t.2 / 2)
      (-ε ^ 2 * envelope B t.1 ^ 2) 0 (-ε ^ 2 * envelope B t.2 ^ 2) := by
  refine ⟨rad_grad B ε t, ?_, ?_⟩
  · rw [show du (rad B ε) = _ from funext fun z => (rad_grad B ε z).left]
    constructor
    · convert (scale_second B ε t.1).div_const 2 using 1; ring
    · exact hasDerivAt_const (𝕜 := ℝ) _ (deriv (lineScale B ε) _ / 2)
  · rw [show dv (rad B ε) = _ from funext fun z => (rad_grad B ε z).right]
    constructor
    · exact hasDerivAt_const (𝕜 := ℝ) _ (deriv (lineScale B ε) _ / 2)
    · convert (scale_second B ε t.2).div_const 2 using 1; ring

theorem grad_smooth (hf : ContDiffAt ℝ ∞ f t) : Grad f t (du f t) (dv f t) :=
  (hess_smooth hf).base

theorem Hess.add {a' b' c' d' e' : ℝ} (hf : Hess f t a b c d e)
    (hg : Hess g t a' b' c' d' e') (h : ∀ᶠ z in 𝓝 t,
      ContDiffAt ℝ ∞ f z ∧ ContDiffAt ℝ ∞ g z) :
    Hess (fun z => f z + g z) t (a+a') (b+b') (c+c') (d+d') (e+e') := by
  refine ⟨hf.base.add hg.base, (hf.fst.add hg.fst).congr ?_, (hf.snd.add hg.snd).congr ?_⟩
  · exact h.mono fun _ hz => ((grad_smooth hz.1).add (grad_smooth hz.2)).left
  · exact h.mono fun _ hz => ((grad_smooth hz.1).add (grad_smooth hz.2)).right

theorem Hess.neg (hf : Hess f t a b c d e) (h : ∀ᶠ z in 𝓝 t, ContDiffAt ℝ ∞ f z) :
    Hess (fun z => -f z) t (-a) (-b) (-c) (-d) (-e) :=
  ⟨hf.base.neg, hf.fst.neg.congr (h.mono fun _ hz => (grad_smooth hz).neg.left),
    hf.snd.neg.congr (h.mono fun _ hz => (grad_smooth hz).neg.right)⟩

theorem Grad.div (hf : Grad f t a b) (hg : Grad g t c d) (hn : g t ≠ 0) :
    Grad (fun z => f z / g z) t ((a*g t - f t*c)/g t^2) ((b*g t - f t*d)/g t^2) :=
  ⟨hf.fst.div hg.fst hn, hf.snd.div hg.snd hn⟩

theorem Grad.log (hf : Grad f t a b) (hn : f t ≠ 0) :
    Grad (fun z => Real.log (f z)) t (a/f t) (b/f t) :=
  ⟨hf.fst.log hn, hf.snd.log hn⟩

theorem Hess.log (hf : Hess f t a b c d e) (h : ContDiffAt ℝ ∞ f t) (hn : f t ≠ 0) :
    Hess (fun z => Real.log (f z)) t (a/f t) (b/f t)
      ((c*f t-a*a)/f t^2) ((d*f t-a*b)/f t^2) ((e*f t-b*b)/f t^2) := by
  have ev := ((h.of_le (m := 1) (by simp)).eventually (by simp)).and
    (h.continuousAt.eventually_ne hn)
  have hu := hf.fst.div hf.base hn
  have hv := hf.snd.div hf.base hn
  rw [hf.base.left] at hu
  rw [hf.base.right, mul_comm b a] at hv
  refine ⟨hf.base.log hn, hu.congr ?_, hv.congr ?_⟩
  · apply ev.mono
    intro z hz
    have m := grad_fderiv (hz.1.differentiableAt one_ne_zero)
    exact (m.log hz.2).left.trans (by simp only [m.left])
  · apply ev.mono
    intro z hz
    have m := grad_fderiv (hz.1.differentiableAt one_ne_zero)
    exact (m.log hz.2).right.trans (by simp only [m.right])

/-! ## The sparse connection and its derivatives -/

def uv (p : Point) : ℝ × ℝ := (p 0, p 1)

theorem uv_smooth : ContDiff ℝ ∞ uv := by unfold uv; fun_prop

def vector (A U X : ℝ) : Point := ![A,A,U,X]

def triple (A U X : Profile) : MetricData := fun q => vector (A (uv q)) (U (uv q)) (X (uv q))

def chooseDir {α : Type} [Zero α] (a b : α) (i : Fin 4) : α :=
  if i = 0 then a else if i = 1 then b else 0

theorem Grad.coord (hf : Grad f (uv p) a b) (i : Fin 4) :
    dCoord i (fun q => f (uv q)) p = chooseDir a b i := by
  fin_cases i <;> simp [dCoord, uv, chooseDir]
  · simpa only [add_zero] using (deriv_comp_const_add (fun x => f (x,p 1)) (p 0) 0).trans
      (by rw [add_zero]; exact hf.left : _ = a)
  · simpa only [add_zero] using (deriv_comp_const_add (fun x => f (p 0,x)) (p 1) 0).trans
      (by rw [add_zero]; exact hf.right : _ = b)

variable {A U X : Profile} {r s l m n o : ℝ}

theorem tripleD (ha : Grad A (uv p) r s) (hu : Grad U (uv p) l m)
    (hx : Grad X (uv p) n o) (i j k : Fin 4) :
    dCoord i (entry (triple A U X) j k) p =
      if k = mate j then chooseDir (vector r l n j) (vector s m o j) i else 0 := by
  by_cases h : k = mate j
  · subst k; unfold entry; simp only [↓reduceIte]
    fin_cases j
    · exact ha.coord i
    · exact ha.coord i
    · exact hu.coord i
    · exact hx.coord i
  · simp [entry, h, dCoord]

abbrev Connection := Fin 4 → Fin 4 → Fin 4 → ℝ

def table (a b u v x y p q r s : ℝ) : Connection := fun k i j =>
  if k = 0 then
    if i = 0 ∧ j = 0 then a else if i = 2 ∧ j = 2 then p else if i = 3 ∧ j = 3 then r else 0
  else if k = 1 then
    if i = 1 ∧ j = 1 then b else if i = 2 ∧ j = 2 then q else if i = 3 ∧ j = 3 then s else 0
  else if k = 2 then
    if i = 0 ∧ j = 2 ∨ j = 0 ∧ i = 2 then u else if i = 1 ∧ j = 2 ∨ j = 1 ∧ i = 2 then v else 0
  else
    if i = 0 ∧ j = 3 ∨ j = 0 ∧ i = 3 then x else if i = 1 ∧ j = 3 ∨ j = 1 ∧ i = 3 then y else 0

def rawD (a b u v x y : ℝ) (i j k : Fin 4) : ℝ :=
  if k = mate j then chooseDir (vector a u x j) (vector b v y j) i else 0

set_option maxHeartbeats 2000000 in
theorem table_calc (A U X a b u v x y : ℝ) (ha : A ≠ 0) (hu : U ≠ 0) (hx : X ≠ 0)
    (k i j : Fin 4) :
    let D := rawD (A*a) (A*b) (2*U*u) (2*U*v) (2*X*x) (2*X*y)
    (vector A U X (mate k))⁻¹ / 2 *
      (D i j (mate k) + D j i (mate k) - D (mate k) i j) =
    table a b u v x y (-U/A*v) (-U/A*u) (-X/A*y) (-X/A*x) k i j := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [table, rawD, mate, chooseDir, vector] <;> field_simp <;> ring

theorem gamma_triple (ha : Grad A (uv p) (A (uv p) * a) (A (uv p) * b))
    (hu : Grad U (uv p) (2 * U (uv p) * l) (2 * U (uv p) * m))
    (hx : Grad X (uv p) (2 * X (uv p) * n) (2 * X (uv p) * o))
    (hA : A (uv p) ≠ 0) (hU : U (uv p) ≠ 0) (hX : X (uv p) ≠ 0)
    (k i j : Fin 4) :
    christoffel (triple A U X) k i j p =
    table a b l m n o (-U (uv p)/A (uv p)*m) (-U (uv p)/A (uv p)*l)
      (-X (uv p)/A (uv p)*o) (-X (uv p)/A (uv p)*n) k i j := by
  simp only [christoffel, tripleD ha hu hx]
  exact table_calc _ _ _ _ _ _ _ _ _ hA hU hX k i j

def exponentMetric (A U X : Profile) : MetricData :=
  triple (fun z => -(1/2) * Real.exp (2*A z))
    (fun z => Real.exp (2*U z)) (fun z => Real.exp (2*X z))

def ratio (A U : Profile) : Profile := fun z => 2 * Real.exp (2 * U z - 2 * A z)

def coeff (a b u v x y M N : ℝ) : Connection :=
  table (2*a) (2*b) u v x y (M*v) (M*u) (N*y) (N*x)

theorem gamma_exp (ha : Grad A (uv p) a b) (hu : Grad U (uv p) l m)
    (hx : Grad X (uv p) n o) (k i j : Fin 4) :
    christoffel (exponentMetric A U X) k i j p =
    coeff a b l m n o (ratio A U (uv p)) (ratio A X (uv p)) k i j := by
  have he : Grad (fun z => -(1/2) * Real.exp (2 * A z)) (uv p)
      (-(1/2) * Real.exp (2*A (uv p)) * (2*a)) (-(1/2) * Real.exp (2*A (uv p)) * (2*b)) := by
    simpa only [mul_assoc] using ((ha.scale 2).exp.scale (-(1/2)))
  have aux (F : Profile) (d e : ℝ) (h : Grad F (uv p) d e) :
      Grad (fun z => Real.exp (2*F z)) (uv p)
        (2*Real.exp (2*F (uv p))*d) (2*Real.exp (2*F (uv p))*e) := by
    convert (h.scale 2).exp using 1 <;> ring
  unfold exponentMetric
  rw [gamma_triple he (aux U l m hu) (aux X n o hx) (by simp) (by positivity) (by positivity)]
  have eq (F : Profile) : -Real.exp (2*F (uv p)) / (-(1/2)*Real.exp (2*A (uv p))) =
      ratio A F (uv p) := by
    rw [ratio, Real.exp_sub]
    ring
  rw [eq, eq]
  rfl

theorem dCoord_congr {f g : Point → ℝ} (h : f =ᶠ[𝓝 p] g) (i : Fin 4) :
    dCoord i f p = dCoord i g p := by
  have hc : Continuous (fun x : ℝ => fun j => p j + if j = i then x else 0) := by
    apply continuous_pi
    intro j
    split <;> fun_prop
  have ht : Tendsto (fun x : ℝ => fun j => p j + if j = i then x else 0) (𝓝 0) (𝓝 p) := by
    simpa using hc.tendsto 0
  exact (show (fun x : ℝ => f (fun j => p j + (if j = i then x else 0))) =ᶠ[𝓝 0]
    (fun x => g (fun j => p j + (if j = i then x else 0))) from ht.eventually h).deriv_eq

theorem table_grad {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ f₀ : Profile}
    {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₀ : ℝ}
    (h₁ : Grad f₁ t a₁ b₁) (h₂ : Grad f₂ t a₂ b₂) (h₃ : Grad f₃ t a₃ b₃)
    (h₄ : Grad f₄ t a₄ b₄) (h₅ : Grad f₅ t a₅ b₅) (h₆ : Grad f₆ t a₆ b₆)
    (h₇ : Grad f₇ t a₇ b₇) (h₈ : Grad f₈ t a₈ b₈) (h₉ : Grad f₉ t a₉ b₉)
    (h₀ : Grad f₀ t a₀ b₀) (k i j : Fin 4) :
    Grad (fun z => table (f₁ z) (f₂ z) (f₃ z) (f₄ z) (f₅ z) (f₆ z)
      (f₇ z) (f₈ z) (f₉ z) (f₀ z) k i j) t
      (table a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₀ k i j)
      (table b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₀ k i j) := by
  unfold table
  split_ifs <;> first | assumption | exact grad_const 0

def delta (M a l : ℝ) : ℝ := M * (2*l - 2*a)

theorem grad_ratio (ha : Grad A t a b) (hu : Grad U t l m) :
    Grad (ratio A U) t (delta (ratio A U t) a l) (delta (ratio A U t) b m) := by
  unfold delta ratio
  simp only [mul_assoc]
  exact (((hu.scale 2).sub (ha.scale 2)).exp.scale 2)

def diffCoeff (da db du' dv' dx dy M N dM dN u v x y : ℝ) : Connection :=
  table (2*da) (2*db) du' dv' dx dy (dM*v + M*dv') (dM*u + M*du')
    (dN*y + N*dy) (dN*x + N*dx)

variable {aa ab bb ll lm mm nn no oo : ℝ}

theorem gamma_diff (ha : Hess A (uv p) a b aa ab bb)
    (hu : Hess U (uv p) l m ll lm mm) (hx : Hess X (uv p) n o nn no oo)
    (he : ∀ᶠ z in 𝓝 (uv p), ContDiffAt ℝ ∞ A z ∧ ContDiffAt ℝ ∞ U z ∧ ContDiffAt ℝ ∞ X z)
    (i k j w : Fin 4) :
    let M := ratio A U (uv p)
    let N := ratio A X (uv p)
    dCoord i (christoffel (exponentMetric A U X) k j w) p =
      chooseDir (diffCoeff aa ab ll lm nn no M N (delta M a l) (delta N a n) l m n o k j w)
        (diffCoeff ab bb lm mm no oo M N (delta M b m) (delta N b o) l m n o k j w) i := by
  have hm := grad_ratio ha.base hu.base
  have hn := grad_ratio ha.base hx.base
  have H := table_grad (ha.fst.scale 2) (ha.snd.scale 2) hu.fst hu.snd hx.fst hx.snd
    (hm.mul hu.snd) (hm.mul hu.fst) (hn.mul hx.snd) (hn.mul hx.fst) k j w
  rw [hu.base.right, hu.base.left, hx.base.right, hx.base.left] at H
  refine Eq.trans (dCoord_congr ?_ i) (H.coord i)
  exact ((uv_smooth.continuous.tendsto p).eventually he).mono fun _ hz =>
    gamma_exp (grad_smooth hz.1) (grad_smooth hz.2.1) (grad_smooth hz.2.2) k j w

/-! ## Ricci contraction

The two derivative tables are contracted independently of the profile calculation.
On the positive-radius region we can then substitute the logarithmic orbit factors. -/

def contraction (T D E : Connection) (i j : Fin 4) : ℝ :=
  ∑ k : Fin 4,
    (chooseDir (D k i j) (E k i j) k - chooseDir (D k i k) (E k i k) j +
      ∑ w : Fin 4, (T k k w * T w i j - T k j w * T w k i))

def blocks (x y z w r : ℝ) (i j : Fin 4) : ℝ :=
  if i = 0 ∧ j = 0 then x else if i = 1 ∧ j = 1 then y else
  if i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 then z else
  if i = 2 ∧ j = 2 then w else if i = 3 ∧ j = 3 then r else 0

def curvature (a b ab l m ll lm mm n o nn no oo M N : ℝ) :=
  blocks (-ll-nn+2*a*(l+n)-l^2-n^2) (-mm-oo+2*b*(m+o)-m^2-o^2)
    (-2*ab-lm-no-l*m-n*o) (M*(2*lm+l*(m+o)+m*(l+n))) (N*(2*no+n*(m+o)+o*(l+n)))

set_option maxHeartbeats 4000000 in
theorem contraction_calc (a b aa ab bb l m ll lm mm n o nn no oo M N : ℝ) (i j : Fin 4) :
    contraction (coeff a b l m n o M N)
      (diffCoeff aa ab ll lm nn no M N (delta M a l) (delta N a n) l m n o)
      (diffCoeff ab bb lm mm no oo M N (delta M b m) (delta N b o) l m n o) i j =
    curvature a b ab l m ll lm mm n o nn no oo M N i j := by
  fin_cases i <;> fin_cases j <;>
    simp [contraction, Fin.sum_univ_four, coeff, diffCoeff, chooseDir, curvature, blocks, table,
      delta] <;> ring

theorem ricci_exp (ha : Hess A (uv p) a b aa ab bb)
    (hu : Hess U (uv p) l m ll lm mm) (hx : Hess X (uv p) n o nn no oo)
    (he : ∀ᶠ z in 𝓝 (uv p), ContDiffAt ℝ ∞ A z ∧ ContDiffAt ℝ ∞ U z ∧ ContDiffAt ℝ ∞ X z)
    (i j : Fin 4) :
    ricci (exponentMetric A U X) i j p =
    curvature a b ab l m ll lm mm n o nn no oo (ratio A U (uv p)) (ratio A X (uv p)) i j := by
  simp only [ricci, gamma_diff ha hu hx he, gamma_exp ha.base hu.base hx.base]
  exact contraction_calc _ _ aa _ bb _ _ _ _ _ _ _ _ _ _ _ _ i j

theorem gamma_congr {g g' : MetricData} (h : g =ᶠ[𝓝 p] g') (k i j : Fin 4) :
    christoffel g k i j p = christoffel g' k i j p := by
  have H (a b : Fin 4) : entry g a b =ᶠ[𝓝 p] entry g' a b := by
    exact h.mono fun q hq => by simp [entry, hq]
  simp only [christoffel, h.self_of_nhds, dCoord_congr (H _ _)]

theorem ricci_congr {g g' : MetricData} (h : g =ᶠ[𝓝 p] g') (i j : Fin 4) :
    ricci g i j p = ricci g' i j p := by
  have H (a b c : Fin 4) : christoffel g a b c =ᶠ[𝓝 p] christoffel g' a b c :=
    h.eventuallyEq_nhds.mono fun _ hq => gamma_congr hq a b c
  simp only [ricci, gamma_congr h, dCoord_congr (H _ _ _)]

def baseExp (P G : Profile) : Profile := fun z => G z + P z
def boostExp (B ε : ℝ) (P : Profile) : Profile := fun z => Real.log (rad B ε z) + P z
def transExp (P : Profile) : Profile := fun z => -P z

theorem ripple_local (P G : Profile) (hr : 0 < rad B ε (uv p)) :
    ripple B ε P G =ᶠ[𝓝 p]
      exponentMetric (baseExp P G) (boostExp B ε P) (transExp P) := by
  have hc := ((rad_smooth B ε).comp uv_smooth).continuous
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hr)] with q hq
  change 0 < rad B ε (uv q) at hq
  have Eq : Real.exp (2*boostExp B ε P (uv q)) =
      rad B ε (uv q)^2 * Real.exp (2*P (uv q)) := by
    rw [boostExp, mul_add, Real.exp_add, two_mul, Real.exp_add, Real.exp_log hq, sq]
  change vector (-Real.exp (2*baseExp P G (uv q)) / 2)
      (rad B ε (uv q)^2 * Real.exp (2*P (uv q))) (Real.exp (-2*P (uv q))) =
    vector (-(1/2) * Real.exp (2*baseExp P G (uv q))) (Real.exp (2*boostExp B ε P (uv q)))
      (Real.exp (2* -P (uv q)))
  rw [Eq, mul_neg, neg_mul, neg_mul]
  congr 1
  ring

theorem ripple_algebra (a b ab l m ll lm mm u v uu vv R M N : ℝ) (hr : 0 < R) :
    curvature (a+l) (b+m) (ab+lm) (u/R+l) (v/R+m)
      ((uu*R-u*u)/R^2+ll) ((0*R-u*v)/R^2+lm) ((vv*R-v*v)/R^2+mm)
      (-l) (-m) (-ll) (-lm) (-mm) M N =
    blocks ((-uu+2*u*a-2*R*l^2)/R) ((-vv+2*v*b-2*R*m^2)/R)
      (-2*(ab+l*m)-(2*R*lm+v*l+u*m)/R)
      (M*((2*R*lm+v*l+u*m)/R)) (N*(-((2*R*lm+v*l+u*m)/R))) := by
  unfold curvature
  congr 1 <;> field_simp <;> ring

theorem ricci_ripple (hp : Hess P (uv p) l m ll lm mm)
    (hg : Hess G (uv p) a b aa ab bb)
    (hr : 0 < rad B ε (uv p))
    (he : ∀ᶠ z in 𝓝 (uv p), ContDiffAt ℝ ∞ P z ∧ ContDiffAt ℝ ∞ G z)
    (i j : Fin 4) :
    let R := rad B ε (uv p)
    let u := deriv (lineScale B ε) (p 0)
    let v := deriv (lineScale B ε) (p 1)
    let W := (2*R*lm+v/2*l+u/2*m)/R
    blocks ((-(-ε ^ 2 * envelope B (p 0) ^ 2)+2*(u/2)*a-2*R*l^2)/R)
      ((-(-ε ^ 2 * envelope B (p 1) ^ 2)+2*(v/2)*b-2*R*m^2)/R)
      (-2*(ab+l*m)-W)
      (ratio (baseExp P G) (boostExp B ε P) (uv p)*W)
      (ratio (baseExp P G) (transExp P) (uv p)*(-W)) i j =
    ricci (ripple B ε P G) i j p := by
  have er : ∀ᶠ z in 𝓝 (uv p), ContDiffAt ℝ ∞ (fun z => Real.log (rad B ε z)) z :=
    ((rad_smooth B ε).continuous.continuousAt.eventually_ne hr.ne').mono fun _ hz =>
      (rad_smooth B ε).contDiffAt.log hz
  have ep := he.mono fun _ hz => hz.1
  have ha := hg.add hp (he.mono fun _ hz => hz.symm)
  have hu := ((rad_hess B ε (uv p)).log (rad_smooth B ε).contDiffAt hr.ne').add hp (er.and ep)
  have hx := hp.neg ep
  rw [ricci_congr (ripple_local P G hr)]
  have e := ricci_exp ha hu hx ((he.and er).mono fun _ hz =>
    ⟨hz.1.2.add hz.1.1, hz.2.add hz.1.1, hz.1.1.neg⟩) i j
  rw [ripple_algebra _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr] at e
  exact e.symm

theorem slab_u (hp : p ∈ slab B) : p 0 ∈ domain B := Ioo_subset_Icc_self hp.1
theorem slab_v (hp : p ∈ slab B) : p 1 ∈ domain B := Ioo_subset_Icc_self hp.2.1

theorem Small.pos (hs : Small B ε) (hp : p ∈ slab B) : 0 < rad B ε (uv p) :=
  hs.radius_pos (slab_u hp) (slab_v hp) hp.2.2.1

theorem slab_nhds (hp : p ∈ slab B) :
    ∀ᶠ z in 𝓝 (uv p), z.1 ∈ domain B ∧ z.2 ∈ domain B := by
  have ha : domain B ∈ 𝓝 (p 0) :=
    mem_of_superset (Ioo_mem_nhds hp.1.1 hp.1.2) Ioo_subset_Icc_self
  have hb : domain B ∈ 𝓝 (p 1) :=
    mem_of_superset (Ioo_mem_nhds hp.2.1.1 hp.2.1.2) Ioo_subset_Icc_self
  rw [nhds_prod_eq]
  exact prod_mem_prod ha hb

theorem lorentz_of_smooth (hs : Small B ε)
    (he : ∀ p ∈ slab B, ContDiffAt ℝ ∞ P (uv p) ∧ ContDiffAt ℝ ∞ G (uv p)) :
    Lorentz B (ripple B ε P G) := by
  constructor
  · intro i p hp
    apply ContDiffAt.contDiffWithinAt
    have hp' : ContDiffAt ℝ ∞ (fun q => P (q 0, q 1)) p :=
      (he p hp).1.comp p uv_smooth.contDiffAt
    have hg' : ContDiffAt ℝ ∞ (fun q => G (q 0, q 1)) p :=
      (he p hp).2.comp p uv_smooth.contDiffAt
    have hr : ContDiffAt ℝ ∞ (fun q => radius B ε (q 0) (q 1)) p :=
      ((rad_smooth B ε).comp uv_smooth).contDiffAt
    have E := ((contDiffAt_const (c := (2 : ℝ))).mul (hg'.add hp')).exp.neg.div_const 2
    fin_cases i <;> simp [ripple]
    · exact E
    · exact E
    · exact (hr.pow 2).mul ((contDiffAt_const.mul hp').exp)
    · exact (contDiffAt_const.mul hp').neg.exp
  · intro p hp
    have hr : 0 < radius B ε (p 0) (p 1) := hs.pos hp
    exact ⟨rfl, div_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos _)) (by norm_num),
      mul_pos (pow_pos hr _) (Real.exp_pos _), Real.exp_pos _⟩

theorem flat_of_zero (he : ∀ p ∈ slab B, p 0 < onset B → p 1 < onset B →
    P (uv p) = 0 ∧ G (uv p) = 0) : FlatStart B (ripple B ε P G) := by
  intro p hp hu hv
  obtain ⟨h₁, h₂⟩ := he p hp hu hv
  simp only [uv] at h₁ h₂
  simp [ripple, flat, radius, h₁, h₂, scale_eq ε hu.le, scale_eq ε hv.le]

theorem Wave.regular (hw : Wave B ε h P G) (hp : p ∈ slab B) :
    ∀ᶠ z in 𝓝 (uv p), ContDiffAt ℝ ∞ P z ∧ ContDiffAt ℝ ∞ G z := by
  apply (slab_nhds hp).mono
  intro z hz
  have H := hw.2.1 z.1 hz.1 z.2 hz.2
  exact ⟨H.1,H.2.1⟩

theorem Wave.mixed (hw : Wave B ε h P G) (hs : Small B ε) (hp : p ∈ slab B) :
    du (dv G) (uv p) = -(du P (uv p) * dv P (uv p)) := by
  obtain ⟨hP, hG⟩ := (hw.regular hp).self_of_nhds
  have dp := (hess_smooth hP).fst.snd
  have dg := (hess_smooth hG).fst.snd
  let D := deriv (lineScale B ε) (p 0)
  have hd : D ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3/4)
    (hs.slope (slab_u hp).2).1)
  have dr := (rad_grad B ε (uv p)).snd
  have eq : (fun y => D * du G (p 0,y)) =ᶠ[𝓝 (p 1)]
      (fun y => 2 * radius B ε (p 0) y * du P (p 0,y)^2 - ε^2 * envelope B (p 0)^2) := by
    filter_upwards [Ioo_mem_nhds hp.2.1.1 hp.2.1.2] with y hy
    exact (hw.2.1 _ (slab_u hp) _ (Ioo_subset_Icc_self hy)).2.2.2.2.1
  have H := (dg.const_mul D).unique
    ((((dr.const_mul 2).mul (dp.pow 2)).sub_const (ε^2 * envelope B (p 0)^2)).congr_of_eventuallyEq eq)
  have H' := (hw.2.1 _ (slab_u hp) _ (slab_v hp)).2.2.2.1
  apply mul_left_cancel₀ hd
  rw [H]
  unfold D uv rad
  simp only [Pi.pow_apply]
  linear_combination du P (p 0,p 1) * H'

theorem Wave.vacuum (hw : Wave B ε h P G) (hs : Small B ε) (hp : p ∈ slab B)
    (i j : Fin 4) : ricci (ripple B ε P G) i j p = 0 := by
  have he := hw.regular hp
  obtain ⟨hP, hG⟩ := he.self_of_nhds
  have H := ricci_ripple (hess_smooth hP) (hess_smooth hG) (hs.pos hp) he i j
  obtain ⟨hw',hu,hv⟩ := (hw.2.1 _ (slab_u hp) _ (slab_v hp)).2.2.2
  have W : 2 * rad B ε (uv p) * du (dv P) (uv p) +
      deriv (lineScale B ε) (p 1)/2*du P (uv p) + deriv (lineScale B ε) (p 0)/2*dv P (uv p) = 0 := by
    unfold rad uv
    linarith
  rw [← H]
  rw [hw.mixed hs hp, W, mul_div_cancel₀ _ (two_ne_zero' ℝ), mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  simp only [rad, uv, hu, hv]
  ring_nf
  simp [blocks]

theorem Wave.geometry (hw : Wave B ε h P G) (hs : Small B ε) :
    Lorentz B (ripple B ε P G) ∧ FlatStart B (ripple B ε P G) ∧
      ∀ p ∈ slab B, ∀ i j : Fin 4, ricci (ripple B ε P G) i j p = 0 :=
  ⟨lorentz_of_smooth hs fun _ hp => (hw.regular hp).self_of_nhds,
    flat_of_zero fun _ hp hu hv =>
      (hw.2.1 _ (slab_u hp) _ (slab_v hp)).2.2.1 hu.le hv.le,
    fun _ hp => hw.vacuum hs hp⟩

theorem Small.background_ricci (hs : Small B ε) (hp : p ∈ slab B) :
    ricci (background B ε) 0 0 p = ε ^ 2 * envelope B (p 0) ^ 2 / radius B ε (p 0) (p 1) := by
  have H := ricci_ripple (hess_const 0) (hess_const 0) (hs.pos hp)
    (Eventually.of_forall fun _ => ⟨contDiffAt_const, contDiffAt_const⟩) 0 0
  simpa [blocks, rad, uv, background] using H.symm

theorem test_point (hB : 0 < B) : ![1,1,0,0] ∈ slab B := by
  have he : 1 < Real.exp B := Real.one_lt_exp_iff.mpr hB
  simp [slab]
  exact ⟨⟨by linarith [edge_neg B], by linarith⟩, add_pos hB (by have := onset_pos B; positivity)⟩

theorem Small.background_geometry (hs : Small B ε) (hB : 0 < B) (hε : 0 < ε) :
    Lorentz B (background B ε) ∧ FlatStart B (background B ε) ∧
    (∀ p ∈ slab B, ricci (background B ε) 0 0 p =
      ε ^ 2 * envelope B (p 0) ^ 2 / radius B ε (p 0) (p 1)) ∧
    0 < ricci (background B ε) 0 0 ![1, 1, 0, 0] := by
  refine ⟨lorentz_of_smooth hs (fun _ _ => ⟨contDiffAt_const,contDiffAt_const⟩),
    flat_of_zero (fun _ _ _ _ => ⟨rfl,rfl⟩), fun _ => hs.background_ricci, ?_⟩
  rw [hs.background_ricci (test_point hB)]
  apply div_pos _ (hs.pos (test_point hB))
  change 0 < ε ^ 2 * envelope B 1 ^ 2
  rw [envelope_one (by linarith [onset_le hB])]
  positivity
variable {σ z : ℝ}

/-! ## The background fan and the area of an angular variation -/

def straight : Fan where
  pos := initialPath
  vel := fun σ a b _ => launch σ a b
  clock := fun _ a b z => frequency a b * z

theorem freq_ge (a b : ℝ) : 1 ≤ frequency a b :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_cosh a) (Real.one_le_cosh b)

theorem freq_pos (a b : ℝ) : 0 < frequency a b := zero_lt_one.trans_le (freq_ge a b)

theorem exp_pair (a : ℝ) : Real.exp a * Real.exp (-a) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

theorem Direction.sign (hd : Direction B σ a b) : σ * σ = 1 := by
  rcases hd.1 with rfl | rfl <;> norm_num

theorem Direction.slab (hd : Direction B σ a b) (hz : z ∈ Ioc (0 : ℝ) 2) :
    initialPath σ a b z ∈ GravityRipples.slab B := by
  have hz' := hz.1
  have aux (x : ℝ) (hx : x < B) :
      Real.exp x * z ∈ Ioo (edge B) (4 * Real.exp B) := by
    refine ⟨(edge_neg B).trans (by positivity), ?_⟩
    have he := Real.exp_lt_exp.mpr hx
    nlinarith [Real.exp_pos x, mul_le_mul_of_nonneg_left hz.2 (Real.exp_pos x).le]
  have hv : -a < B := by linarith [(abs_lt.mp hd.2.1).1]
  have ha := aux a (abs_lt.mp hd.2.1).2
  have hb := aux (-a) hv
  have hs : |σ| = 1 := by rcases hd.1 with rfl | rfl <;> norm_num
  simp only [GravityRipples.slab, mem_ofPred_eq, initialPath, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  refine ⟨ha,hb,by positivity,lt_trans hd.2.2 (lt_add_of_pos_right _ (div_pos (by norm_num)
    (onset_pos B))), ?_⟩
  change |σ * z| < 3
  rw [abs_mul, hs, one_mul, abs_of_pos hz']
  linarith [hz.2]

theorem background_acceleration (hr : 0 < rad B ε (uv p)) (w : Point) (hw : w 2 = 0) :
    acceleration (background B ε) p w = 0 := by
  have he := ripple_local (fun _ => 0) (fun _ => 0) hr
  have ha : Grad (baseExp (fun _ => 0) (fun _ => 0)) (uv p) 0 0 := grad_const _
  have hx : Grad (transExp (fun _ => 0)) (uv p) 0 0 := grad_const _
  have hu := ((rad_grad B ε (uv p)).log hr.ne').add (grad_const 0)
  ext k
  unfold acceleration background
  simp only [gamma_congr he, gamma_exp (U := boostExp B ε (fun _ => 0)) ha hu hx, Fin.sum_univ_four]
  fin_cases k <;> simp [coeff, table, hw]

theorem launch_null (hd : Direction B σ a b) (B' ε : ℝ) (p : Point) :
    pairing (background B' ε) p (launch σ a b) (launch σ a b) = 0 := by
  simp [pairing, background, ripple, launch, Fin.sum_univ_four, mate]
  linear_combination (frequency a b)⁻¹^2 * hd.sign - (frequency a b)⁻¹^2 * exp_pair a

theorem initial_da (σ a b z : ℝ) :
    HasDerivAt (fun x => initialPath σ x b z)
      ![Real.exp a * z, -(Real.exp (-a) * z), 0, 0] a := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [initialPath] <;> try exact hasDerivAt_const _ _
  · exact (Real.hasDerivAt_exp a).mul_const _
  · simpa using (hasDerivAt_id' a).neg.exp.mul_const z

theorem initial_db (σ a b z : ℝ) :
    HasDerivAt (fun y => initialPath σ a y z) ![0,0,1,0] b := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [initialPath] <;> try exact hasDerivAt_const _ _

  exact hasDerivAt_id' b
theorem initial_dz (σ a b z : ℝ) :
    HasDerivAt (initialPath σ a b) ![Real.exp a, Real.exp (-a), 0, σ] z := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [initialPath] <;> try exact hasDerivAt_const _ _
  all_goals simpa using (hasDerivAt_id' z).const_mul _

theorem Small.straight_rays (hs : Small B ε) : Rays B (background B ε) straight := by
  intro σ a b hd
  have hn := freq_pos a b
  have hk : σ * launch σ a b 3 = (frequency a b)⁻¹ := by
    simp [launch, mul_left_comm σ, hd.sign]
  refine ⟨fun _ _ _ => ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro z hz
    have hp := hd.slab hz
    change initialPath σ a b z ∈ slab B ∧ _
    simp only [straight, hk, inv_inv]
    refine ⟨hp, rfl, ?_, ?_, inv_pos.mpr hn, launch_null hd _ _ _, ?_, ?_, ?_,
      (initial_da σ a b z).differentiableAt, (initial_db σ a b z).differentiableAt⟩
    · simp [launch]; positivity
    · simp [launch]; positivity
    · simpa using (hasDerivAt_id' z).const_mul (frequency a b)
    · rw [launch, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
      exact initial_dz _ _ _ _
    · rw [background_acceleration (hs.pos hp) _ (by simp [launch]), smul_zero]
      exact hasDerivAt_const _ _
  · intro s hs'
    refine ⟨s / frequency a b, ⟨⟨div_nonneg hs'.1 hn.le,
      (div_le_self hs'.1 (freq_ge a b)).trans (by linarith [hs'.2])⟩,
      mul_div_cancel₀ _ hn.ne'⟩, ?_⟩
    intro z hz
    exact (eq_div_iff hn.ne').mpr ((mul_comm _ _).trans hz.2)

theorem area_formula (F : Fan) {J : ℝ} (hz : z ≠ 0)
    (hr : 0 ≤ rad B ε (uv (F.pos σ a b z))) (hj : 0 ≤ J)
    (ha : HasDerivAt (fun x => F.pos σ x b z) ![u*J, -(v*J), 0, 0] a)
    (hb : HasDerivAt (fun y => F.pos σ a y z) ![0,0,1,0] b)
    (hn : u * v = Real.exp (-2*(G (uv (F.pos σ a b z)) + 2*P (uv (F.pos σ a b z))))) :
    distanceSq (ripple B ε P G) F σ a b z =
      Real.cosh a * Real.cosh b ^ 2 * (rad B ε (uv (F.pos σ a b z)) * J) := by
  rw [distanceSq, ite_eq_right hz]
  dsimp only [firstVariation, secondVariation]
  rw [ha.deriv, hb.deriv]
  congr 1
  rw [← Real.sqrt_sq (mul_nonneg hr hj)]
  congr 1
  simp [pairing, ripple, mate, Fin.sum_univ_four, rad, uv]
  simp only [uv] at hn
  generalize P (F.pos σ a b z 0, F.pos σ a b z 1) = w at *
  generalize G (F.pos σ a b z 0, F.pos σ a b z 1) = c at *
  generalize radius B ε (F.pos σ a b z 0) (F.pos σ a b z 1) = R
  have he : Real.exp (2*(c+w))*Real.exp (2*w)*(u*v) = 1 := by
    rw [hn, ← Real.exp_add, ← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  linear_combination (R * J)^2 * he

theorem Small.straight_distance (hs : Small B ε) (hd : Direction B σ a b)
    (hz : z ∈ Icc (0 : ℝ) 2) :
    distanceSq (background B ε) straight σ a b z =
      Real.cosh a * Real.cosh b ^ 2 * (radius B ε (Real.exp a*z) (Real.exp (-a)*z) * z) := by
  by_cases h : z = 0
  · simp [distanceSq, h]
  have hp := hd.slab (show z ∈ Ioc (0 : ℝ) 2 from ⟨lt_of_le_of_ne hz.1 (Ne.symm h), hz.2⟩)
  exact area_formula (P := fun _ => 0) (G := fun _ => 0) straight h (hs.pos hp).le hz.1
    (initial_da σ a b z) (initial_db σ a b z) (by simp [exp_pair])

theorem Small.straight_lower (hs : Small B ε) (hd : Direction B σ a b)
    (hz : z ∈ Icc (0 : ℝ) 2) :
    (straight.clock σ a b z / 2) ^ 2 ≤ distanceSq (background B ε) straight σ a b z := by
  rw [hs.straight_distance hd hz]
  change (frequency a b * z / 2)^2 ≤ _
  rcases hz.1.eq_or_lt with he | hp
  · rw [← he]; simp
  have H := hd.slab (show z ∈ Ioc (0 : ℝ) 2 from ⟨hp,hz.2⟩)
  have h₁ : 3/4 * (Real.exp a * z) ≤ lineScale B ε (Real.exp a * z) :=
    hs.lower (by positivity) (slab_u H).2
  have h₂ : 3/4 * (Real.exp (-a) * z) ≤ lineScale B ε (Real.exp (-a) * z) :=
    hs.lower (by positivity) (slab_v H).2
  have hr : 1/4 * Real.cosh a * z ≤ radius B ε (Real.exp a*z) (Real.exp (-a)*z) := by
    rw [Real.cosh_eq, radius]
    linarith [mul_pos (Real.exp_pos a) hp, mul_pos (Real.exp_pos (-a)) hp]
  have hca := Real.cosh_pos a
  convert mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr hz.1)
    (show 0 ≤ Real.cosh a * Real.cosh b ^ 2 by positivity) using 1
  unfold frequency
  ring

open intervalIntegral

variable {q L K D : ℝ} {f g k : Profile}

/-! ## Volterra equation

Divide by the product of two cosh weights before applying the contraction theorem.
Each oriented integration gains a factor of 1/L. -/

def weight (q L x : ℝ) := Real.cosh (L * (x-q))

theorem weight_pos (q L x : ℝ) : 0 < weight q L x := Real.cosh_pos _

theorem weighted_integral {F : ℝ → ℝ} (hl : 0 < L) (hd : 0 ≤ D)
    (hb : ∀ t ∈ uIcc q x, |F t| ≤ D * weight q L t) :
    |∫ t in q..x, F t| ≤ D / L * weight q L x := by
  have hc : Continuous (weight q L) := by unfold weight; fun_prop
  have hi : (∫ t in q..x, weight q L t) = Real.sinh (L*(x-q)) / L := by
    have H (t : ℝ) : HasDerivAt (fun t => Real.sinh (L*(t-q)) / L) (weight q L t) t := by
      convert ((((hasDerivAt_id' t).sub_const q).const_mul L).sinh.div_const L) using 1
      unfold weight
      field_simp
    rw [integral_eq_sub_of_hasDerivAt (fun t _ => H t) (hc.intervalIntegrable q x)]
    simp
  have he (s : ℝ) : |Real.sinh s| ≤ Real.cosh s := by
    rw [Real.sinh_eq,Real.cosh_eq,abs_le]
    constructor <;> linarith [Real.exp_pos s,Real.exp_pos (-s)]
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_abs_of_norm_le (MeasureTheory.ae_restrict_of_forall_mem
    measurableSet_uIoc (fun t ht => by
      rw [Real.norm_eq_abs]
      exact hb t (uIoc_subset_uIcc ht))) ((continuous_const.mul hc).intervalIntegrable q x)).trans
  simp only [Pi.mul_apply]
  rw [integral_const_mul, hi, abs_mul, abs_of_nonneg hd, abs_div, abs_of_pos hl]
  unfold weight
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  gcongr
  exact he _

def intV (q : ℝ) (f : Profile) : Profile := fun z => ∫ y in q..z.2, f (z.1,y)
def intU (q : ℝ) (f : Profile) : Profile := fun z => ∫ x in q..z.1, f (x,z.2)
def rect (q : ℝ) (f : Profile) := intU q (intV q f)

theorem intV_cont (q : ℝ) (hf : Continuous f) : Continuous (intV q f) := by
  exact continuous_parametric_intervalIntegral_of_continuous (μ := MeasureTheory.volume) (a₀ := q)
    (f := fun (z : ℝ × ℝ) y => f (z.1,y)) (hf.comp (continuous_fst.fst.prodMk continuous_snd)) continuous_snd

theorem intU_cont (q : ℝ) (hf : Continuous f) : Continuous (intU q f) := by
  exact continuous_parametric_intervalIntegral_of_continuous (μ := MeasureTheory.volume) (a₀ := q)
    (f := fun (z : ℝ × ℝ) x => f (x,z.2)) (hf.comp (continuous_snd.prodMk continuous_fst.snd)) continuous_fst

theorem rect_cont (q : ℝ) (hf : Continuous f) : Continuous (rect q f) :=
  intU_cont q (intV_cont q hf)

theorem rect_sub (q : ℝ) (hf : Continuous f) (hg : Continuous g) (z : ℝ × ℝ) :
    rect q f z - rect q g z = rect q (fun t => f t - g t) z := by
  unfold rect intU
  rw [← integral_sub (f := fun x => intV q f (x,z.2)) (g := fun x => intV q g (x,z.2)) (((intV_cont q hf).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
    (((intV_cont q hg).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)]
  apply integral_congr
  intro x _
  exact (integral_sub (f := fun y => f (x,y)) (g := fun y => g (x,y)) ((hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    ((hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)).symm

def wt (q L : ℝ) : Profile := fun t => weight q L t.1 * weight q L t.2

theorem wt_cont (q L : ℝ) : Continuous (wt q L) := by unfold wt weight; fun_prop
theorem wt_pos (q L : ℝ) (t : ℝ × ℝ) : 0 < wt q L t := mul_pos (weight_pos ..) (weight_pos ..)

theorem rect_bound (hl : 0 < L) (hd : 0 ≤ D) (z : ℝ × ℝ)
    (hb : ∀ x ∈ uIcc q z.1, ∀ y ∈ uIcc q z.2, |f (x,y)| ≤ D * wt q L (x,y)) :
    |rect q f z| ≤ D / L ^ 2 * wt q L z := by
  have h (x : ℝ) (hx : x ∈ uIcc q z.1) :
      |intV q f (x,z.2)| ≤ D / L * weight q L z.2 * weight q L x := by
    have H := weighted_integral (F := fun y => f (x,y)) (x := z.2) (q := q) hl
      (mul_nonneg hd (weight_pos q L x).le) (fun y hy => by
        simpa [wt,mul_assoc] using hb x hx y hy)
    convert H using 1 <;> try rfl
    ring
  have H := weighted_integral (F := fun x => intV q f (x,z.2)) hl
    (mul_nonneg (div_nonneg hd hl.le) (weight_pos q L z.2).le) h
  convert H using 1 <;> try rfl
  unfold wt
  ring

abbrev BField := BoundedContinuousFunction (ℝ × ℝ) ℝ

def liftField (q L : ℝ) (w : BField) : Profile := fun z => wt q L z * w z

theorem lift_cont (q L : ℝ) (w : BField) : Continuous (liftField q L w) :=
  (wt_cont q L).mul w.continuous

def step (q L : ℝ) (k f : Profile) (w : BField) : Profile := fun z =>
  (f z - rect q (fun t => k t * liftField q L w t) z) / wt q L z

theorem step_cont (q L : ℝ) (hk : Continuous k) (hf : Continuous f) (w : BField) :
    Continuous (step q L k f w) :=
  (hf.sub (rect_cont q (hk.mul (lift_cont q L w)))).div (wt_cont q L)
    (fun z => (wt_pos q L z).ne')

theorem step_estimate (q : ℝ) (hl : 0 < L) (hk : Continuous k)
    (hb : ∀ z, |k z| ≤ L^2 / 2) (f : Profile) (w w' : BField) (z : ℝ × ℝ) :
    dist (step q L k f w z) (step q L k f w' z) ≤ (1/2 : ℝ) * dist w w' := by
  unfold step
  rw [Real.dist_eq, ← sub_div, sub_sub_sub_cancel_left, abs_div, abs_of_pos (wt_pos ..),
    div_le_iff₀ (wt_pos ..), rect_sub q (f := fun t => k t * liftField q L w' t)
      (g := fun t => k t * liftField q L w t) (hk.mul (lift_cont ..)) (hk.mul (lift_cont ..))]
  have he : L^2/2 * dist w w' / L^2 = (1/2 : ℝ)*dist w w' := by field_simp
  rw [← he]
  apply rect_bound hl (by positivity)
  intro x _ y _
  have h : |w' (x,y) - w (x,y)| ≤ dist w w' := by
    rw [← Real.dist_eq, dist_comm]
    exact BoundedContinuousFunction.dist_coe_le_dist _
  unfold liftField
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos (wt_pos ..), mul_comm (wt q L _),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hb _) h (abs_nonneg _) (by positivity))
    (wt_pos ..).le

theorem solve_rect (q : ℝ) (hl : 0 < L) (hk : Continuous k)
    (hb : ∀ z, |k z| ≤ L^2 / 2) (hf : Continuous f) (hd : ∀ z, |f z| ≤ D * wt q L z) :
    ∃ w : Profile, Continuous w ∧ (∀ z, w z = f z - rect q (fun t => k t * w t) z) ∧
      ∀ z, |w z| ≤ 2 * D * wt q L z := by
  have h0 (z : ℝ × ℝ) : |step q L k f 0 z| ≤ D := by
    simpa [step,rect,intU,intV,liftField,abs_div,abs_of_pos (wt_pos q L z),
      div_le_iff₀ (wt_pos q L z)] using hd z
  have h1 (w : BField) (z : ℝ × ℝ) : ‖step q L k f w z‖ ≤ 1/2 * ‖w‖ + D := by
    rw [← dist_zero_right]
    apply (dist_triangle _ (step q L k f 0 z) _).trans
    rw [dist_zero_right, Real.norm_eq_abs]
    exact add_le_add (by simpa using step_estimate q hl hk hb f w 0 z) (h0 z)
  let T (w : BField) : BField := BoundedContinuousFunction.ofNormedAddCommGroup
    (step q L k f w) (step_cont q L hk hf w) _ (h1 w)
  have ht : ContractingWith (1/2) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w w' => ?_⟩
    apply (BoundedContinuousFunction.dist_le (by positivity)).mpr
    intro z
    simpa [T] using step_estimate q hl hk hb f w w' z
  let w := ContractingWith.fixedPoint T ht
  have hw : T w = w := ht.fixedPoint_isFixedPt
  have hp (z : ℝ × ℝ) : step q L k f w z = w z :=
    congrArg (fun g : BField => g z) hw
  refine ⟨liftField q L w, lift_cont .., ?_, ?_⟩
  · intro z
    exact (mul_comm _ _).trans ((div_eq_iff (wt_pos q L z).ne').mp (hp z)).symm
  · have hD : 0 ≤ D := (abs_nonneg _).trans (h0 (0,0))
    have hr : ‖w‖ ≤ 1/2 * ‖w‖ + D := by
      nth_rw 1 [← hw]
      exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le
        (step_cont q L hk hf w) (by positivity) (h1 w)
    intro z
    rw [liftField, abs_mul, abs_of_pos (wt_pos ..), mul_comm]
    apply mul_le_mul_of_nonneg_right _ (wt_pos ..).le
    rw [← Real.norm_eq_abs]
    exact (w.norm_coe_le_norm z).trans (by linarith)

/-! ## Smoothness of the rectangular integral

Two one-dimensional mean value estimates give the full derivative. Interchanging
the two integrations lets us use the fundamental theorem in either direction. -/

theorem increment {F F' : ℝ → ℝ} (h : ∀ t, HasDerivAt F (F' t) t) (x y : ℝ) :
    ∃ z, dist z x ≤ dist y x ∧ F y - F x = F' z * (y - x) := by
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  rcases lt_trichotomy x y with a | a | a
  · obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope F F' a hc.continuousOn (fun t _ => h t)
    refine ⟨z, ?_, ((eq_div_iff (sub_ne_zero.mpr a.ne')).mp he).symm⟩
    simpa [Real.dist_eq,abs_of_pos (sub_pos.mpr hz.1),abs_of_pos (sub_pos.mpr a)] using hz.2.le
  · exact ⟨x, by simp, by simp [a]⟩
  · obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope F F' a hc.continuousOn (fun t _ => h t)
    refine ⟨z, ?_, ?_⟩
    · rw [dist_comm, dist_comm y, Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hz.2),
        abs_of_pos (sub_pos.mpr a)]
      linarith [hz.1]
    · linarith [(eq_div_iff (sub_ne_zero.mpr a.ne')).mp he]

theorem smooth_grad {n : ℕ} {g₁ g₂ : Profile}
    (hd : ∀ z, Grad f z (g₁ z) (g₂ z)) (h₁ : ContDiff ℝ n g₁) (h₂ : ContDiff ℝ n g₂) :
    ContDiff ℝ (n+1 : ℕ) f := by
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_hasFDerivAt]
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  let C := ContinuousLinearMap.snd ℝ ℝ ℝ
  refine ⟨fun z => g₁ z • A + g₂ z • C,
    (h₁.smul contDiff_const).add (h₂.smul contDiff_const), ?_⟩
  intro z
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨d,hd',ha⟩ := Metric.continuousAt_iff.mp (h₁.continuous.continuousAt (x := z))
    (c/2) (by positivity)
  obtain ⟨e,he',hb⟩ := Metric.continuousAt_iff.mp (h₂.continuous.continuousAt (x := z))
    (c/2) (by positivity)
  filter_upwards [Metric.ball_mem_nhds z (lt_min hd' he')] with w hw
  obtain ⟨x,hx,hf⟩ := increment (F := fun t => f (t,z.2)) (F' := fun t => g₁ (t,z.2))
    (fun t => (hd (t,z.2)).fst) z.1 w.1
  obtain ⟨y,hy,hg⟩ := increment (F := fun t => f (w.1,t)) (F' := fun t => g₂ (w.1,t))
    (fun t => (hd (w.1,t)).snd) z.2 w.2
  have hu : dist w.1 z.1 ≤ dist w z := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hv : dist w.2 z.2 ≤ dist w z := by rw [Prod.dist_eq]; exact le_max_right _ _
  obtain ⟨hwd,hwe⟩ := lt_min_iff.mp (Metric.mem_ball.mp hw)
  have hA := ha (x := (x,z.2)) (by rw [Prod.dist_eq]; exact max_lt (hx.trans_lt (hu.trans_lt hwd)) (by simpa using hd'))
  have hB := hb (x := (w.1,y)) (by rw [Prod.dist_eq]; exact max_lt (hu.trans_lt hwe) (hy.trans_lt (hv.trans_lt hwe)))
  change ‖f w - f z - (g₁ z * (w.1-z.1) + g₂ z * (w.2-z.2))‖ ≤ c * ‖w-z‖
  rw [show f w - f z - (g₁ z * (w.1-z.1) + g₂ z * (w.2-z.2)) =
      (g₁ (x,z.2)-g₁ z)*(w.1-z.1) + (g₂ (w.1,y)-g₂ z)*(w.2-z.2) by
        simp only [Prod.mk.eta] at hf hg; linarith]
  rw [← dist_eq_norm, Real.norm_eq_abs]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, ← Real.dist_eq, ← Real.dist_eq, ← Real.dist_eq, ← Real.dist_eq]
  linarith [mul_le_mul hA.le hu dist_nonneg (half_pos hc).le,
    mul_le_mul hB.le hv dist_nonneg (half_pos hc).le]

open MeasureTheory in
theorem rect_swap (hf : Continuous f) (q : ℝ) : intU q (intV q f) = intV q (intU q f) := by
  have H (a b c d : ℝ) :
      (∫ x in Ioc a b, ∫ y in Ioc c d, f (x,y)) = ∫ y in Ioc c d, ∫ x in Ioc a b, f (x,y) := by
    apply integral_integral_swap (f := fun x y => f (x,y))
    rw [Measure.prod_restrict]
    exact (hf.continuousOn.integrableOn_compact (μ := volume.prod volume)
      (isCompact_Icc (a := a) (b := b) |>.prod (isCompact_Icc (a := c) (b := d)))).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  ext z
  unfold intU intV
  rcases le_total q z.1 with hx|hx <;> rcases le_total q z.2 with hy|hy
  · simp only [integral_of_le hx, integral_of_le hy, H]
  · simp only [integral_of_le hx, integral_of_ge hy, MeasureTheory.integral_neg, H]
  · simp only [integral_of_ge hx, integral_of_le hy, MeasureTheory.integral_neg, H]
  · simp only [integral_of_ge hx, integral_of_ge hy, MeasureTheory.integral_neg, H]

theorem intU_fst (q : ℝ) (hf : Continuous f) (z : ℝ × ℝ) :
    HasDerivAt (fun x => intU q f (x,z.2)) (f z) z.1 := by
  have hc : Continuous (fun x => f (x,z.2)) := hf.comp (continuous_id.prodMk continuous_const)
  exact integral_hasDerivAt_right (hc.intervalIntegrable q _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem intV_snd (q : ℝ) (hf : Continuous f) (z : ℝ × ℝ) :
    HasDerivAt (fun y => intV q f (z.1,y)) (f z) z.2 := by
  have hc : Continuous (fun y => f (z.1,y)) := hf.comp (continuous_const.prodMk continuous_id)
  exact integral_hasDerivAt_right (hc.intervalIntegrable q _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem rect_grad (q : ℝ) (hf : Continuous f) (z : ℝ × ℝ) :
    Grad (rect q f) z (intV q f z) (intU q f z) := by
  refine ⟨intU_fst q (intV_cont q hf) z, ?_⟩
  rw [rect, rect_swap hf]
  exact intV_snd q (intU_cont q hf) z

theorem intV_grad (q : ℝ) (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ z : ℝ × ℝ, HasDerivAt (fun x => f (x,z.2)) (g z) z.1) (z : ℝ × ℝ) :
    Grad (intV q f) z (intV q g z) (f z) := by
  refine ⟨?_, intV_snd q hf z⟩
  have h := (rect_grad q hg z).fst.add_const (intV q f (q,z.2))
  apply h.congr_of_eventuallyEq
  refine Eventually.of_forall fun x => ?_
  change intV q f (x,z.2) = rect q g (x,z.2) + intV q f (q,z.2)
  rw [← sub_eq_iff_eq_add, rect, rect_swap hg]
  unfold intV
  have hc (t : ℝ) : Continuous (fun y => f (t,y)) := hf.comp (continuous_const.prodMk continuous_id)
  rw [← integral_sub ((hc x).intervalIntegrable _ _) ((hc q).intervalIntegrable _ _)]
  apply integral_congr
  intro y _
  exact (integral_eq_sub_of_hasDerivAt (f := fun s => f (s,y)) (f' := fun s => g (s,y))
    (fun s _ => hd (s,y)) ((hg.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)).symm

theorem smooth_du {n : ℕ} (hf : ContDiff ℝ (n+1 : ℕ) f) : ContDiff ℝ n (du f) := by
  have hd := hf.differentiable (by simp)
  rw [show du f = _ from funext fun z => (grad_fderiv (hd z)).left]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem smooth_dv {n : ℕ} (hf : ContDiff ℝ (n+1 : ℕ) f) : ContDiff ℝ n (dv f) := by
  have hd := hf.differentiable (by simp)
  rw [show dv f = _ from funext fun z => (grad_fderiv (hd z)).right]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem intV_smooth (q : ℝ) {n : ℕ} (hf : ContDiff ℝ n f) : ContDiff ℝ n (intV q f) := by
  induction n generalizing f with
  | zero => simpa using (contDiff_zero (𝕜 := ℝ)).mpr (intV_cont q hf.continuous)
  | succ n ih =>
    have hd (z : ℝ × ℝ) := grad_fderiv (hf.differentiable (by simp) z)
    apply smooth_grad (intV_grad q hf.continuous (smooth_du hf).continuous
      (fun z => by rw [(hd z).left]; exact (hd z).fst))
    · exact ih (smooth_du hf)
    · exact hf.of_le (by simp)

theorem intU_smooth (q : ℝ) {n : ℕ} (hf : ContDiff ℝ n f) : ContDiff ℝ n (intU q f) := by
  have hs : ContDiff ℝ n (@Prod.swap ℝ ℝ) := contDiff_snd.prodMk contDiff_fst
  exact (intV_smooth q (hf.comp hs)).comp hs

theorem smooth_rect_solution {w : Profile} (hk : ContDiff ℝ ∞ k) (hf : ContDiff ℝ ∞ f)
    (hw : Continuous w) (he : ∀ z, w z = f z - rect q (fun t => k t * w t) z) :
    ContDiff ℝ ∞ w := by
  apply contDiff_infty.mpr
  intro n
  induction n with
  | zero => simpa using (contDiff_zero (𝕜 := ℝ)).mpr hw
  | succ n ih =>
    have h := (contDiff_infty.mp hk n).mul ih
    have hr := smooth_grad (rect_grad q h.continuous) (intV_smooth q h) (intU_smooth q h)
    exact (funext he).symm ▸ (contDiff_infty.mp hf (n+1)).sub hr

/-! ## Positive extensions of the radius and slope -/

def raised (d x : ℝ) : ℝ :=
  d/2 + Real.smoothTransition ((x-d/2)/(d/2)) * (x-d/2)

theorem raised_smooth (d : ℝ) : ContDiff ℝ ∞ (raised d) := by unfold raised; fun_prop

theorem raised_eq {d : ℝ} (hd : 0 < d) (hx : d ≤ x) : raised d x = x := by
  rw [raised, Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by positivity : 0 < d/2)).mpr
    (by linarith : 1 * (d/2) ≤ x - d/2))]
  ring

theorem raised_min {d : ℝ} (hd : 0 < d) (x : ℝ) : d/2 ≤ raised d x := by
  unfold raised
  rcases le_total (d/2) x with h|h
  · exact le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr h))
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr h) (by positivity))]
    simp

theorem raised_pos {d : ℝ} (hd : 0 < d) (x : ℝ) : 0 < raised d x :=
  (half_pos hd).trans_le (raised_min hd x)

def safeR (B ε : ℝ) : Profile := fun t => raised (onset B / 5) (rad B ε t)
def safeSlope (B ε x : ℝ) := raised (2/3) (deriv (lineScale B ε) x)

theorem safe_smooth (B ε : ℝ) : ContDiff ℝ ∞ (safeR B ε) :=
  (raised_smooth _).comp (rad_smooth B ε)
theorem safe_pos (B ε : ℝ) (t : ℝ × ℝ) : 0 < safeR B ε t :=
  raised_pos (div_pos (onset_pos B) (by norm_num)) _
theorem slope_pos (B ε x : ℝ) : 0 < safeSlope B ε x := raised_pos (by norm_num) _
theorem slope_smooth (B ε : ℝ) : ContDiff ℝ ∞ (safeSlope B ε) :=
  (raised_smooth _).comp ((contDiff_infty_iff_deriv.mp (scale_smooth B ε)).2)

theorem Small.slope_local (hs : Small B ε) (hx : x ∈ domain B) :
    safeSlope B ε =ᶠ[𝓝 x] deriv (lineScale B ε) := by
  have hc := (contDiff_infty_iff_deriv.mp (scale_smooth B ε)).2.continuous
  have he : 2/3 < deriv (lineScale B ε) x := by linarith [(hs.slope hx.2).1]
  exact (hc.continuousAt.eventually (lt_mem_nhds he)).mono fun _ h => raised_eq (by norm_num) h.le

theorem Small.safe_local (hs : Small B ε) (hu : u ∈ domain B) (hv : v ∈ domain B)
    (ha : onset B ≤ u ∨ onset B ≤ v) : safeR B ε =ᶠ[𝓝 (u,v)] rad B ε := by
  have he : onset B/5 < rad B ε (u,v) := by
    change onset B/5 < (lineScale B ε u + lineScale B ε v) / 2
    have eu := hs.edge_le hu
    have ev := hs.edge_le hv
    unfold edge at eu ev
    rcases ha with h|h
    · linarith [hs.lower ((onset_pos B).le.trans h) hu.2, onset_pos B]
    · linarith [hs.lower ((onset_pos B).le.trans h) hv.2, onset_pos B]
  exact ((rad_smooth B ε).continuous.continuousAt.eventually (lt_mem_nhds he)).mono fun _ h =>
    raised_eq (div_pos (onset_pos B) (by norm_num)) h.le

theorem slope_le_one (B ε x : ℝ) : safeSlope B ε x ≤ 1 := by
  have he : 0 ≤ energy B x := by
    rcases le_total x (onset B) with h|h
    · rw [energy_zero h]
    · exact integral_nonneg ((onset_pos B).le.trans h) (fun _ _ => sq_nonneg _)
  have hd : deriv (lineScale B ε) x ≤ 1 := by
    rw [scale_deriv]
    exact sub_le_self _ (by positivity)
  unfold safeSlope raised
  apply add_le_of_le_sub_left
  apply (mul_le_mul_of_nonneg_left (sub_le_sub hd (le_refl _)) (Real.smoothTransition.nonneg _)).trans
  exact mul_le_of_le_one_left (by norm_num) (Real.smoothTransition.le_one _)

def kernel (B ε : ℝ) : Profile := fun t =>
  safeSlope B ε t.1 * safeSlope B ε t.2 / (16 * safeR B ε t ^ 2)

def rate (B : ℝ) := 2 + 10 / onset B

theorem rate_ge (B : ℝ) : 2 ≤ rate B :=
  le_add_of_nonneg_right (div_nonneg (by norm_num) (onset_pos B).le)

theorem kernel_smooth (B ε : ℝ) : ContDiff ℝ ∞ (kernel B ε) :=
  (((slope_smooth B ε).comp contDiff_fst).mul ((slope_smooth B ε).comp contDiff_snd)).div
    (contDiff_const.mul ((safe_smooth B ε).pow 2)) fun z =>
      (mul_pos (by norm_num) (pow_pos (safe_pos B ε z) 2)).ne'

theorem kernel_bound (B ε : ℝ) (z : ℝ × ℝ) : |kernel B ε z| ≤ rate B ^ 2 / 2 := by
  have hr := safe_pos B ε z
  have hd := onset_pos B
  have hl : 0 < rate B := lt_of_lt_of_le (by norm_num) (rate_ge B)
  have hu := slope_pos B ε z.1
  have hv := slope_pos B ε z.2
  have h : 1 ≤ rate B * safeR B ε z := by
    calc
      _ = 10 / onset B * (onset B / 5 / 2) := by field_simp; ring
      _ ≤ _ := mul_le_mul (by unfold rate; linarith)
        (raised_min (show 0 < onset B / 5 by positivity) _) (by positivity) hl.le
  unfold kernel
  rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
  have hm := mul_le_mul (slope_le_one B ε z.1) (slope_le_one B ε z.2) hv.le zero_le_one
  have H := one_le_pow₀ h (n := 2)
  rw [mul_pow] at H
  linarith

theorem signal_smooth (B ε h : ℝ) : ContDiff ℝ ∞ (signal B ε h) := by
  have eq : signal B ε h = fun x => ε*h*x*envelope B x *
      Real.sin (Real.log (raised (onset B) x) / h) := by
    ext t
    rw [signal]
    split
    · next ht => rw [raised_eq (onset_pos B) ht.le]
    · next ht => simp [envelope_zero (le_of_not_gt ht)]
  rw [eq]
  exact (((contDiff_const.mul contDiff_id).mul (envelope_smooth B))).mul
    ((((raised_smooth _).log (fun x => (raised_pos (onset_pos B) x).ne')).div_const h).sin)

theorem signal_bound (B ε h x : ℝ) :
    |signal B ε h x| ≤ |ε*h| * weight (edge B) (rate B) x := by
  have hw := weight_pos (edge B) (rate B) x
  rw [signal]
  split
  · next hx =>
    have hp := (onset_pos B).trans hx
    have ha := envelope_mem B x
    have ha0 := ha.1
    have hr := rate_ge B
    have he : x ≤ weight (edge B) (rate B) x := by
      rw [weight, Real.cosh_eq]
      nlinarith [edge_neg B, Real.add_one_le_exp (rate B * (x - edge B)),
        Real.exp_pos (-(rate B * (x - edge B)))]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hp, abs_of_nonneg ha.1]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
      ((mul_le_of_le_one_right (by positivity) ha.2).trans (mul_le_mul_of_nonneg_left he (abs_nonneg _)))
  · simp only [abs_zero]; positivity

theorem signal_zero (hx : x ≤ onset B) (ε h : ℝ) : signal B ε h x = 0 := by
  simp [signal, not_lt.mpr hx]

theorem edge_onset (B : ℝ) : edge B < onset B := (edge_neg B).trans (onset_pos B)
theorem edge_domain (B : ℝ) : edge B ∈ domain B :=
  ⟨le_rfl, (edge_neg B).le.trans (by positivity)⟩

/-! ## Construction of the rescaled field and recovery of the polarization -/

def source (B ε h : ℝ) : Profile := fun z => signal B ε h z.1 + signal B ε h z.2

theorem source_smooth (B ε h : ℝ) : ContDiff ℝ ∞ (source B ε h) :=
  ((signal_smooth B ε h).comp contDiff_fst).add ((signal_smooth B ε h).comp contDiff_snd)

theorem source_bound (B ε h : ℝ) (z : ℝ × ℝ) :
    |source B ε h z| ≤ 2 * |ε*h| * wt (edge B) (rate B) z := by
  have h1 : 1 ≤ weight (edge B) (rate B) z.1 := Real.one_le_cosh _
  have h2 : 1 ≤ weight (edge B) (rate B) z.2 := Real.one_le_cosh _
  unfold source wt
  rw [two_mul, add_mul]
  apply (abs_add_le ..).trans
  exact add_le_add ((signal_bound ..).trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (zero_le_one.trans h1) h2) (abs_nonneg _)))
    ((signal_bound ..).trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (zero_le_one.trans h2) h1) (abs_nonneg _)))

def Equation (B ε h : ℝ) (w : Profile) : Prop :=
  ∀ z, w z = source B ε h z - rect (edge B) (fun t => kernel B ε t * w t) z

theorem field_exists (B ε h : ℝ) :
    ∃ w, ContDiff ℝ ∞ w ∧ Equation B ε h w ∧
      ∀ z, |w z| ≤ 2*(2*|ε*h|)*wt (edge B) (rate B) z := by
  have hl : 0 < rate B := by linarith [rate_ge B]
  obtain ⟨w, hc, he, hb⟩ := solve_rect (edge B) hl (kernel_smooth B ε).continuous
    (kernel_bound B ε) (source_smooth B ε h).continuous (source_bound B ε h)
  exact ⟨w,smooth_rect_solution (kernel_smooth ..) (source_smooth ..) hc he,he,hb⟩

variable {w : Profile}

theorem Equation.corner (he : Equation B ε h w) (hc : Continuous w)
    (hu : u ≤ onset B) (hv : v ≤ onset B) : w (u,v) = 0 := by
  let q := edge B
  let L := rate B
  have hl : 0 < L := by unfold L; linarith [rate_ge B]
  let S := uIcc q u ×ˢ uIcc q v
  have hs : IsCompact S := isCompact_uIcc.prod isCompact_uIcc
  have hmem : (u,v) ∈ S := ⟨right_mem_uIcc,right_mem_uIcc⟩
  have hw : Continuous (fun z => |w z| / wt q L z) :=
    hc.abs.div (wt_cont ..) fun z => (wt_pos ..).ne'
  obtain ⟨z, hz, hmax⟩ := hs.exists_isMaxOn ⟨_,hmem⟩ hw.continuousOn
  let D := |w z| / wt q L z
  have hd : 0 ≤ D := div_nonneg (abs_nonneg _) (wt_pos ..).le
  have hm (t) (ht : t ∈ S) : |w t| ≤ D * wt q L t :=
    (div_le_iff₀ (wt_pos ..)).mp (hmax ht)
  have hq : q ≤ onset B := (edge_onset B).le
  have e : source B ε h z = 0 := by
    rw [source, signal_zero (hz.1.2.trans (sup_le hq hu)),
      signal_zero (hz.2.2.trans (sup_le hq hv)), zero_add]
  have hb := rect_bound (q := q) (f := fun t => kernel B ε t * w t) hl
    (show 0 ≤ L^2/2*D by positivity) z (by
      intro x hx y hy
      have ht : (x,y) ∈ S := ⟨uIcc_subset_uIcc left_mem_uIcc hz.1 hx,
        uIcc_subset_uIcc left_mem_uIcc hz.2 hy⟩
      rw [abs_mul, mul_assoc]
      exact mul_le_mul (kernel_bound ..) (hm _ ht) (abs_nonneg _) (by positivity))
  have hh : D ≤ D / 2 := by
    apply (div_le_iff₀ (wt_pos ..)).mpr
    rw [he z, e, zero_sub, abs_neg]
    convert hb using 2
    field_simp
  have hd0 : D = 0 := by linarith
  have H := hm _ hmem
  rwa [hd0, zero_mul, abs_nonpos_iff] at H

theorem Equation.data (he : Equation B ε h w) (x : ℝ) :
    w (x,edge B) = signal B ε h x ∧ w (edge B,x) = signal B ε h x := by
  rw [he (x,edge B), he (edge B,x)]
  simp [rect,intU,intV,source,signal_zero (edge_onset B).le]

theorem Equation.mixed (he : Equation B ε h w) (hc : Continuous w) (z : ℝ × ℝ) :
    du (dv w) z = -(kernel B ε z * w z) := by
  have hk : Continuous (fun t => kernel B ε t * w t) := (kernel_smooth B ε).continuous.mul hc
  have H : dv w = fun t => deriv (signal B ε h) t.2 -
      intU (edge B) (fun t => kernel B ε t * w t) t := by
    ext t
    have hd := ((signal_smooth B ε h).differentiable (by simp) t.2).hasDerivAt
    exact (((hd.const_add (signal B ε h t.1)).sub (rect_grad (edge B) hk t).snd).congr_of_eventuallyEq
      (Eventually.of_forall fun y => he (t.1,y))).deriv
  rw [H]
  exact ((intU_fst (edge B) hk z).const_sub (deriv (signal B ε h) z.2)).deriv

def polar (B ε : ℝ) (w : Profile) : Profile := fun t => w t / Real.sqrt (safeR B ε t)

theorem polar_smooth (B ε : ℝ) (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (polar B ε w) :=
  hw.div ((safe_smooth B ε).sqrt (fun _ => (safe_pos ..).ne'))
    (fun _ => (Real.sqrt_pos.mpr (safe_pos ..)).ne')

theorem polar_eq (B ε : ℝ) (w : Profile) (t : ℝ × ℝ) :
    Real.sqrt (safeR B ε t) * polar B ε w t = w t :=
  mul_div_cancel₀ _ (Real.sqrt_pos.mpr (safe_pos ..)).ne'

variable {t : ℝ × ℝ}

theorem Grad.sqrt (hf : Grad f t a b) (h : 0 < f t) :
    Grad (fun z => Real.sqrt (f z)) t (a/(2*Real.sqrt (f t))) (b/(2*Real.sqrt (f t))) :=
  ⟨hf.fst.sqrt h.ne',hf.snd.sqrt h.ne'⟩

theorem mixed_product (hP : ContDiff ℝ ∞ P) (hr : 0 < rad B ε t)
    (he : w =ᶠ[𝓝 t] fun z => Real.sqrt (rad B ε z) * P z) :
    let R := Real.sqrt (rad B ε t)
    let a := deriv (lineScale B ε) t.1 / 2
    let b := deriv (lineScale B ε) t.2 / 2
    du (dv w) t =
      ((0*(2*R)-b*(2*(a/(2*R))))/(2*R)^2 * P t + b/(2*R) * du P t) +
      (a/(2*R) * dv P t + R * du (dv P) t) := by
  have h : 0 < Real.sqrt (rad B ε t) := Real.sqrt_pos.mpr hr
  have hd : dv w =ᶠ[𝓝 t] fun z => dv (rad B ε) z / (2*Real.sqrt (rad B ε z)) * P z +
      Real.sqrt (rad B ε z) * dv P z := by
    filter_upwards [he.eventuallyEq_nhds, (rad_smooth B ε).continuous.continuousAt.eventually
      (lt_mem_nhds hr)] with z hz hp
    have gr := grad_smooth (rad_smooth B ε).contDiffAt (t := z)
    exact (((gr.sqrt hp).mul (grad_smooth hP.contDiffAt)).congr hz).right
  have gp := hess_smooth (t := t) hP.contDiffAt
  have gr := rad_hess B ε t
  have gs := gr.base.sqrt hr
  have H := ((((gr.snd.div (gs.scale 2) (by positivity)).mul gp.base).add
    (gs.mul gp.snd)).congr hd).left
  rw [gr.base.right] at H
  exact H

theorem wave_algebra (R A C w P Pu Pv Puv : ℝ) (hr : 0 < R) (he : R * P = w)
    (hm : ((0*(2*R)-(C/2)*(2*(A/2/(2*R))))/(2*R)^2 * P + C/2/(2*R) * Pu) +
      (A/2/(2*R)*Pv + R*Puv) = -(A*C/(16*(R^2)^2)*w)) :
    4 * R^2 * Puv + C*Pu + A*Pv = 0 := by
  rw [← he] at hm
  field_simp at hm
  apply mul_left_cancel₀ (show 64*R^2 ≠ 0 by positivity)
  linear_combination hm

def Propagates (B ε : ℝ) (P : Profile) : Prop :=
  ∀ u ∈ domain B, ∀ v ∈ domain B,
    4 * radius B ε u v * du (dv P) (u,v) +
      deriv (lineScale B ε) v * du P (u,v) +
      deriv (lineScale B ε) u * dv P (u,v) = 0

theorem vanish_grad (he : P =ᶠ[𝓝 t] fun _ => 0) :
    du P t = 0 ∧ dv P t = 0 ∧ du (dv P) t = 0 := by
  have h := (grad_const 0).congr he
  exact ⟨h.left,h.right,((grad_const 0).congr (he.eventuallyEq_nhds.mono fun _ hz =>
    ((grad_const 0).congr hz).right)).left⟩

theorem Equation.propagates (he : Equation B ε h w) (hw : ContDiff ℝ ∞ w) (hs : Small B ε) :
    Propagates B ε (polar B ε w) := by
  intro u hu v hv
  by_cases ha : onset B ≤ u ∨ onset B ≤ v
  · have hR := hs.safe_local hu hv ha
    have hr : 0 < rad B ε (u,v) := hR.self_of_nhds ▸ safe_pos B ε (u,v)
    have hl : w =ᶠ[𝓝 (u,v)] fun z => Real.sqrt (rad B ε z) * polar B ε w z :=
      hR.mono fun z hz => by simp only [← hz, polar_eq]
    have H := mixed_product (polar_smooth B ε hw) hr hl
    rw [he.mixed hw.continuous] at H
    have hk : kernel B ε (u,v) = deriv (lineScale B ε) u * deriv (lineScale B ε) v /
        (16 * rad B ε (u,v)^2) := by
      simp only [kernel, (hs.slope_local hu).self_of_nhds, (hs.slope_local hv).self_of_nhds,
        hR.self_of_nhds]
    rw [hk] at H
    have e := polar_eq B ε w (u,v)
    rw [hR.self_of_nhds] at e
    have T := wave_algebra _ (deriv (lineScale B ε) u) (deriv (lineScale B ε) v) _ _
      (du (polar B ε w) (u,v)) (dv (polar B ε w) (u,v)) (du (dv (polar B ε w)) (u,v))
      (Real.sqrt_pos.mpr hr) e (by rw [Real.sq_sqrt hr.le]; exact H.symm)
    rw [Real.sq_sqrt hr.le] at T
    exact T
  · push Not at ha
    have hc : polar B ε w =ᶠ[𝓝 (u,v)] fun _ => 0 := by
      filter_upwards [(continuous_fst.tendsto (u,v)).eventually (eventually_lt_nhds ha.1),
        (continuous_snd.tendsto (u,v)).eventually (eventually_lt_nhds ha.2)] with z hx hy
      simp [polar, he.corner hw.continuous hx.le hy.le]
    obtain ⟨ha,hb,hd⟩ := vanish_grad hc
    rw [ha,hb,hd]
    ring

theorem du_smooth (hp : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (du P) :=
  contDiff_infty.mpr fun n => smooth_du (contDiff_infty.mp hp (n+1))
theorem dv_smooth (hp : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (dv P) :=
  contDiff_infty.mpr fun n => smooth_dv (contDiff_infty.mp hp (n+1))

/-! ## Integration of the two compatible constraints -/

def flux (B ε : ℝ) (c : Profile) (d : Profile) : Profile := fun t =>
  (2 * rad B ε t * d t^2 - ε^2 * envelope B (c t)^2) / safeSlope B ε (c t)

def fluxU (B ε : ℝ) (P : Profile) := flux B ε Prod.fst (du P)
def fluxV (B ε : ℝ) (P : Profile) := flux B ε Prod.snd (dv P)

theorem flux_smooth (B ε : ℝ) (hc : ContDiff ℝ ∞ f) (hd : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (flux B ε f g) :=
  (((contDiff_const.mul (rad_smooth B ε)).mul (hd.pow 2)).sub
    (contDiff_const.mul (((envelope_smooth B).comp hc).pow 2))).div
    ((slope_smooth B ε).comp hc) fun _ => (slope_pos ..).ne'

theorem flux_deriv {F D : ℝ → ℝ} {d m n c : ℝ}
    (hf : HasDerivAt F (d/2) x) (hd : HasDerivAt D m x) (hn : n ≠ 0)
    (he : 4 * F x * m + d * D x + n * a = 0) :
    HasDerivAt (fun y => (2*F y*D y^2-c)/n) (-(D x * a)) x := by
  have H := ((((hf.const_mul 2).mul (hd.pow 2)).sub_const c).div_const n)
  convert H using 1
  simp only [Pi.pow_apply]
  rw [eq_div_iff hn]
  linear_combination -D x * he

theorem Propagates.closed (he : Propagates B ε P) (hp : ContDiff ℝ ∞ P) (hs : Small B ε)
    (hu : u ∈ domain B) (hv : v ∈ domain B) :
    dv (fluxU B ε P) (u,v) = du (fluxV B ε P) (u,v) := by
  have hP := hess_smooth (t := (u,v)) hp.contDiffAt
  have hr := rad_grad B ε (u,v)
  have E := he u hu v hv
  have H1 := flux_deriv (c := ε^2*envelope B u^2) (a := dv P (u,v)) hr.snd hP.fst.snd
    (slope_pos B ε u).ne' (by rw [(hs.slope_local hu).self_of_nhds]; exact E)
  have H2 := flux_deriv (c := ε^2*envelope B v^2) (a := du P (u,v)) hr.fst hP.snd.fst
    (slope_pos B ε v).ne' (by
      rw [(hs.slope_local hv).self_of_nhds]
      dsimp [rad]
      linarith)
  exact H1.deriv.trans ((congrArg Neg.neg (mul_comm _ _)).trans H2.deriv.symm)

def potential (q : ℝ) (f g : Profile) : Profile := fun z =>
  intU q f (z.1,q) + intV q g z

theorem potential_smooth (q : ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (potential q f g) :=
  contDiff_infty.mpr fun n => ((intU_smooth q (contDiff_infty.mp hf n)).comp
    (contDiff_fst.prodMk contDiff_const)).add (intV_smooth q (contDiff_infty.mp hg n))

theorem potential_grad (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hv : v ∈ domain B)
    (he : ∀ y ∈ domain B, dv f (u,y) = du g (u,y)) :
    Grad (potential (edge B) f g) (u,v) (f (u,v)) (g (u,v)) := by
  have hv' := intV_grad (edge B) hg.continuous (du_smooth hg).continuous
    (fun z => (grad_smooth (t := z) hg.contDiffAt).fst) (u,v)
  have hl : Grad (fun z => intU (edge B) f (z.1,edge B)) (u,v) (f (u,edge B)) 0 :=
    ⟨intU_fst (edge B) hf.continuous (u,edge B), hasDerivAt_const v (intU (edge B) f (u,edge B))⟩
  have H : intV (edge B) (du g) (u,v) = f (u,v) - f (u,edge B) := by
    apply integral_eq_sub_of_hasDerivAt (f := fun y => f (u,y)) (f' := fun y => du g (u,y))
    · intro y hy
      rw [← he y (uIcc_subset_Icc (edge_domain B) hv hy)]
      exact (grad_smooth (t := (u,y)) hf.contDiffAt).snd
    · exact ((du_smooth hg).continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have T := hl.add hv'
  rw [H, add_sub_cancel, zero_add] at T
  exact T

theorem deriv_zero_left {F : ℝ → ℝ} {d R : ℝ} (hf : HasDerivAt F d x)
    (hx : x ≤ R) (h : ∀ t ≤ R, F t = 0) : d = 0 := by
  have ht : HasDerivWithinAt F 0 (Iic R) x :=
    (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt.congr (fun t ht => h t ht) (h x hx)
  have hu := uniqueDiffOn_Iic R x hx
  exact (hf.hasDerivWithinAt.derivWithin hu).symm.trans (ht.derivWithin hu)

theorem potential_zero (hp : ContDiff ℝ ∞ P) (h0 : ∀ x ≤ onset B, ∀ y ≤ onset B, P (x,y) = 0)
    (hu : u ≤ onset B) (hv : v ≤ onset B) (ε : ℝ) :
    potential (edge B) (fluxU B ε P) (fluxV B ε P) (u,v) = 0 := by
  have hq := (edge_onset B).le
  have aux {F : ℝ → ℝ} {z : ℝ} (hz : z ≤ onset B) (h : ∀ x ≤ onset B, F x = 0) :
      (∫ x in edge B..z, F x) = 0 := by
    rw [integral_congr (g := fun _ => (0 : ℝ)) fun x hx => h x (hx.2.trans (sup_le hq hz))]
    simp
  unfold potential intU intV
  refine (congrArg₂ (· + ·) (show _ = (0 : ℝ) from ?_) (show _ = (0 : ℝ) from ?_)).trans (add_zero 0)
  · apply aux hu
    intro x hx
    have hd := deriv_zero_left (grad_smooth (t := (x,edge B)) hp.contDiffAt).fst hx
      (fun t ht => h0 t ht _ hq)
    simp [fluxU,flux,hd,envelope_zero hx]
  · apply aux hv
    intro y hy
    have hd := deriv_zero_left (grad_smooth (t := (u,y)) hp.contDiffAt).snd hy (h0 u hu)
    simp [fluxV,flux,hd,envelope_zero hy]

theorem field_wave (hs : Small B ε) (hh : 0 < h) (hw : ContDiff ℝ ∞ w)
    (he : Equation B ε h w) :
    Wave B ε h (polar B ε w) (potential (edge B) (fluxU B ε (polar B ε w))
      (fluxV B ε (polar B ε w))) := by
  let P := polar B ε w
  let G := potential (edge B) (fluxU B ε P) (fluxV B ε P)
  have hp : ContDiff ℝ ∞ P := polar_smooth B ε hw
  have hf : ContDiff ℝ ∞ (fluxU B ε P) := flux_smooth B ε contDiff_fst (du_smooth hp)
  have hg : ContDiff ℝ ∞ (fluxV B ε P) := flux_smooth B ε contDiff_snd (dv_smooth hp)
  have hG : ContDiff ℝ ∞ G := potential_smooth _ hf hg
  have h0 : ∀ x ≤ onset B, ∀ y ≤ onset B, P (x,y) = 0 :=
    fun _ hx _ hy => by simp [P, polar, he.corner hw.continuous hx hy]
  have W : Propagates B ε P := he.propagates hw hs
  refine ⟨hh,?_,?_⟩
  · intro u hu v hv
    have H := potential_grad hf hg hv fun _ hy => W.closed hp hs hu hy
    refine ⟨hp.contDiffAt,hG.contDiffAt,fun ha hb =>
      ⟨h0 u ha v hb,potential_zero hp h0 ha hb ε⟩,W u hu v hv,?_,?_⟩
    · rw [show du G (u,v) = _ from H.left]
      simp only [fluxU,flux,rad,(hs.slope_local hu).self_of_nhds]
      exact mul_div_cancel₀ _ (by rw [← (hs.slope_local hu).self_of_nhds]; exact (slope_pos ..).ne')
    · rw [show dv G (u,v) = _ from H.right]
      simp only [fluxV,flux,rad,(hs.slope_local hv).self_of_nhds]
      exact mul_div_cancel₀ _ (by rw [← (hs.slope_local hv).self_of_nhds]; exact (slope_pos ..).ne')
  · intro x hx ha
    have H := he.data x
    have U := polar_eq B ε w (x,edge B)
    have V := polar_eq B ε w (edge B,x)
    rw [(hs.safe_local hx (edge_domain B) (.inl ha.le)).self_of_nhds] at U
    rw [(hs.safe_local (edge_domain B) hx (.inr ha.le)).self_of_nhds] at V
    exact ⟨U.trans H.1,V.trans H.2⟩

theorem wave_exists (hs : Small B ε) (hh : 0 < h) :
    ∃ P G : Profile, Wave B ε h P G := by
  obtain ⟨w, hw, he, _⟩ := field_exists B ε h
  exact ⟨_,_,field_wave hs hh hw he⟩
variable {P' G' : Profile}

/-! ## Uniqueness on the closed square

Use the maximum of the two derivative differences divided by the product weight.
The mixed equation bounds this maximum by half of itself. -/

def square (B : ℝ) := domain B ×ˢ domain B

theorem domain_lt (B : ℝ) : edge B < 4 * Real.exp B := (edge_neg B).trans (by positivity)

theorem grad_at (hp : ContDiffAt ℝ ∞ P t) : ContinuousAt (du P) t ∧ ContinuousAt (dv P) t := by
  have hd := hp.continuousAt_fderiv (by simp)
  have he := (hp.of_le (m := 1) (by simp)).eventually (by simp)
  exact ⟨(hd.clm_apply (continuousAt_const (y := ((1,0) : ℝ × ℝ)))).congr
    (he.mono fun _ h => (grad_fderiv (h.differentiableAt one_ne_zero)).left.symm),
    (hd.clm_apply (continuousAt_const (y := ((0,1) : ℝ × ℝ)))).congr
    (he.mono fun _ h => (grad_fderiv (h.differentiableAt one_ne_zero)).right.symm)⟩

theorem same_deriv {F H : ℝ → ℝ} {d e r : ℝ} (h : q < r) (hx : x ∈ Icc q r)
    (he : EqOn F H (Icc q r)) (hf : HasDerivAt F d x) (hg : HasDerivAt H e x) : d = e := by
  have hv := uniqueDiffOn_Icc h x hx
  exact ((hf.hasDerivWithinAt.congr (fun _ ht => (he ht).symm) (he hx).symm).derivWithin hv).symm.trans
    (hg.hasDerivWithinAt.derivWithin hv)

theorem zero_along {F : ℝ → ℝ} (hx : x ∈ domain B) (he : F (edge B) = 0)
    (hd : ∀ y ∈ domain B, HasDerivAt F 0 y) : F x = 0 := by
  have h := integral_eq_sub_of_hasDerivAt (a := edge B) (b := x) (f' := fun _ => (0 : ℝ))
    (fun y hy => hd y (uIcc_subset_Icc (edge_domain B) hx hy)) intervalIntegrable_const
  simpa [he] using h.symm

theorem Wave.hess (hw : Wave B ε h P G) (ht : t ∈ square B) :
    Hess P t (du P t) (dv P t) (du (du P) t) (du (dv P) t) (dv (dv P) t) :=
  hess_smooth (hw.2.1 _ ht.1 _ ht.2).1

theorem Wave.zero (hw : Wave B ε h P G) (ht : t ∈ square B)
    (hu : t.1 ≤ onset B) (hv : t.2 ≤ onset B) : P t = 0 :=
  ((hw.2.1 _ ht.1 _ ht.2).2.2.1 hu hv).1

theorem Wave.mixed_eq (hw : Wave B ε h P G) (hs : Small B ε) (ht : t ∈ square B) :
    du (dv P) t = -(deriv (lineScale B ε) t.2 * du P t +
      deriv (lineScale B ε) t.1 * dv P t) / (4 * safeR B ε t) := by
  rw [eq_div_iff (mul_pos (by norm_num) (safe_pos ..)).ne']
  by_cases ha : onset B ≤ t.1 ∨ onset B ≤ t.2
  · rw [(hs.safe_local ht.1 ht.2 ha).self_of_nhds]
    have H := (hw.2.1 _ ht.1 _ ht.2).2.2.2.1
    simp only [rad]
    linarith
  push Not at ha
  let I := Icc (edge B) (min (onset B) (4 * Real.exp B))
  have hu : t.1 ∈ I := ⟨ht.1.1, le_min ha.1.le ht.1.2⟩
  have hv : t.2 ∈ I := ⟨ht.2.1, le_min ha.2.le ht.2.2⟩
  have H := lt_min (edge_onset B) (domain_lt B)
  have mem (x) (hx : x ∈ I) : x ∈ domain B := ⟨hx.1,hx.2.trans (min_le_right ..)⟩
  have le (x) (hx : x ∈ I) : x ≤ onset B := hx.2.trans (min_le_left ..)
  have hd (x) (hx : x ∈ I) : dv P (x,t.2) = 0 :=
    same_deriv H hv (fun y hy => hw.zero (t := (x,y)) ⟨mem x hx,mem y hy⟩ (le x hx) (le y hy))
      (hw.hess (t := (x,t.2)) ⟨mem x hx,ht.2⟩).base.snd (hasDerivAt_const _ 0)
  have hf : du P t = 0 :=
    same_deriv H hu (fun x hx => hw.zero (t := (x,t.2)) ⟨mem x hx,ht.2⟩ (le x hx) ha.2.le)
      (hw.hess ht).base.fst (hasDerivAt_const _ 0)
  have hg : du (dv P) t = 0 :=
    same_deriv H hu (fun x hx => hd x hx) (hw.hess ht).snd.fst (hasDerivAt_const _ 0)
  have hi : dv P t = 0 := hd _ hu
  simp [hg,hf,hi]

theorem Wave.mixed_cont (hw : Wave B ε h P G) (hs : Small B ε) :
    ContinuousOn (du (dv P)) (square B) := by
  have hc := (contDiff_infty_iff_deriv.mp (scale_smooth B ε)).2.continuous
  have hd (z) (hz : z ∈ square B) := grad_at (t := z) (hw.2.1 _ hz.1 _ hz.2).1
  have hu : ContinuousOn (du P) (square B) := fun z hz => (hd z hz).1.continuousWithinAt
  have hv : ContinuousOn (dv P) (square B) := fun z hz => (hd z hz).2.continuousWithinAt
  exact ((((hc.comp continuous_snd).continuousOn.mul hu).add
    ((hc.comp continuous_fst).continuousOn.mul hv)).neg.div
      (continuousOn_const.mul (safe_smooth B ε).continuous.continuousOn)
      (fun _ _ => (mul_pos (by norm_num) (safe_pos ..)).ne')).congr
      (fun _ hz => hw.mixed_eq hs hz)

theorem Wave.edges (hw : Wave B ε h P G) (hw' : Wave B ε h P' G') (hs : Small B ε)
    (hx : x ∈ domain B) : P (x,edge B) = P' (x,edge B) ∧ P (edge B,x) = P' (edge B,x) := by
  rcases le_or_gt x (onset B) with ha|ha
  · have he := edge_domain B
    have hq := (edge_onset B).le
    exact ⟨(hw.zero (t := (x,edge B)) ⟨hx,he⟩ ha hq).trans
      (hw'.zero (t := (x,edge B)) ⟨hx,he⟩ ha hq).symm,
      (hw.zero (t := (edge B,x)) ⟨he,hx⟩ hq ha).trans
      (hw'.zero (t := (edge B,x)) ⟨he,hx⟩ hq ha).symm⟩
  have hp : 0 < x + edge B := by unfold edge; linarith [onset_pos B]
  have h1 := hs.radius_pos hx (edge_domain B) hp
  have h2 := hs.radius_pos (edge_domain B) hx (by linarith)
  have a := hw.2.2 _ hx ha
  have b := hw'.2.2 _ hx ha
  exact ⟨mul_left_cancel₀ (Real.sqrt_pos.mpr h1).ne' (a.1.trans b.1.symm),
    mul_left_cancel₀ (Real.sqrt_pos.mpr h2).ne' (a.2.trans b.2.symm)⟩

def gap (P P' : Profile) : Profile := fun z =>
  max |du P z - du P' z| |dv P z - dv P' z|

theorem Wave.gap_cont (hw : Wave B ε h P G) (hw' : Wave B ε h P' G') :
    ContinuousOn (gap P P') (square B) := by
  intro z hz
  obtain ⟨hu,hv⟩ := grad_at (t := z) (hw.2.1 _ hz.1 _ hz.2).1
  obtain ⟨hu',hv'⟩ := grad_at (t := z) (hw'.2.1 _ hz.1 _ hz.2).1
  exact ContinuousAt.continuousWithinAt (f := gap P P') ((hu.sub hu').abs.max (hv.sub hv').abs)

theorem Wave.gap_mixed (hw : Wave B ε h P G) (hw' : Wave B ε h P' G') (hs : Small B ε)
    (ht : t ∈ square B) : |du (dv P) t - du (dv P') t| ≤ rate B/2 * gap P P' t := by
  have aux (x) (hx : x ∈ domain B) : |deriv (lineScale B ε) x| ≤ 1 := by
    have h := hs.slope hx.2
    rw [abs_of_nonneg (by linarith [h.1] : 0 ≤ deriv (lineScale B ε) x)]
    exact h.2
  have hr := safe_pos B ε t
  have ho := onset_pos B
  have H : 1 ≤ rate B * safeR B ε t := by
    calc
      _ = 10 / onset B * (onset B / 5 / 2) := by field_simp; ring
      _ ≤ _ := mul_le_mul (by unfold rate; linarith)
        (raised_min (show 0 < onset B / 5 by positivity) _) (by positivity)
        (by linarith [rate_ge B])
  have hu : |du P t - du P' t| ≤ gap P P' t := le_max_left _ _
  have hv : |dv P t - dv P' t| ≤ gap P P' t := le_max_right _ _
  rw [hw.mixed_eq hs ht,hw'.mixed_eq hs ht, ← sub_div, abs_div, abs_of_pos (show 0 < 4 * safeR B ε t by positivity),
    div_le_iff₀ (by positivity)]
  rw [show -(deriv (lineScale B ε) t.2 * du P t + deriv (lineScale B ε) t.1 * dv P t) -
      -(deriv (lineScale B ε) t.2 * du P' t + deriv (lineScale B ε) t.1 * dv P' t) =
      -(deriv (lineScale B ε) t.2 * (du P t-du P' t) +
        deriv (lineScale B ε) t.1 * (dv P t-dv P' t)) by ring, abs_neg]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul]
  linarith [mul_le_mul (aux _ ht.2) hu (abs_nonneg _) zero_le_one,
    mul_le_mul (aux _ ht.1) hv (abs_nonneg _) zero_le_one,
    mul_le_mul_of_nonneg_right H ((abs_nonneg _).trans hu)]

theorem axis_bound {F H : ℝ → ℝ} (hx : x ∈ domain B) (he : F (edge B) = 0)
    (hc : ContinuousOn H (domain B)) (hd : ∀ y ∈ domain B, HasDerivAt F (H y) y)
    (hD : 0 ≤ D) (hb : ∀ y ∈ domain B,
      |H y| ≤ rate B/2 * (D * weight (edge B) (rate B) y)) :
    |F x| ≤ D/2 * weight (edge B) (rate B) x := by
  have hm := uIcc_subset_Icc (edge_domain B) hx
  have h := integral_eq_sub_of_hasDerivAt (fun y hy => hd y (hm hy))
    (hc.mono hm).intervalIntegrable
  have hl : 0 < rate B := by linarith [rate_ge B]
  rw [he,sub_zero] at h
  rw [← h, show D/2 = rate B/2*D/rate B by field_simp]
  exact weighted_integral hl (by positivity) fun y hy => by rw [mul_assoc]; exact hb y (hm hy)

theorem Wave.gap_zero (hw : Wave B ε h P G) (hw' : Wave B ε h P' G') (hs : Small B ε)
    (ht : t ∈ square B) : gap P P' t ≤ 0 := by
  let W := wt (edge B) (rate B)
  have hc : ContinuousOn (fun z => gap P P' z / W z) (square B) :=
    (hw.gap_cont hw').div (wt_cont ..).continuousOn fun _ _ => (wt_pos ..).ne'
  have hk : IsCompact (square B) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨z,hz,hmax⟩ := hk.exists_isMaxOn ⟨t,ht⟩ hc
  let D := gap P P' z / W z
  have hp (x) : 0 < W x := wt_pos ..
  have hd : 0 ≤ D := div_nonneg ((abs_nonneg _).trans (le_max_left ..)) (hp _).le
  have hm (s) (h : s ∈ square B) : gap P P' s ≤ D * W s :=
    (div_le_iff₀ (hp s)).mp (hmax h)
  have hb (s) (h : s ∈ square B) : |du (dv P) s - du (dv P') s| ≤ rate B/2 * (D * W s) :=
    (hw.gap_mixed hw' hs h).trans
      (mul_le_mul_of_nonneg_left (hm _ h) (by linarith [rate_ge B]))
  have he {x} (hx : x ∈ domain B) := hw.edges hw' hs hx
  have hh := (hw.mixed_cont hs).sub (hw'.mixed_cont hs)
  have H : D ≤ D/2 := by
    apply (div_le_iff₀ (hp z)).mpr
    apply max_le
    · have h0 : du P (z.1,edge B) = du P' (z.1,edge B) :=
        same_deriv (domain_lt B) hz.1 (fun _ hx => (he hx).1)
          (hw.hess (t := (z.1,edge B)) ⟨hz.1,edge_domain B⟩).base.fst
          (hw'.hess (t := (z.1,edge B)) ⟨hz.1,edge_domain B⟩).base.fst
      have H := axis_bound (F := fun y => du P (z.1,y) - du P' (z.1,y))
        (H := fun y => du (dv P) (z.1,y) - du (dv P') (z.1,y)) hz.2 (sub_eq_zero.mpr h0)
        (hh.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hz.1,hy⟩))
        (fun y hy => (hw.hess (t := (z.1,y)) ⟨hz.1,hy⟩).fst.snd.sub
          (hw'.hess (t := (z.1,y)) ⟨hz.1,hy⟩).fst.snd)
        (mul_nonneg hd (weight_pos (edge B) (rate B) z.1).le)
        (fun y hy => by simpa [W,wt,mul_assoc] using hb (z.1,y) ⟨hz.1,hy⟩)
      convert H using 1
      unfold W wt
      ring
    · have h0 : dv P (edge B,z.2) = dv P' (edge B,z.2) :=
        same_deriv (domain_lt B) hz.2 (fun _ hx => (he hx).2)
          (hw.hess (t := (edge B,z.2)) ⟨edge_domain B,hz.2⟩).base.snd
          (hw'.hess (t := (edge B,z.2)) ⟨edge_domain B,hz.2⟩).base.snd
      have H := axis_bound (F := fun x => dv P (x,z.2) - dv P' (x,z.2))
        (H := fun x => du (dv P) (x,z.2) - du (dv P') (x,z.2)) hz.1 (sub_eq_zero.mpr h0)
        (hh.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx,hz.2⟩))
        (fun x hx => (hw.hess (t := (x,z.2)) ⟨hx,hz.2⟩).snd.fst.sub
          (hw'.hess (t := (x,z.2)) ⟨hx,hz.2⟩).snd.fst)
        (mul_nonneg hd (weight_pos (edge B) (rate B) z.2).le)
        (fun x hx => by simpa [W,wt,mul_assoc,mul_left_comm,mul_comm] using hb (x,z.2) ⟨hx,hz.2⟩)
      convert H using 1
      unfold W wt
      ring
  exact (hm t ht).trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hp t).le)

theorem Wave.unique (hw : Wave B ε h P G) (hw' : Wave B ε h P' G') (hs : Small B ε)
    (ht : t ∈ square B) : P t = P' t ∧ G t = G' t := by
  have H (z) (hz : z ∈ square B) : du P z = du P' z ∧ dv P z = dv P' z := by
    simpa [gap,max_le_iff,sub_eq_zero] using hw.gap_zero hw' hs hz
  have A (x) (hx : x ∈ domain B) (y) (hy : y ∈ domain B) :
      Grad (fun s => G s - G' s) (x,y) 0 0 := by
    obtain ⟨_,hg,_,_,h₁,h₂⟩ := hw.2.1 x hx y hy
    obtain ⟨_,hg',_,_,h₃,h₄⟩ := hw'.2.1 x hx y hy
    obtain ⟨hu,hv⟩ := H (x,y) ⟨hx,hy⟩
    have hd (w) (hw : w ∈ domain B) : deriv (lineScale B ε) w ≠ 0 := by
      rw [← (hs.slope_local hw).self_of_nhds]
      exact (slope_pos ..).ne'
    have hd₁ : du G (x,y) = du G' (x,y) := by
      apply mul_left_cancel₀ (hd x hx)
      rw [h₁,h₃,hu]
    have hd₂ : dv G (x,y) = dv G' (x,y) := by
      apply mul_left_cancel₀ (hd y hy)
      rw [h₂,h₄,hv]
    have d := (grad_smooth hg).sub (grad_smooth hg')
    rwa [hd₁,hd₂,sub_self,sub_self] at d
  constructor
  · apply sub_eq_zero.mp
    apply zero_along (F := fun y => P (t.1,y) - P' (t.1,y)) ht.2
      (sub_eq_zero.mpr (hw.edges hw' hs ht.1).1)
    intro y hy
    have hc : (t.1,y) ∈ square B := ⟨ht.1,hy⟩
    have d := ((hw.hess hc).base.sub (hw'.hess hc).base).snd
    rw [(H _ hc).2,sub_self] at d
    exact d
  · apply sub_eq_zero.mp
    apply zero_along (F := fun y => G (t.1,y) - G' (t.1,y)) ht.2 _
      (fun y hy => (A _ ht.1 y hy).snd)
    apply zero_along (F := fun x => G (x,edge B) - G' (x,edge B)) ht.1 _
      (fun x hx => (A x hx _ (edge_domain B)).fst)
    have eq {F J} (h : Wave B ε h F J) :=
      ((h.2.1 _ (edge_domain B) _ (edge_domain B)).2.2.1 (edge_onset B).le (edge_onset B).le).2
    rw [eq hw, eq hw', sub_self]

theorem Wave.metric_local (hw : Wave B ε h P G) (hw' : Wave B ε h P' G')
    (hs : Small B ε) (hp : p ∈ slab B) :
    ripple B ε P G =ᶠ[𝓝 p] ripple B ε P' G' := by
  filter_upwards [(uv_smooth.continuous.tendsto p).eventually (slab_nhds hp)] with q hq
  obtain ⟨ha,hb⟩ := hw.unique hw' hs (t := (q 0,q 1)) hq
  simp [ripple,ha,hb]

/-! ## Estimates uniform in the amplitude and wavelength

A packet includes the distinguished solution of the integral equation. Tame bounds
the value and h times each first derivative. Controlled bounds the value and
requires both first derivatives to be Tame. -/

structure Packet (B : ℝ) where
  ε : ℝ
  h : ℝ
  small : Small B ε
  ae : ε ∈ Icc (0:ℝ) 1
  ah : h ∈ Ioc (0:ℝ) 1
  w : Profile
  smooth : ContDiff ℝ ∞ w
  eqn : Equation B ε h w
  estimate : ∀ z, |w z| ≤ 2*(2*|ε*h|)*wt (edge B) (rate B) z

abbrev Fields (B : ℝ) := Packet B → Profile

def Uniform (F : Fields B) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i z, z ∈ square B → |F i z| ≤ C

variable {F H : Fields B}

theorem Uniform.congr (hf : Uniform F) (he : ∀ i z, z ∈ square B → F i z = H i z) :
    Uniform H := by
  obtain ⟨C,hc,h⟩ := hf
  exact ⟨C,hc,fun i z hz => by rw [← he i z hz]; exact h i z hz⟩

theorem uni_const (c : ℝ) : Uniform (B := B) (fun _ _ => c) :=
  ⟨|c|,abs_nonneg _,fun _ _ _ => le_rfl⟩

theorem uni_h : Uniform (B := B) (fun i _ => i.h) :=
  ⟨1,zero_le_one,fun i _ _ => by rw [abs_of_pos i.ah.1]; exact i.ah.2⟩

theorem uni_eps : Uniform (B := B) (fun i _ => i.ε) :=
  ⟨1,zero_le_one,fun i _ _ => by rw [abs_of_nonneg i.ae.1]; exact i.ae.2⟩

theorem Uniform.add (hf : Uniform F) (hh : Uniform H) :
    Uniform (fun i z => F i z + H i z) := by
  obtain ⟨C,hc,h⟩ := hf
  obtain ⟨D,hd,g⟩ := hh
  exact ⟨C+D,by positivity,fun i z hz =>
    (abs_add_le ..).trans (add_le_add (h i z hz) (g i z hz))⟩

theorem Uniform.neg (hf : Uniform F) : Uniform (fun i z => -F i z) := by
  obtain ⟨C,hc,h⟩ := hf
  exact ⟨C,hc,fun i z hz => by simpa using h i z hz⟩

theorem Uniform.sub (hf : Uniform F) (hh : Uniform H) :
    Uniform (fun i z => F i z - H i z) := hf.add hh.neg

theorem Uniform.mul (hf : Uniform F) (hh : Uniform H) :
    Uniform (fun i z => F i z * H i z) := by
  obtain ⟨C,hc,h⟩ := hf
  obtain ⟨D,hd,g⟩ := hh
  exact ⟨C*D,by positivity,fun i z hz => by
    rw [abs_mul]
    exact mul_le_mul (h i z hz) (g i z hz) (abs_nonneg _) hc⟩

theorem Uniform.exp (hf : Uniform F) : Uniform (fun i z => Real.exp (F i z)) := by
  obtain ⟨C,_,h⟩ := hf
  exact ⟨Real.exp C,(Real.exp_pos _).le,fun i z hz => by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (h i z hz))⟩

theorem uni_compact {f : ℝ × ℝ × ℝ → ℝ} (hf : Continuous f) :
    Uniform (B := B) (fun i z => f (i.ε,z)) := by
  have hk : IsCompact (Icc (0:ℝ) 1 ×ˢ square B) := isCompact_Icc.prod
    (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨C,h⟩ := hk.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max C 0,le_max_right ..,fun i z hz => by
    rw [← Real.norm_eq_abs]
    exact (h (i.ε,z) ⟨i.ae,hz⟩).trans (le_max_left ..)⟩

def axis (d : Bool) : ℝ × ℝ → ℝ := if d then Prod.snd else Prod.fst

def pd (d : Bool) : Profile → Profile := if d then dv else du

def along (d : Bool) (z : ℝ × ℝ) (x : ℝ) := if d then (z.1,x) else (x,z.2)

def lineInt (d : Bool) (q : ℝ) (f : Profile) (z : ℝ × ℝ) :=
  ∫ x in q..axis d z, f (along d z x)

theorem axis_mem (d : Bool) (ht : t ∈ square B) : axis d t ∈ domain B := by
  cases d
  · exact ht.1
  · exact ht.2

theorem along_mem (d : Bool) (ht : t ∈ square B) (hx : x ∈ domain B) :
    along d t x ∈ square B := by
  cases d
  · exact ⟨hx,ht.2⟩
  · exact ⟨ht.1,hx⟩

theorem Uniform.integrate (hf : Uniform F) (d : Bool) :
    Uniform (fun i => lineInt d (edge B) (F i)) := by
  obtain ⟨C,hc,h⟩ := hf
  refine ⟨C * (4 * Real.exp B - edge B), mul_nonneg hc (sub_nonneg.mpr (domain_lt B).le), ?_⟩
  intro i z hz
  have ht := axis_mem d hz
  unfold lineInt; rw [← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le_const (C := C) (fun x hx => ?_)).trans
  · rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub ht.2 le_rfl) hc
  · rw [Real.norm_eq_abs]
    exact h i _ (along_mem d hz (uIcc_subset_Icc (edge_domain B) ht (uIoc_subset_uIcc hx)))

theorem pd_hd (d : Bool) (hf : ContDiff ℝ ∞ f) (z : ℝ × ℝ) :
    HasDerivAt (fun x => f (along d z x)) (pd d f z) (axis d z) := by
  cases d
  · exact (grad_smooth (t := z) hf.contDiffAt).fst
  · exact (grad_smooth (t := z) hf.contDiffAt).snd

theorem pd_smooth (d : Bool) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (pd d f) := by
  cases d
  · exact du_smooth hf
  · exact dv_smooth hf

theorem pd_add (d : Bool) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (t : ℝ × ℝ) :
    pd d (fun z => f z + g z) t = pd d f t + pd d g t := by
  cases d
  · exact ((grad_smooth hf.contDiffAt).add (grad_smooth hg.contDiffAt)).left
  · exact ((grad_smooth hf.contDiffAt).add (grad_smooth hg.contDiffAt)).right

theorem pd_mul (d : Bool) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (t : ℝ × ℝ) :
    pd d (fun z => f z * g z) t = pd d f t * g t + f t * pd d g t := by
  cases d
  · exact ((grad_smooth hf.contDiffAt).mul (grad_smooth hg.contDiffAt)).left
  · exact ((grad_smooth hf.contDiffAt).mul (grad_smooth hg.contDiffAt)).right

theorem pd_exp (d : Bool) (hf : ContDiff ℝ ∞ f) (t : ℝ × ℝ) :
    pd d (fun z => Real.exp (f z)) t = Real.exp (f t) * pd d f t := by
  cases d
  · exact (grad_smooth hf.contDiffAt).exp.left
  · exact (grad_smooth hf.contDiffAt).exp.right

structure Tame (F : Fields B) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (F i)
  val : Uniform F
  scaled : ∀ d, Uniform (fun i z => i.h * pd d (F i) z)

structure Controlled (F : Fields B) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (F i)
  val : Uniform F
  deriv : ∀ d, Tame (fun i => pd d (F i))

theorem Tame.add (hf : Tame F) (hg : Tame H) : Tame (fun i z => F i z + H i z) :=
  ⟨fun i => (hf.smooth i).add (hg.smooth i), hf.val.add hg.val, fun d =>
   ((hf.scaled d).add (hg.scaled d)).congr fun i z _ => by
     rw [pd_add d (hf.smooth i) (hg.smooth i),mul_add]⟩

theorem Tame.mul (hf : Tame F) (hg : Tame H) : Tame (fun i z => F i z * H i z) :=
  ⟨fun i => (hf.smooth i).mul (hg.smooth i), hf.val.mul hg.val, fun d =>
    (((hf.scaled d).mul hg.val).add (hf.val.mul (hg.scaled d))).congr fun i z _ => by
      rw [pd_mul d (hf.smooth i) (hg.smooth i)]; ring⟩

theorem Controlled.tame (hf : Controlled F) : Tame F :=
  ⟨hf.smooth,hf.val,fun d => uni_h.mul (hf.deriv d).val⟩

theorem Controlled.add (hf : Controlled F) (hg : Controlled H) :
    Controlled (fun i z => F i z + H i z) :=
  ⟨fun i => (hf.smooth i).add (hg.smooth i),hf.val.add hg.val,fun d => by
    simp_rw [show (fun i => pd d (fun z => F i z + H i z)) = _ from
      funext fun i => funext (pd_add d (hf.smooth i) (hg.smooth i))]
    exact (hf.deriv d).add (hg.deriv d)⟩

theorem Controlled.mul (hf : Controlled F) (hg : Controlled H) :
    Controlled (fun i z => F i z * H i z) :=
  ⟨fun i => (hf.smooth i).mul (hg.smooth i),hf.val.mul hg.val,fun d => by
    rw [show (fun i => pd d (fun z => F i z * H i z)) = _ from
      funext fun i => funext (pd_mul d (hf.smooth i) (hg.smooth i))]
    exact ((hf.deriv d).mul hg.tame).add (hf.tame.mul (hg.deriv d))⟩

theorem Controlled.exp (hf : Controlled F) : Controlled (fun i z => Real.exp (F i z)) := by
  have E : Tame (fun i z => Real.exp (F i z)) := by
    refine ⟨fun i => (hf.smooth i).exp,hf.val.exp,fun d => ?_⟩
    exact (uni_h.mul (hf.val.exp.mul (hf.deriv d).val)).congr fun i z _ => by
      rw [pd_exp d (hf.smooth i)]
  refine ⟨E.smooth,E.val,fun d => ?_⟩
  rw [show (fun i => pd d (fun z => Real.exp (F i z))) = _ from
    funext fun i => funext (pd_exp d (hf.smooth i))]
  exact E.mul (hf.deriv d)

def Slow (F : Fields B) : Prop :=
  ∃ f : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ f ∧ F = fun i z => f (i.ε,z)

theorem Slow.smooth (hf : Slow F) (i : Packet B) : ContDiff ℝ ∞ (F i) := by
  obtain ⟨f,hf,rfl⟩ := hf
  exact hf.comp (contDiff_const.prodMk contDiff_id)

theorem Slow.val (hf : Slow F) : Uniform F := by
  obtain ⟨f,hf,rfl⟩ := hf
  exact uni_compact hf.continuous

theorem Slow.diff (hf : Slow F) (d : Bool) : Slow (fun i => pd d (F i)) := by
  obtain ⟨f,hf,rfl⟩ := hf
  let V : ℝ × ℝ × ℝ := if d then (0,0,1) else (0,1,0)
  refine ⟨fun x => fderiv ℝ f x V, (hf.fderiv_right (by simp)).clm_apply contDiff_const, ?_⟩
  ext i z
  have hc : HasDerivAt (fun t => (i.ε,along d z t)) V (axis d z) := by
    cases d
    · exact (hasDerivAt_const z.1 i.ε).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ z.2))
    · exact (hasDerivAt_const z.2 i.ε).prodMk ((hasDerivAt_const _ z.1).prodMk (hasDerivAt_id' _))
  have H := ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ hc).deriv
  cases d <;> exact H

theorem Slow.tame (hf : Slow F) : Tame F :=
  ⟨hf.smooth,hf.val,fun d => uni_h.mul (hf.diff d).val⟩

theorem Slow.control (hf : Slow F) : Controlled F :=
  ⟨hf.smooth,hf.val,fun d => (hf.diff d).tame⟩

theorem slow_const (a : ℝ) : Slow (B := B) (fun _ _ => a) := ⟨_,contDiff_const,rfl⟩

theorem slow_axis (d : Bool) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    Slow (B := B) (fun _ z => f (axis d z)) := by
  refine ⟨fun z => f (axis d z.2), hf.comp ?_,rfl⟩
  cases d
  · exact contDiff_snd.fst
  · exact contDiff_snd.snd

theorem slow_rad (B : ℝ) : Slow (B := B) (fun i => rad B i.ε) := by
  have hf : ContDiff ℝ ∞ (fun z : ℝ × ℝ => lineScale B z.1 z.2) := by
    change ContDiff ℝ ∞ (fun z : ℝ × ℝ => z.2 - 2*z.1^2*primitive (energy B) z.2)
    exact contDiff_snd.sub ((contDiff_const.mul (contDiff_fst.pow 2)).mul
      ((primitive_smooth (energy_smooth B)).comp contDiff_snd))
  exact ⟨fun z => rad B z.1 z.2,
    ((hf.comp (contDiff_fst.prodMk contDiff_snd.fst)).add
      (hf.comp (contDiff_fst.prodMk contDiff_snd.snd))).div_const _,rfl⟩

theorem slow_safe (B : ℝ) : Slow (B := B) (fun i => safeR B i.ε) := by
  obtain ⟨f,hf,he⟩ := slow_rad B
  refine ⟨_, (raised_smooth (onset B / 5)).comp hf, ?_⟩
  ext i z
  exact congrArg (raised (onset B/5)) (congrFun (congrFun he i) z)

theorem joint_safe (B : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ => safeR B z.1 z.2) := by
  have h (f : ℝ × ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ => lineScale B z.1 (f z)) :=
    hf.sub ((contDiff_const.mul (contDiff_fst.pow 2)).mul
      ((primitive_smooth (energy_smooth B)).comp hf))
  exact (raised_smooth _).comp (((h _ contDiff_snd.fst).add (h _ contDiff_snd.snd)).div_const _)

theorem joint_slope (B : ℝ) (d : Bool) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ => safeSlope B z.1 (axis d z.2)) := by
  have ha : ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ => axis d z.2) := by
    cases d
    · exact contDiff_snd.fst
    · exact contDiff_snd.snd
  simp only [safeSlope, scale_deriv]
  exact (raised_smooth _).comp (contDiff_const.sub
    ((contDiff_const.mul (contDiff_fst.pow 2)).mul ((energy_smooth B).comp ha)))

theorem slow_kernel (B : ℝ) : Slow (B := B) (fun i => kernel B i.ε) :=
  ⟨fun z => kernel B z.1 z.2, ((joint_slope B false).mul (joint_slope B true)).div
    (contDiff_const.mul ((joint_safe B).pow 2)) fun _ =>
      (mul_pos (by norm_num) (pow_pos (safe_pos ..) _)).ne',rfl⟩

def amp (B ε : ℝ) : Profile := fun z => (Real.sqrt (safeR B ε z))⁻¹

theorem slow_amp (B : ℝ) : Slow (B := B) (fun i => amp B i.ε) :=
  ⟨fun z => amp B z.1 z.2, ((joint_safe B).sqrt (fun _ => (safe_pos ..).ne')).inv
    (fun _ => (Real.sqrt_pos.mpr (safe_pos ..)).ne'),rfl⟩

def Tiny (F : Fields B) := Uniform (fun i z => F i z / i.h)

theorem Tiny.val (hf : Tiny F) : Uniform F := by
  unfold Tiny at hf
  exact (hf.mul uni_h).congr fun i _ _ => div_mul_cancel₀ _ i.ah.1.ne'

theorem Tiny.add (hf : Tiny F) (hg : Tiny H) : Tiny (fun i z => F i z + H i z) := by
  unfold Tiny at *
  exact (hf.add hg).congr fun _ _ _ => (add_div ..).symm

theorem Tiny.mul (hf : Tiny F) (hg : Uniform H) : Tiny (fun i z => F i z * H i z) := by
  unfold Tiny at *
  exact (hf.mul hg).congr fun _ _ _ => by ring

theorem Tiny.integrate (hf : Tiny F) (d : Bool) :
    Tiny (fun i => lineInt d (edge B) (F i)) := by
  unfold Tiny at *
  exact (hf.integrate d).congr fun i z _ => by simp [lineInt, integral_div]

theorem tiny_w (B : ℝ) : Tiny (B := B) (fun i => i.w) := by
  have hc : Uniform (B := B) (fun _ => wt (edge B) (rate B)) :=
    uni_compact (f := fun z => wt (edge B) (rate B) z.2) ((wt_cont ..).comp continuous_snd)
  obtain ⟨C,hc,hb⟩ := hc
  refine ⟨4*C,by positivity,fun i z hz => ?_⟩
  have hp := i.ah.1
  have he := i.ae.1
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  apply (i.estimate z).trans
  rw [abs_of_nonneg (by positivity : 0 ≤ i.ε*i.h)]
  have H : i.ε * wt (edge B) (rate B) z ≤ C :=
    (mul_le_of_le_one_left (wt_pos ..).le i.ae.2).trans ((le_abs_self _).trans (hb i z hz))
  linarith [mul_le_mul_of_nonneg_right H hp.le]

theorem Tame.sub (hf : Tame F) (hg : Tame H) : Tame (fun i z => F i z - H i z) := by
  convert hf.add (((slow_const (-1)).tame).mul hg) using 1
  ext i z
  ring

theorem tame_h (B : ℝ) : Tame (B := B) (fun i _ => i.h) :=
  ⟨fun _ => contDiff_const,uni_h,fun d => (uni_const 0).congr fun i z _ => by
    cases d <;> simp [pd,du,dv]⟩

theorem tame_ε (B : ℝ) : Tame (B := B) (fun i _ => i.ε) :=
  (show Slow (B := B) (fun i _ => i.ε) from ⟨Prod.fst,contDiff_fst,rfl⟩).tame

/-! ## Leading harmonics and derivative estimates for the polarization -/

def theta (B x : ℝ) := Real.log (raised (onset B) x)
def carrier (B x : ℝ) := x * envelope B x

theorem theta_smooth (B : ℝ) : ContDiff ℝ ∞ (theta B) :=
  (raised_smooth _).log fun _ => (raised_pos (onset_pos B) _).ne'
theorem carrier_smooth (B : ℝ) : ContDiff ℝ ∞ (carrier B) :=
  contDiff_id.mul (envelope_smooth B)

theorem theta_deriv (hx : onset B < x) : deriv (theta B) x = x⁻¹ := by
  have he : theta B =ᶠ[𝓝 x] Real.log :=
    (eventually_gt_nhds hx).mono fun t ht => by simp [theta,raised_eq (onset_pos B) ht.le]
  exact (Real.hasDerivAt_log ((onset_pos B).trans hx).ne').congr_of_eventuallyEq he |>.deriv

theorem carrier_cancel (B x : ℝ) : carrier B x * deriv (theta B) x = envelope B x := by
  rcases le_or_gt x (onset B) with h|h
  · simp [carrier,envelope_zero h]
  · rw [carrier,theta_deriv h]
    have := (onset_pos B).trans h
    field_simp

theorem axis_grad (d : Bool) {F : ℝ → ℝ} (_hf : ContDiff ℝ ∞ F) (z : ℝ × ℝ) (e : Bool) :
    pd e (fun t => F (axis d t)) z = if e = d then deriv F (axis d z) else 0 := by
  cases d <;> cases e <;> simp [axis,pd,du,dv]

def osc (B h : ℝ) (x : ℝ) := theta B x / h

theorem tame_osc (d : Bool) {A : ℝ → ℝ} (ha : ContDiff ℝ ∞ A)
    (hb : ∀ x, |A x| ≤ 1) (hc : ∀ x, |deriv A x| ≤ 1) :
    Tame (B := B) (fun i z => A (osc B i.h (axis d z))) := by
  have h (i : Packet B) : ContDiff ℝ ∞ (fun x => A (osc B i.h x)) :=
    ha.comp ((theta_smooth B).div_const i.h)
  refine ⟨fun i => (slow_axis (B := B) d (h i)).smooth i, ⟨1,zero_le_one,fun _ _ _ => hb _⟩,?_⟩
  intro e
  have hu : Uniform (B := B) (fun i z => deriv A (osc B i.h (axis d z))) :=
    ⟨1,zero_le_one,fun _ _ _ => hc _⟩
  by_cases he : e = d
  · have hd := (slow_axis (B := B) d (contDiff_infty_iff_deriv.mp (theta_smooth B)).2).val
    apply (hu.mul hd).congr
    intro i z _
    have ht := ((theta_smooth B).differentiable (by simp) (axis d z)).hasDerivAt.div_const i.h
    have HA := ((ha.differentiable (by simp) (osc B i.h (axis d z))).hasDerivAt.comp _ ht).deriv
    rw [axis_grad d (h i) z e, ite_eq_left he]
    change _ = i.h * deriv (A ∘ osc B i.h) _
    rw [HA]
    have := i.ah.1
    field_simp
  · exact (uni_const 0).congr fun i z _ => by rw [axis_grad d (h i) z e, ite_eq_right he, mul_zero]

theorem tame_cos (B : ℝ) (d : Bool) :
    Tame (B := B) (fun i z => Real.cos (osc B i.h (axis d z))) :=
  tame_osc d Real.contDiff_cos Real.abs_cos_le_one fun x => by
    rw [(Real.hasDerivAt_cos x).deriv,abs_neg]; exact Real.abs_sin_le_one _

theorem tame_sin (B : ℝ) (d : Bool) :
    Tame (B := B) (fun i z => Real.sin (osc B i.h (axis d z))) :=
  tame_osc d Real.contDiff_sin Real.abs_sin_le_one fun x => by
    rw [(Real.hasDerivAt_sin x).deriv]; exact Real.abs_cos_le_one _

def leading (B ε h x : ℝ) := ε * envelope B x * Real.cos (osc B h x)

theorem leading_tame (B : ℝ) (d : Bool) :
    Tame (B := B) (fun i z => leading B i.ε i.h (axis d z)) :=
  ((tame_ε B).mul (slow_axis d (envelope_smooth B)).tame).mul (tame_cos B d)

theorem signal_deriv (B ε h x : ℝ) (hh : 0 < h) :
    deriv (signal B ε h) x = leading B ε h x +
      h * (ε * deriv (carrier B) x * Real.sin (osc B h x)) := by
  have he : signal B ε h = fun x => ε*h*carrier B x * Real.sin (osc B h x) := by
    ext y
    rcases le_or_gt y (onset B) with h|h
    · simp [signal_zero h,carrier,envelope_zero h]
    · simp [signal,h,carrier,osc,theta,raised_eq (onset_pos B) h.le,mul_assoc]
  rw [he]
  have hc := ((carrier_smooth B).differentiable (by simp) x).hasDerivAt
  have ht := ((theta_smooth B).differentiable (by simp) x).hasDerivAt
  unfold leading osc
  refine Eq.trans ((hc.const_mul (ε*h)).mul (ht.div_const h).sin).deriv ?_
  rw [← carrier_cancel B x]
  field_simp
  ring

theorem signal_est (B : ℝ) (d : Bool) :
    Tame (B := B) (fun i z => deriv (signal B i.ε i.h) (axis d z)) ∧
    Tiny (B := B) (fun i z => deriv (signal B i.ε i.h) (axis d z) - leading B i.ε i.h (axis d z)) := by
  have T := ((tame_ε B).mul (slow_axis d
    (contDiff_infty_iff_deriv.mp (carrier_smooth B)).2).tame).mul (tame_sin B d)
  constructor
  · convert (leading_tame B d).add ((tame_h B).mul T) using 1
    exact funext fun i => funext fun z => signal_deriv _ _ _ _ i.ah.1
  · apply T.val.congr
    intro i z _
    dsimp only
    rw [signal_deriv _ _ _ _ i.ah.1]
    have := i.ah.1
    field_simp
    ring

theorem intU_grad (q : ℝ) (hf : ContDiff ℝ ∞ f) (z : ℝ × ℝ) :
    Grad (intU q f) z (f z) (intU q (dv f) z) := by
  have hg : Continuous (f ∘ Prod.swap) := hf.continuous.comp continuous_swap
  have hd : Continuous (dv f ∘ Prod.swap) := (dv_smooth hf).continuous.comp continuous_swap
  exact ⟨intU_fst q hf.continuous z, (intV_grad q hg hd
    (fun t => (grad_smooth (t := t.swap) hf.contDiffAt).snd) z.swap).fst⟩

theorem line_smooth (q : ℝ) (hf : ContDiff ℝ ∞ f) (d : Bool) :
    ContDiff ℝ ∞ (lineInt d q f) := by
  apply contDiff_infty.mpr
  intro n
  cases d
  · exact intU_smooth q (contDiff_infty.mp hf n)
  · exact intV_smooth q (contDiff_infty.mp hf n)

theorem line_pd (q : ℝ) (hf : ContDiff ℝ ∞ f) (d e : Bool) (t : ℝ × ℝ) :
    pd e (lineInt d q f) t = if d = e then f t else lineInt d q (pd e f) t := by
  have H := intV_grad q hf.continuous (du_smooth hf).continuous
    (fun s => (grad_smooth (t := s) hf.contDiffAt).fst) t
  cases d <;> cases e
  · exact (intU_grad q hf t).left
  · exact (intU_grad q hf t).right
  · exact H.left
  · exact H.right

theorem Tame.integrate (hf : Tame F) (d : Bool) :
    Tame (fun i => lineInt d (edge B) (F i)) := by
  refine ⟨fun i => line_smooth _ (hf.smooth i) d,hf.val.integrate d,fun e => ?_⟩
  by_cases he : d = e
  · exact (uni_h.mul hf.val).congr fun i z _ => by simp [line_pd _ (hf.smooth i),he]
  · exact ((hf.scaled e).integrate d).congr fun i z _ => by
      rw [line_pd _ (hf.smooth i),ite_eq_right he]
      simp [lineInt,integral_const_mul]

def Packet.force (i : Packet B) : Profile := fun z => kernel B i.ε z * i.w z

theorem Packet.dw (i : Packet B) (d : Bool) :
    pd d i.w = fun z => deriv (signal B i.ε i.h) (axis d z) -
      lineInt (!d) (edge B) i.force z := by
  have hc : Continuous i.force := (kernel_smooth ..).continuous.mul i.smooth.continuous
  ext z
  have h := (signal_smooth B i.ε i.h).differentiable (by simp)
  have hs : Grad (source B i.ε i.h) z (deriv (signal B i.ε i.h) z.1)
      (deriv (signal B i.ε i.h) z.2) :=
    ⟨(h z.1).hasDerivAt.add_const (signal B i.ε i.h z.2), (h z.2).hasDerivAt.const_add (signal B i.ε i.h z.1)⟩
  have H := (hs.sub (rect_grad (edge B) hc z)).congr (g := i.w) (Eventually.of_forall i.eqn)
  cases d
  · exact H.left
  · exact H.right

theorem tiny_force (B : ℝ) : Tiny (B := B) (fun i => i.force) := by
  unfold Tiny
  exact ((slow_kernel B).val.mul (tiny_w B)).congr fun i z _ => by unfold Packet.force; ring

theorem tame_w (B : ℝ) : Tame (B := B) (fun i => i.w) := by
  refine ⟨fun i => i.smooth,(tiny_w B).val,fun d => ?_⟩
  exact (uni_h.mul ((signal_est B d).1.val.sub ((tiny_force B).val.integrate (!d)))).congr
    fun i z _ => by rw [i.dw]

theorem controlled_w (B : ℝ) : Controlled (B := B) (fun i => i.w) := by
  refine ⟨fun i => i.smooth,(tiny_w B).val,fun d => ?_⟩
  have hf : Tame (B := B) (fun i => i.force) := (slow_kernel B).tame.mul (tame_w B)
  simp_rw [Packet.dw]
  exact (signal_est B d).1.sub (hf.integrate (!d))

theorem dw_est (B : ℝ) (d : Bool) :
    Tiny (B := B) (fun i z => pd d i.w z - leading B i.ε i.h (axis d z)) := by
  have h1 := (signal_est B d).2
  have h2 := (tiny_force B).integrate (!d)
  unfold Tiny at *
  exact (h1.sub h2).congr fun i z _ => by dsimp only; rw [i.dw]; ring

def Packet.pol (i : Packet B) : Profile := polar B i.ε i.w

theorem Packet.pol_eq (i : Packet B) : i.pol = fun z => i.w z * amp B i.ε z := by
  ext z
  simp [pol,polar,amp,div_eq_mul_inv]

theorem controlled_pol (B : ℝ) : Controlled (B := B) (fun i => i.pol) := by
  rw [show (fun i : Packet B => i.pol) = _ from funext Packet.pol_eq]
  exact (controlled_w B).mul (slow_amp B).control

theorem tiny_pol (B : ℝ) : Tiny (B := B) (fun i => i.pol) := by
  rw [show (fun i : Packet B => i.pol) = _ from funext Packet.pol_eq]
  exact (tiny_w B).mul (slow_amp B).val

def Packet.mainTerm (i : Packet B) (d : Bool) : Profile := fun z =>
  leading B i.ε i.h (axis d z) * amp B i.ε z

theorem pol_est (B : ℝ) (d : Bool) :
    Tiny (B := B) (fun i z => pd d i.pol z - i.mainTerm d z) := by
  have H := ((dw_est B d).mul (slow_amp B).val).add
    ((tiny_w B).mul ((slow_amp B).diff d).val)
  unfold Tiny at *
  apply H.congr
  intro i z _
  simp only [i.pol_eq,pd_mul d i.smooth ((slow_amp B).smooth i),Packet.mainTerm]
  ring

/-! ## Cancellation of the averaged energy in the constraints -/

def Packet.flow (i : Packet B) (d : Bool) := flux B i.ε (axis d) (pd d i.pol)

def Packet.pot (i : Packet B) :=
  potential (edge B) (i.flow false) (i.flow true)

theorem Packet.wave (i : Packet B) : Wave B i.ε i.h i.pol i.pot :=
  field_wave i.small i.ah.1 i.smooth i.eqn

theorem slow_recip (B : ℝ) (d : Bool) :
    Slow (B := B) (fun i z => (safeSlope B i.ε (axis d z))⁻¹) :=
  ⟨_,(joint_slope B d).inv fun _ => (slope_pos ..).ne',rfl⟩

theorem tame_flow (B : ℝ) (d : Bool) : Tame (B := B) (fun i => i.flow d) := by
  have D := (controlled_pol B).deriv d
  have A := (slow_axis (B := B) d (envelope_smooth B)).tame
  have E := tame_ε B
  convert (((((slow_const 2).tame.mul (slow_rad B).tame).mul (D.mul D)).sub
    ((E.mul E).mul (A.mul A))).mul (slow_recip B d).tame) using 1
  ext i z
  simp [Packet.flow,flux,pow_two,div_eq_mul_inv]

theorem Packet.flow_eq (i : Packet B) (d : Bool) (ht : t ∈ square B) :
    pd d i.pot t = i.flow d t := by
  obtain ⟨_,_,_,_,hu,hv⟩ := i.wave.2.1 t.1 ht.1 t.2 ht.2
  have aux (x : ℝ) (hx : x ∈ domain B) (a b : ℝ) (H : deriv (lineScale B i.ε) x * a = b) :
      a = b / safeSlope B i.ε x := by
    rw [eq_div_iff (slope_pos ..).ne', (i.small.slope_local hx).self_of_nhds, mul_comm]
    exact H
  cases d
  · exact aux _ ht.1 _ _ hu
  · exact aux _ ht.2 _ _ hv

theorem main_uniform (B : ℝ) (d : Bool) : Uniform (B := B) (fun i => i.mainTerm d) :=
  (leading_tame B d).val.mul (slow_amp B).val

def avg (B ε x : ℝ) := ε^2 * envelope B x^2 / safeSlope B ε x
def harmonic (B ε h x : ℝ) := avg B ε x * Real.cos (2*osc B h x)

theorem Packet.main_cancel (i : Packet B) (d : Bool) (ht : t ∈ square B) :
    (2*rad B i.ε t * (i.mainTerm d t)^2 - i.ε^2 * envelope B (axis d t)^2) /
      safeSlope B i.ε (axis d t) = harmonic B i.ε i.h (axis d t) := by
  unfold Packet.mainTerm leading amp harmonic avg
  rw [Real.cos_two_mul]
  by_cases ha : axis d t ≤ onset B
  · rw [envelope_zero ha]; ring
  have hb : onset B ≤ t.1 ∨ onset B ≤ t.2 := by
    cases d
    · exact .inl (le_of_not_ge ha)
    · exact .inr (le_of_not_ge ha)
  have hr := (i.small.safe_local ht.1 ht.2 hb).self_of_nhds
  have hs := safe_pos B i.ε t
  have hn := slope_pos B i.ε (axis d t)
  rw [← hr, mul_pow, inv_pow, Real.sq_sqrt hs.le]
  field_simp

theorem flow_remainder (B : ℝ) (d : Bool) :
    Tiny (B := B) (fun i z => i.flow d z - harmonic B i.ε i.h (axis d z)) := by
  have h := (((pol_est B d).mul ((controlled_pol B).deriv d |>.val.add
    (main_uniform B d))).mul ((uni_const 2).mul (slow_rad B).val)).mul (slow_recip B d).val
  unfold Tiny at *
  apply h.congr
  intro i z hz
  dsimp only
  rw [← i.main_cancel d hz,Packet.flow,flux]
  ring

def ant (B ε h x : ℝ) := h * (x/2 * avg B ε x) * Real.sin (2*osc B h x)

theorem joint_ant_coeff (B : ℝ) (d : Bool) :
    ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ => axis d t.2 / 2 * avg B t.1 (axis d t.2)) := by
  have H : ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ => axis d t.2) := by
    cases d
    · exact contDiff_snd.fst
    · exact contDiff_snd.snd
  exact (H.div_const 2).mul (((contDiff_fst.pow 2).mul
    (((envelope_smooth B).comp H).pow 2)).div (joint_slope B d) fun _ => (slope_pos ..).ne')

theorem ant_coeff_smooth (B ε : ℝ) : ContDiff ℝ ∞ (fun x => x/2 * avg B ε x) :=
  (joint_ant_coeff B false).comp (contDiff_const (c := ε) |>.prodMk
    (contDiff_id.prodMk (contDiff_const (c := (0:ℝ)))))

theorem ant_smooth (B ε h : ℝ) : ContDiff ℝ ∞ (ant B ε h) :=
  (contDiff_const.mul (ant_coeff_smooth B ε)).mul
    (contDiff_const.mul ((theta_smooth B).div_const h)).sin

theorem ant_deriv (B ε x : ℝ) (hh : 0 < h) :
    deriv (ant B ε h) x = harmonic B ε h x +
      h * (deriv (fun t => t/2 * avg B ε t) x * Real.sin (2*osc B h x)) := by
  have hd := ((ant_coeff_smooth B ε).differentiable (by simp) x).hasDerivAt
  have ht := ((theta_smooth B).differentiable (by simp) x).hasDerivAt
  refine Eq.trans ((hd.const_mul h).mul ((ht.div_const h).const_mul 2).sin).deriv ?_
  have H : x*avg B ε x*deriv (theta B) x = avg B ε x := by
    rcases le_or_gt x (onset B) with hx | hx
    · simp [avg,envelope_zero hx]
    · rw [theta_deriv hx]
      have := (onset_pos B).trans hx
      field_simp
  unfold harmonic osc
  field_simp
  linear_combination Real.cos (2 * theta B x / h) * H

theorem scaled_ant (B : ℝ) (d : Bool) :
    Tiny (B := B) (fun i t => ant B i.ε i.h (axis d t)) ∧
    Tiny (B := B) (fun i t => i.flow d t - deriv (ant B i.ε i.h) (axis d t)) := by
  have h : Slow (B := B) (fun i t => axis d t / 2 * avg B i.ε (axis d t)) :=
    ⟨_,joint_ant_coeff B d,rfl⟩
  have hs : Uniform (B := B) (fun i t => Real.sin (2 * osc B i.h (axis d t))) :=
    ⟨1,zero_le_one,fun _ _ _ => Real.abs_sin_le_one _⟩
  constructor
  · exact (h.val.mul hs).congr fun i z _ => by
      simp only [ant]
      have := i.ah.1
      field_simp
  · have H := flow_remainder B d
    unfold Tiny at *
    apply (H.sub ((h.diff d).val.mul hs)).congr
    intro i z _
    dsimp only
    rw [axis_grad d (ant_coeff_smooth B i.ε) z d, ite_eq_left rfl, ant_deriv _ _ _ i.ah.1]
    have := i.ah.1
    field_simp
    ring

theorem tiny_line (B : ℝ) (d : Bool) :
    Tiny (B := B) (fun i => lineInt d (edge B) (i.flow d)) := by
  obtain ⟨h1,h2⟩ := scaled_ant B d
  have H := (h2.integrate d).add h1
  unfold Tiny at *
  apply H.congr
  intro i z _
  dsimp only
  unfold lineInt
  have he (y : ℝ) : axis d (along d z y) = y := by cases d <;> rfl
  simp only [he]
  have hd := ant_smooth B i.ε i.h
  have hc : Continuous (fun y => i.flow d (along d z y)) := by
    refine ((tame_flow B d).smooth i).continuous.comp (f := along d z) ?_
    cases d
    · exact continuous_id.prodMk continuous_const
    · exact continuous_const.prodMk continuous_id
  rw [integral_sub (hc.intervalIntegrable ..) ((hd.continuous_deriv (by simp)).intervalIntegrable ..),
    integral_deriv_eq_sub (fun x _ => hd.differentiable (by simp) x)
      ((hd.continuous_deriv (by simp)).intervalIntegrable ..)]
  have h0 : ant B i.ε i.h (edge B) = 0 := by
    simp [ant,avg,envelope_zero (edge_onset B).le]
  rw [h0]
  ring

theorem tiny_pot (B : ℝ) : Tiny (B := B) (fun i => i.pot) := by
  have ht : Tiny (B := B) (fun i z => intU (edge B) (i.flow false) (z.1,edge B)) := by
    obtain ⟨C,hc,h⟩ := tiny_line B false
    exact ⟨C,hc,fun i z hz => h i (z.1,edge B) ⟨hz.1,edge_domain B⟩⟩
  exact ht.add (tiny_line B true)

theorem pd_congr (d : Bool) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : EqOn f g (square B)) (ht : t ∈ square B) :
    pd d f t = pd d g t :=
  same_deriv (domain_lt B) (axis_mem d ht) (fun _ hx => he (along_mem d ht hx))
    (pd_hd d hf t) (pd_hd d hg t)

theorem controlled_pot (B : ℝ) : Controlled (B := B) (fun i => i.pot) := by
  have hp (i : Packet B) : ContDiff ℝ ∞ i.pot :=
    potential_smooth _ ((tame_flow B false).smooth i) ((tame_flow B true).smooth i)
  refine ⟨hp,(tiny_pot B).val,fun d => ⟨fun i => pd_smooth d (hp i),?_,?_⟩⟩
  · exact (tame_flow B d).val.congr fun i _ hz => (i.flow_eq d hz).symm
  · intro e
    apply ((tame_flow B d).scaled e).congr
    intro i z hz
    exact congrArg (i.h * ·) (pd_congr e ((tame_flow B d).smooth i) (pd_smooth d (hp i))
      (fun _ ht => (i.flow_eq d ht).symm) hz)

theorem Tiny.exp_sub (hf : Tiny F) : Tiny (fun i z => Real.exp (F i z) - 1) := by
  obtain ⟨C,hc,h⟩ := hf.val
  obtain ⟨D,hd,h'⟩ := hf
  refine ⟨Real.exp C * D,by positivity,fun i z hz => ?_⟩
  obtain ⟨y,hy,he⟩ := increment Real.hasDerivAt_exp 0 (F i z)
  simp only [Real.dist_eq,sub_zero,Real.exp_zero] at he hy
  dsimp only
  rw [he,mul_div_assoc,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self y).trans (hy.trans (h i z hz))))
    (h' i z hz) (abs_nonneg _) (Real.exp_pos _).le

/-! ## Component estimates and transfer to any solution -/

structure Near (F H : Fields B) : Prop where
  control : Controlled F
  approx : Tiny (fun i z => F i z - H i z)

theorem near_exp (hc : Controlled F) (ht : Tiny F) :
    Near (fun i z => Real.exp (F i z)) (fun _ _ => 1) := ⟨hc.exp,ht.exp_sub⟩

theorem Near.mul {A : Fields B} (hf : Near F H) (ha : Controlled A) :
    Near (fun i z => A i z * F i z) (fun i z => A i z * H i z) := by
  refine ⟨ha.mul hf.control,?_⟩
  have h := hf.approx.mul ha.val
  unfold Tiny at *
  exact h.congr fun i z _ => by ring

def component (P G : Fields B) (j : Fin 4) : Fields B := fun i z =>
  ![-Real.exp (2 * (G i z + P i z))/2, -Real.exp (2 * (G i z + P i z))/2,
    rad B i.ε z ^ 2 * Real.exp (2 * P i z), Real.exp (-2 * P i z)] j

def current (B : ℝ) (j : Fin 4) : Fields B := component (fun i => i.pol) (fun i => i.pot) j
def limitField (B : ℝ) (j : Fin 4) : Fields B := component (fun _ _ => 0) (fun _ _ => 0) j

theorem near_component (B : ℝ) (j : Fin 4) : Near (current B j) (limitField B j) := by
  have hc := controlled_pol B
  have ht := tiny_pol B
  have aux {F : Fields B} (a : ℝ) (hf : Controlled F) (ht : Tiny F) :
      Near (B := B) (fun i z => Real.exp (a*F i z)) (fun _ _ => 1) := by
    apply near_exp ((slow_const a).control.mul hf)
    have h := ht.mul (uni_const a)
    unfold Tiny at *
    exact h.congr fun i z _ => by ring
  have hA := (aux 2 ((controlled_pot B).add hc) ((tiny_pot B).add ht)).mul
    (slow_const (-(1/2))).control
  have hU := (aux 2 hc ht).mul ((slow_rad B).control.mul (slow_rad B).control)
  have hX := aux (-2) hc ht
  fin_cases j
  · convert hA using 1 <;> ext i z <;> simp [current,component,limitField] <;> ring
  · convert hA using 1 <;> ext i z <;> simp [current,component,limitField] <;> ring
  · convert hU using 1 <;> ext i z <;> simp [current,component,limitField] <;> ring
  · convert hX using 1 <;> ext i z <;> simp [current,component,limitField]

def cd (j : Fin 4) (f : Profile) : Profile := chooseDir (du f) (dv f) j

theorem cd_cont (j : Fin 4) (hf : Controlled F) : Tame (fun i => cd j (F i)) := by
  fin_cases j
  · exact hf.deriv false
  · exact hf.deriv true
  · exact (slow_const 0).tame
  · exact (slow_const 0).tame

theorem cd_scaled (j : Fin 4) (hf : Tame F) :
    Uniform (fun i z => i.h * cd j (F i) z) := by
  fin_cases j
  · exact hf.scaled false
  · exact hf.scaled true
  · exact (uni_const 0).congr fun _ _ _ => by simp [cd,chooseDir]
  · exact (uni_const 0).congr fun _ _ _ => by simp [cd,chooseDir]

theorem cd_eq (j : Fin 4) (hf : ContDiff ℝ ∞ f) :
    dCoord j (fun p => f (uv p)) = fun p => cd j f (uv p) := by
  ext p
  have H := (grad_smooth (t := uv p) hf.contDiffAt).coord (p := p) j
  rw [H]
  fin_cases j <;> simp [cd,chooseDir]

theorem common_bound {ι : Type} [Finite ι] {A : ι → Fields B} (hf : ∀ j, Uniform (A j)) :
    ∃ C : ℝ, 0 < C ∧ ∀ j i z, z ∈ square B → |A j i z| ≤ C := by
  choose c _ h using hf
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  exact ⟨max C 1,lt_max_of_lt_right zero_lt_one,
    fun j i z hz => (h j i z hz).trans ((hC (Set.mem_range_self j)).trans (le_max_left ..))⟩

theorem packet_bounds (B : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ i : Packet B,
    MetricBounds B i.h C (ripple B i.ε i.pol i.pot) (background B i.ε) := by
  obtain ⟨C,hc,c⟩ := common_bound (A := fun j i z =>
    (current B j i z - limitField B j i z) / i.h) (fun j => (near_component B j).approx)
  obtain ⟨D,hd,d⟩ := common_bound (A := fun jk : Fin 4 × Fin 4 =>
    fun i => cd jk.2 (current B jk.1 i)) (fun jk => (cd_cont _ (near_component B jk.1).control).val)
  obtain ⟨M,hm,m⟩ := common_bound (A := fun jkl : Fin 4 × Fin 4 × Fin 4 =>
    fun i z => i.h * cd jkl.2.2 (cd jkl.2.1 (current B jkl.1 i)) z)
    (fun jkl => cd_scaled _ (cd_cont _ (near_component B jkl.1).control))
  refine ⟨C+D+M,by positivity,fun i p hp j => ?_⟩
  have hz : uv p ∈ square B := ⟨slab_u hp,slab_v hp⟩
  have hh := i.ah.1
  have hf := (near_component B j).control
  change |current B j i (uv p) - limitField B j i (uv p)| ≤ _ ∧
    (∀ k, |dCoord k (fun p => current B j i (uv p)) p| ≤ _) ∧
    ∀ k l, |dCoord l (dCoord k (fun p => current B j i (uv p))) p| ≤ _
  refine ⟨?_,?_,?_⟩
  · have h := c j i _ hz
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hh.le)
  · intro k
    rw [cd_eq k (hf.smooth i)]
    exact (d (j,k) i _ hz).trans (by linarith)
  · intro k l
    rw [cd_eq k (hf.smooth i), cd_eq l ((cd_cont k hf).smooth i), le_div_iff₀ hh, mul_comm]
    have H := m (j,k,l) i _ hz
    rw [abs_mul, abs_of_pos hh] at H
    exact H.trans (by linarith)

theorem bounds_transfer {g g' g₀ : MetricData} {C : ℝ}
    (he : ∀ p ∈ slab B, g =ᶠ[𝓝 p] g') (hb : MetricBounds B h C g' g₀) :
    MetricBounds B h C g g₀ := by
  intro p hp i
  have H : (fun x => g x i) =ᶠ[𝓝 p] (fun x => g' x i) :=
    (he p hp).mono fun _ hx => congrFun hx i
  have D (j : Fin 4) : dCoord j (fun x => g x i) =ᶠ[𝓝 p] dCoord j (fun x => g' x i) :=
    H.eventuallyEq_nhds.mono fun _ hx => dCoord_congr hx j
  simp only [(he p hp).self_of_nhds,dCoord_congr H,dCoord_congr (D _)]
  exact hb p hp i

/-! ## Global paths and derivatives with respect to initial conditions

A weighted contraction constructs the paths. To identify a variation, compare a
neighboring trajectory to the path plus a multiple of the proposed variation. -/

section Evolution
open scoped NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem path_estimate {F : ℝ → E} (hl : 0 < L) (hd : 0 ≤ D)
    (h : ∀ t, ‖F t‖ ≤ D * weight 0 L t) (x : ℝ) :
    ‖∫ t in (0:ℝ)..x, F t‖ ≤ D/L * weight 0 L x := by
  have hc : Continuous (fun t => D * weight 0 L t) := by unfold weight; fun_prop
  apply (norm_integral_le_abs_of_norm_le (Filter.Eventually.of_forall h)
    (hc.intervalIntegrable ..)).trans
  exact weighted_integral hl hd fun t _ => le_of_eq (abs_of_nonneg
    (mul_nonneg hd (weight_pos ..).le))

def pathLift (L : ℝ) (w : BoundedContinuousFunction ℝ E) (t : ℝ) := weight 0 L t • w t

def pathMap (L : ℝ) (F : ℝ → E → E) (a : E) (w : BoundedContinuousFunction ℝ E) (x : ℝ) :=
  (weight 0 L x)⁻¹ • (a + ∫ t in (0:ℝ)..x, F t (pathLift L w t))

theorem ode_global {F : ℝ → E → E} {K : ℝ≥0}
    (hc : Continuous (Function.uncurry F)) (hlip : ∀ t, LipschitzWith K (F t))
    (hD : 0 ≤ D) (hb : ∀ t, ‖F t 0‖ ≤ D) (a : E) :
    ∃ γ : ℝ → E, γ 0 = a ∧ ∀ t, HasDerivAt γ (F t (γ t)) t := by
  let L : ℝ := 2*((K:ℝ)+1)
  have hl : 0 < L := by unfold L; positivity
  have hw : Continuous (weight 0 L) := by unfold weight; fun_prop
  have ht (t : ℝ) : 1 ≤ weight 0 L t := Real.one_le_cosh _
  have cf (w : BoundedContinuousFunction ℝ E) : Continuous (fun t => F t (pathLift L w t)) :=
    hc.comp (continuous_id.prodMk (hw.smul w.continuous))
  have hd (w : BoundedContinuousFunction ℝ E) (t : ℝ) :
      HasDerivAt (fun x => a + ∫ s in (0:ℝ)..x, F s (pathLift L w s)) (F t (pathLift L w t)) t :=
    (integral_hasDerivAt_right ((cf w).intervalIntegrable _ _)
      (cf w).aestronglyMeasurable.stronglyMeasurableAtFilter (cf w).continuousAt).const_add _
  have hp (w : BoundedContinuousFunction ℝ E) : Continuous (pathMap L F a w) :=
    (hw.inv₀ (fun _ => (weight_pos ..).ne')).smul
      (continuous_iff_continuousAt.mpr fun t => (hd w t).continuousAt)
  have hdist (w w' : BoundedContinuousFunction ℝ E) (t : ℝ) :
      dist (pathMap L F a w t) (pathMap L F a w' t) ≤ 1/2 * dist w w' := by
    have h (s : ℝ) : ‖F s (pathLift L w s) - F s (pathLift L w' s)‖ ≤
        (K:ℝ)*dist w w' * weight 0 L s := by
      rw [← dist_eq_norm]
      apply ((hlip s).dist_le_mul ..).trans
      rw [pathLift,pathLift,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,
        abs_of_pos (weight_pos ..), ← dist_eq_norm, mul_comm _ (weight 0 L s),
        mul_left_comm (weight 0 L s)]
      have := weight_pos 0 L s
      gcongr
      exact BoundedContinuousFunction.dist_coe_le_dist _
    have H := path_estimate hl (by positivity) h t
    unfold pathMap
    rw [dist_eq_norm,← smul_sub,add_sub_add_left_eq_sub,← integral_sub
      ((cf w).intervalIntegrable ..) ((cf w').intervalIntegrable ..),norm_smul,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (weight_pos ..)),inv_mul_le_iff₀ (weight_pos ..)]
    apply H.trans
    rw [mul_comm (weight 0 L t)]
    apply mul_le_mul_of_nonneg_right _ (weight_pos ..).le
    rw [div_le_iff₀ hl]
    unfold L
    nlinarith [dist_nonneg (x := w) (y := w')]
  have hzero (t : ℝ) : ‖pathMap L F a 0 t‖ ≤ ‖a‖ + D/L := by
    have h (s : ℝ) : ‖F s (pathLift L 0 s)‖ ≤ D * weight 0 L s := by
      simpa [pathLift] using (hb s).trans (le_mul_of_one_le_right hD (ht s))
    rw [pathMap,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (weight_pos ..)),
      inv_mul_le_iff₀ (weight_pos ..)]
    apply (norm_add_le ..).trans
    rw [mul_add,mul_comm _ (D/L)]
    exact add_le_add (le_mul_of_one_le_left (norm_nonneg _) (ht t)) (path_estimate hl hD h t)
  have bd (w : BoundedContinuousFunction ℝ E) (t : ℝ) : ‖pathMap L F a w t‖ ≤ 1/2 * ‖w‖ + (‖a‖+D/L) := by
    rw [← dist_zero_right]
    apply (dist_triangle _ (pathMap L F a 0 t) _).trans
    simpa using add_le_add (hdist w 0 t) (hzero t)
  let T (w : BoundedContinuousFunction ℝ E) : BoundedContinuousFunction ℝ E :=
    BoundedContinuousFunction.ofNormedAddCommGroup _ (hp w) _ (bd w)
  have hT : ContractingWith (1/2) T := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun w w' => ?_⟩
    apply (BoundedContinuousFunction.dist_le (by positivity)).mpr
    intro t
    simpa [T] using hdist w w' t
  let w := ContractingWith.fixedPoint T hT
  have H : T w = w := hT.fixedPoint_isFixedPt
  have he : pathLift L w = fun x => a + ∫ s in (0:ℝ)..x, F s (pathLift L w s) := by
    ext t
    have e : pathMap L F a w t = w t := congrArg (fun g : BoundedContinuousFunction ℝ E => g t) H
    rw [pathLift,← e,pathMap,smul_inv_smul₀ (weight_pos ..).ne']
  exact ⟨pathLift L w, by rw [he]; simp, fun t => (hd w t).congr_of_eventuallyEq
    (Eventually.of_forall (congrFun he))⟩

omit [CompleteSpace E] in
theorem flow_linearization {A : E → E} (hA : ContDiff ℝ ∞ A) {γ Y : ℝ → E}
    (hc : Continuous γ) (hy : Continuous Y) {c : ℝ} (hc' : 0 < c) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ t ∈ Icc (0:ℝ) 2,
      dist (A (γ t) + r • (fderiv ℝ A (γ t) (Y t))) (A (γ t + r • Y t)) ≤ c * ‖r‖ := by
  let D (t r : ℝ) := fderiv ℝ A (γ t + r • Y t) (Y t) - fderiv ℝ A (γ t) (Y t)
  have hd : Continuous (Function.uncurry D) :=
    (((hA.continuous_fderiv (by simp)).comp
      ((hc.comp continuous_fst).add (continuous_snd.smul (hy.comp continuous_fst)))).clm_apply
        (hy.comp continuous_fst)).sub
      (((hA.continuous_fderiv (by simp)).comp (hc.comp continuous_fst)).clm_apply
        (hy.comp continuous_fst))
  obtain ⟨U,V,_,hv,hu,h0,he⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0:ℝ)) (b := 2)) (isCompact_singleton (x := (0:ℝ)))
    (isOpen_lt hd.norm (continuous_const (y := c))) (by
      rintro ⟨t,r⟩ ⟨_,hr⟩
      change r = 0 at hr
      simp [Function.uncurry,D,hr,hc'])
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (h0 (mem_singleton 0)))
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with r hr
  intro t ht
  let T (s : ℝ) := A (γ t + s • Y t) - s • fderiv ℝ A (γ t) (Y t)
  have H (s) : HasDerivAt T (D t s) s := by
    have h (v : E) : HasDerivAt (fun x : ℝ => x • v) v s := by
      simpa using (hasDerivAt_id' s).smul_const v
    exact ((hA.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _
      ((h (Y t)).const_add (γ t))).sub (h _)
  have H' := (convex_ball (0:ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (H s).hasDerivWithinAt)
    (fun s hs => le_of_lt (show ‖D t s‖ < c from he (a := (t,s)) ⟨hu ht,hsub hs⟩))
    hr (Metric.mem_ball_self hδ)
  simp only [T,zero_smul,add_zero,sub_zero,zero_sub,norm_neg,sub_sub_eq_add_sub] at H'
  rw [dist_eq_norm,add_comm (A _)]
  convert H' using 2
  abel

omit [CompleteSpace E] in
theorem flow_derivative [ProperSpace E] {A : E → E} (hA : ContDiff ℝ ∞ A)
    {γ : ℝ → ℝ → E} {Y : ℝ → E} {a R z : ℝ}
    (hc : Continuous (γ a)) (hy : Continuous Y)
    (he : ∀ᶠ r : ℝ in 𝓝 0, γ (a+r) 0 = γ a 0 + r • Y 0 ∧
      ∀ t ∈ Icc (0:ℝ) 2, HasDerivAt (γ (a+r)) (A (γ (a+r) t)) t ∧ ‖γ (a+r) t‖ ≤ R)
    (hd : ∀ t ∈ Icc (0:ℝ) 2, HasDerivAt Y (fderiv ℝ A (γ a t) (Y t)) t)
    (hz : z ∈ Icc (0:ℝ) 2) : HasDerivAt (fun b => γ b z) (Y z) a := by
  have ha := he.self_of_nhds.2
  rw [add_zero] at ha
  obtain ⟨M,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) 2) hy.continuousOn
  have hm0 := (norm_nonneg _).trans (hm _ hz)
  let S := Metric.closedBall (0:E) (R+M)
  obtain ⟨K,hK⟩ := hA.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0:E) (R+M)) (isCompact_closedBall ..)
  rw [hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro c hcp
  let C := gronwallBound 0 K 1 z
  let d := c / (|C|+1)
  have hdp : 0 < d := by unfold d; positivity
  filter_upwards [he,flow_linearization hA hc hy hdp,Metric.ball_mem_nhds (0:ℝ) zero_lt_one]
    with r hr hlin hr1
  let W (t : ℝ) := γ a t + r • Y t
  have hw (t : ℝ) (ht : t ∈ Icc (0:ℝ) 2) :
      HasDerivAt W (A (γ a t) + r • fderiv ℝ A (γ a t) (Y t)) t :=
    (ha t ht).1.add ((hd t ht).const_smul r)
  have hws (t : ℝ) (ht : t ∈ Ico (0:ℝ) 2) : W t ∈ S := by
    rw [show S = Metric.closedBall 0 (R+M) from rfl,Metric.mem_closedBall,dist_zero_right]
    apply (norm_add_le ..).trans
    rw [norm_smul]
    have hr' : ‖r‖ ≤ 1 := by simpa using (Metric.mem_ball.mp hr1).le
    have ht' := Ico_subset_Icc_self ht
    exact add_le_add (ha t ht').2
      ((mul_le_of_le_one_left (norm_nonneg _) hr').trans (hm t ht'))
  have hg := dist_le_of_approx_trajectories_ODE_of_mem (v := fun _ => A) (s := fun _ => S)
    (a := (0:ℝ)) (b := 2)
    (fun _ _ => hK) (HasDerivAt.continuousOn fun t ht => (hr.2 t ht).1)
    (fun t ht => (hr.2 t (Ico_subset_Icc_self ht)).1.hasDerivWithinAt)
    (εf := 0) (fun _ _ => le_of_eq (dist_self _))
    (fun t ht => by
      change dist _ (0:E) ≤ R + M
      rw [dist_zero_right]
      exact (hr.2 t (Ico_subset_Icc_self ht)).2.trans (le_add_of_nonneg_right hm0))
    (HasDerivAt.continuousOn hw)
    (fun t ht => (hw t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => hlin t (Ico_subset_Icc_self ht)) hws
    (δ := 0) (by rw [hr.1]; exact le_of_eq (dist_self _)) z hz
  rw [dist_eq_norm,show W z = γ a z + r • Y z from rfl, ← sub_sub,
    zero_add,sub_zero] at hg
  apply hg.trans
  rw [show gronwallBound 0 K (d * ‖r‖) z = d * ‖r‖ * C by
    unfold C gronwallBound; split <;> ring]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (show C ≤ |C|+1 by linarith [le_abs_self C]) hdp.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))) (norm_nonneg _)

end Evolution

/-! ## Ray equation in the two null coordinates and the logarithms of their speeds -/

def timeSet := Icc (0:ℝ) 2

def bottomState (B : ℝ) : Point := ![edge B, edge B, -B-1/16, -B-1/16]
def topState (B : ℝ) : Point := ![4*Real.exp B,4*Real.exp B,B+1/16,B+1/16]
def tube (B : ℝ) := Icc (bottomState B) (topState B)

def clip (B : ℝ) (p : Point) : Point := fun j =>
  max (bottomState B j) (min (topState B j) (p j))

theorem clip_mem (hB : 0 < B) (p : Point) : clip B p ∈ tube B := by
  have he := domain_lt B
  have H : bottomState B ≤ topState B := by
    intro i
    fin_cases i <;> simp [bottomState,topState] <;> linarith
  exact ⟨fun _ => le_max_left .., fun j => max_le (H j) (min_le_left ..)⟩

theorem clip_eq (hp : p ∈ tube B) : clip B p = p := by
  ext j
  rw [clip,min_eq_right (hp.2 j),max_eq_right (hp.1 j)]

theorem clip_lip (B : ℝ) : LipschitzWith 1 (clip B) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro j
  have H := (LipschitzWith.const (bottomState B j)).max
    ((LipschitzWith.const (topState B j)).min (LipschitzWith.id (α := ℝ)))
  simpa [clip] using (H.dist_le_mul (p j) (q j)).trans
    (mul_le_mul_of_nonneg_left (dist_le_pi_dist p q j) (by positivity))

def seed (a : ℝ) : Point := ![0,0,a,-a]

def engine (Q : Profile) (p : Point) : Point :=
  ![Real.exp (p 2), Real.exp (p 3), -2*du Q (uv p)*Real.exp (p 2), -2*dv Q (uv p)*Real.exp (p 3)]

variable {Q : Profile} {a b z : ℝ} {γ : ℝ → Point}

theorem engine_smooth (hq : ContDiff ℝ ∞ Q) : ContDiff ℝ ∞ (engine Q) := by
  have h₁ : ContDiff ℝ ∞ (fun p => du Q (uv p)) := (du_smooth hq).comp uv_smooth
  have h₂ : ContDiff ℝ ∞ (fun p => dv Q (uv p)) := (dv_smooth hq).comp uv_smooth
  apply contDiff_pi.mpr
  intro j
  fin_cases j <;> simp [engine]
  · fun_prop
  · fun_prop
  · exact ((contDiff_const.mul h₁).mul (show ContDiff ℝ ∞ (fun p : Point => Real.exp (p 2)) by fun_prop)).neg
  · exact ((contDiff_const.mul h₂).mul (show ContDiff ℝ ∞ (fun p : Point => Real.exp (p 3)) by fun_prop)).neg

def Gentle (B : ℝ) (Q : Profile) : Prop :=
  ∀ z ∈ square B, |du Q z| * Real.exp B ≤ 1/256 ∧ |dv Q z| * Real.exp B ≤ 1/256

theorem speed_bound {r : ℝ} (hr : |r-a| ≤ 1/16) :
    9/10 * Real.exp a ≤ Real.exp r ∧ Real.exp r ≤ 11/10 * Real.exp a := by
  rw [show r = r-a+a by ring, Real.exp_add]
  obtain ⟨hl,hu⟩ := abs_le.mp hr
  have he := Real.exp_bound_div_one_sub_of_interval
    (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num)
  exact ⟨mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (r-a)]) (Real.exp_pos _).le,
    mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hu).trans (by linarith)) (Real.exp_pos _).le⟩

theorem engine_bounds (hg : Gentle B Q) (hp : p ∈ tube B) :
    (engine Q p 0 ∈ Icc (0:ℝ) (2 * Real.exp B) ∧
     engine Q p 1 ∈ Icc (0:ℝ) (2 * Real.exp B)) ∧
     |engine Q p 2| ≤ 1/32 ∧ |engine Q p 3| ≤ 1/32 := by
  have hm : uv p ∈ square B := ⟨⟨hp.1 0,hp.2 0⟩,⟨hp.1 1,hp.2 1⟩⟩
  have H (s : ℝ) (hs : s ≤ B+1/16) : Real.exp s ≤ 2*Real.exp B := by
    have ha := (speed_bound (a := B) (r := B+1/16) (by norm_num)).2
    linarith [Real.exp_le_exp.mpr hs,Real.exp_pos B]
  have hu := H (p 2) (hp.2 2)
  have hv := H (p 3) (hp.2 3)
  have K (x s : ℝ) (hx : |x| * Real.exp B ≤ 1/256) (h : Real.exp s ≤ 2*Real.exp B) :
      |-2*x*Real.exp s| ≤ 1/32 := by
    rw [abs_mul,abs_mul,abs_of_pos (Real.exp_pos _),abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [mul_le_mul_of_nonneg_left h (abs_nonneg x)]
  exact ⟨⟨⟨(Real.exp_pos _).le,hu⟩,⟨(Real.exp_pos _).le,hv⟩⟩,
    K _ _ (hg _ hm).1 hu,K _ _ (hg _ hm).2 hv⟩

theorem time_growth {F H : ℝ → ℝ} {l r : ℝ}
    (hd : ∀ s ∈ timeSet, HasDerivAt F (H s) s)
    (hb : ∀ s ∈ timeSet, H s ∈ Icc l r) (hz : z ∈ timeSet) :
    l*z ≤ F z - F 0 ∧ F z - F 0 ≤ r*z := by
  have hc := HasDerivAt.continuousOn hd
  have hf : DifferentiableOn ℝ F (interior timeSet) :=
    fun s hs => (hd _ (interior_subset hs)).differentiableAt.differentiableWithinAt
  have h0 : (0:ℝ) ∈ timeSet := ⟨le_rfl,by norm_num⟩
  have h (s) (hs : s ∈ interior timeSet) : deriv F s ∈ Icc l r := by
    rw [(hd _ (interior_subset hs)).deriv]; exact hb _ (interior_subset hs)
  constructor
  · simpa using (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv hc hf
      (fun s hs => (h s hs).1) 0 h0 z hz hz.1
  · simpa using (convex_Icc _ _).image_sub_le_mul_sub_of_deriv_le hc hf
      (fun s hs => (h s hs).2) 0 h0 z hz hz.1

structure Trajectory (B : ℝ) (Q : Profile) (a : ℝ) (γ : ℝ → Point) : Prop where
  cont : Continuous γ
  init : γ 0 = seed a
  mem : ∀ s ∈ timeSet, γ s ∈ tube B
  ode : ∀ s ∈ timeSet, HasDerivAt γ (engine Q (γ s)) s

theorem engine_exists (hB : 0 < B) (hq : ContDiff ℝ ∞ Q) (hg : Gentle B Q)
    (ha : |a| < B) : ∃ γ, Trajectory B Q a γ := by
  obtain ⟨K,hK⟩ := (engine_smooth hq).contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_Icc (bottomState B) (topState B)) isCompact_Icc
  let A := engine Q ∘ clip B
  have hl : LipschitzWith K A := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    apply (hK.dist_le_mul _ (clip_mem hB p) _ (clip_mem hB q)).trans
    exact mul_le_mul_of_nonneg_left (by simpa using (clip_lip B).dist_le_mul p q) (by positivity)
  obtain ⟨γ,h0,hd⟩ := ode_global (F := fun _ => A) (hl.continuous.comp continuous_snd)
    (fun _ => hl) (norm_nonneg (A 0)) (fun _ => le_rfl) (seed a)
  have mem (s) (hs : s ∈ timeSet) : γ s ∈ tube B := by
    have H (t : ℝ) := engine_bounds hg (clip_mem hB (γ t))
    have D (j : Fin 4) (t : ℝ) (_ : t ∈ timeSet) :=
      hasDerivAt_pi.mp (hd t) j
    have h₁ := time_growth (D 0) (fun t _ => (H t).1.1) hs
    have h₂ := time_growth (D 1) (fun t _ => (H t).1.2) hs
    have h₃ := time_growth (D 2) (fun t _ => abs_le.mp (H t).2.1) hs
    have h₄ := time_growth (D 3) (fun t _ => abs_le.mp (H t).2.2) hs
    simp [h0,seed] at h₁ h₂ h₃ h₄
    have hu := mul_le_mul_of_nonneg_left hs.2 (Real.exp_pos B).le
    obtain ⟨h₅,h₆⟩ := abs_lt.mp ha
    constructor <;> intro j <;> fin_cases j <;> simp [bottomState,topState] <;>
      linarith [hs.2,edge_neg B]
  refine ⟨γ,continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt,h0,mem,?_⟩
  intro s hs
  simpa [A,clip_eq (mem s hs)] using hd s

theorem profile_path {X Y : ℝ → ℝ} {X' Y' : ℝ} (hf : ContDiff ℝ ∞ f)
    (hx : HasDerivAt X X' z) (hy : HasDerivAt Y Y' z) :
    HasDerivAt (fun t => f (X t,Y t))
      (du f (X z,Y z) * X' + dv f (X z,Y z) * Y') z := by
  have h := (hf.differentiable (by simp) (X z,Y z))
  have d := grad_fderiv h
  rw [d.left,d.right]
  have e := h.hasFDerivAt.comp_hasDerivAt z (hx.prodMk hy)
  rw [show (X',Y') = X' • ((1,0) : ℝ × ℝ) + Y' • ((0,1) : ℝ × ℝ) by
    ext <;> simp, map_add, map_smul, map_smul,smul_eq_mul,smul_eq_mul,mul_comm X',mul_comm Y'] at e
  exact e

def speedU (p : Point) := Real.exp (p 2)
def speedV (p : Point) := Real.exp (p 3)

theorem Trajectory.dx (hg : Trajectory B Q a γ) (hz : z ∈ timeSet) :
    HasDerivAt (fun t => γ t 0) (speedU (γ z)) z ∧
    HasDerivAt (fun t => γ t 1) (speedV (γ z)) z ∧
    HasDerivAt (fun t => γ t 2) (-2*du Q (uv (γ z))*speedU (γ z)) z ∧
    HasDerivAt (fun t => γ t 3) (-2*dv Q (uv (γ z))*speedV (γ z)) z :=
  let h := hasDerivAt_pi.mp (hg.ode z hz)
  ⟨h 0,h 1,h 2,h 3⟩

theorem Trajectory.in_square (hg : Trajectory B Q a γ) (hz : z ∈ timeSet) :
    uv (γ z) ∈ square B :=
  ⟨⟨(hg.mem z hz).1 0,(hg.mem z hz).2 0⟩,⟨(hg.mem z hz).1 1,(hg.mem z hz).2 1⟩⟩

theorem Trajectory.along (hg : Trajectory B Q a γ) (hz : z ∈ timeSet) (hf : ContDiff ℝ ∞ f) :
    HasDerivAt (fun t => f (uv (γ t)))
      (du f (uv (γ z))*speedU (γ z)+dv f (uv (γ z))*speedV (γ z)) z :=
  profile_path hf (hg.dx hz).1 (hg.dx hz).2.1

theorem zero_time {F : ℝ → ℝ} (h0 : F 0 = 0)
    (hd : ∀ s ∈ timeSet, HasDerivAt F 0 s) (hz : z ∈ timeSet) : F z = 0 := by
  have H := time_growth (H := fun _ => 0) hd (l := 0) (r := 0)
    (fun _ _ => ⟨le_rfl,le_rfl⟩) hz
  linarith

theorem Trajectory.null (hg : Trajectory B Q a γ) (hq : ContDiff ℝ ∞ Q) (h0 : Q (0,0) = 0)
    (hz : z ∈ timeSet) : speedU (γ z) * speedV (γ z) = Real.exp (-2*Q (uv (γ z))) := by
  have H : γ z 2 + γ z 3 + 2 * Q (uv (γ z)) = 0 := by
    apply zero_time (F := fun s => γ s 2 + γ s 3 + 2 * Q (uv (γ s))) _ _ hz
    · simp [hg.init,seed,uv,h0]
    · intro s hs
      obtain ⟨_,_,hu,hv⟩ := hg.dx hs
      convert (hu.add hv).add ((hg.along hs hq).const_mul 2) using 1
      ring
  rw [speedU,speedV,← Real.exp_add,show γ z 2 + γ z 3 = -2*Q (uv (γ z)) by linarith]

/-! ## Scalar beam equation and the angular derivative

The variation is built from J and its time derivative K. In the linearized system
the pure second derivatives cancel, leaving only the mixed derivative in tidal. -/

def tidal (Q : Profile) (p : Point) :=
  4 * speedU p * speedV p * du (dv Q) (uv p)

structure Beam (Q : Profile) (γ : ℝ → Point) (J K : ℝ → ℝ) : Prop where
  cj : Continuous J
  ck : Continuous K
  j0 : J 0 = 0
  k0 : K 0 = 1
  dj : ∀ z ∈ timeSet, HasDerivAt J (K z) z
  dk : ∀ z ∈ timeSet, HasDerivAt K (tidal Q (γ z)*J z) z

variable {J K : ℝ → ℝ}

theorem beam_exists (hg : Trajectory B Q a γ) (hq : ContDiff ℝ ∞ Q)
    (hb : ∀ z ∈ timeSet, |tidal Q (γ z)| ≤ 1/100) : ∃ J K, Beam Q γ J K := by
  let A (z : ℝ) := tidal Q (γ (max 0 (min z 2)))
  have ha : Continuous A := by
    have h := (du_smooth (dv_smooth hq)).continuous
    have hc := hg.cont
    unfold A tidal speedU speedV
    have hγ : Continuous (fun z : ℝ => γ (max 0 (min z 2))) := hc.comp (continuous_const.max (continuous_id.min continuous_const))
    exact (((continuous_const.mul ((continuous_apply 2).comp hγ).rexp).mul
      ((continuous_apply 3).comp hγ).rexp).mul (h.comp (uv_smooth.continuous.comp hγ)))
  have hm (s) : |A s| ≤ 1 := (hb _ (show max 0 (min s 2) ∈ timeSet from
    ⟨le_max_left ..,max_le (by norm_num) (min_le_right ..)⟩)).trans (by norm_num)
  let F (s : ℝ) (p : Fin 2 → ℝ) := ![p 1,A s*p 0]
  have hc : Continuous (Function.uncurry F) := by
    apply continuous_pi
    intro j
    fin_cases j <;> simp [Function.uncurry,F] <;> fun_prop
  have hl (s) : LipschitzWith 1 (F s) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    simp only [NNReal.coe_one,one_mul]
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro j
    fin_cases j
    · exact dist_le_pi_dist p q 1
    · change dist (A s*p 0) (A s*q 0) ≤ _
      rw [Real.dist_eq,← mul_sub,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hm s)).trans (by
        rw [← Real.dist_eq]; exact dist_le_pi_dist p q 0)
  obtain ⟨W,hw,hd⟩ := ode_global hc hl le_rfl (fun _ => by
    rw [show F _ 0 = 0 by ext j; fin_cases j <;> simp [F],norm_zero]) ![0,1]
  refine ⟨fun z => W z 0,fun z => W z 1,?_,?_,by rw [hw]; rfl,by rw [hw]; rfl,
    fun z _ => hasDerivAt_pi.mp (hd z) 0,?_⟩
  · exact continuous_iff_continuousAt.mpr fun s => (hasDerivAt_pi.mp (hd s) 0).continuousAt
  · exact continuous_iff_continuousAt.mpr fun s => (hasDerivAt_pi.mp (hd s) 1).continuousAt
  · intro s hs
    have he : A s = tidal Q (γ s) := by unfold A; rw [min_eq_left hs.2,max_eq_right hs.1]
    rw [← he]
    exact hasDerivAt_pi.mp (hd s) 1

theorem time_error {F H : ℝ → ℝ} (hd : ∀ s ∈ timeSet, HasDerivAt F (H s) s)
    (hb : ∀ s ∈ timeSet, |H s| ≤ D) (hz : z ∈ timeSet) :
    |F z - F 0| ≤ D*z := by
  have h := time_growth hd (fun s hs => abs_le.mp (hb s hs)) hz
  exact abs_le.mpr ⟨by linarith,h.2⟩

theorem Beam.bounds (hj : Beam Q γ J K)
    (hb : ∀ z ∈ timeSet, |tidal Q (γ z)| ≤ 1/100) (hz : z ∈ timeSet) :
    |J z| ≤ 3 ∧ |K z-1| ≤ 1/10 ∧ 9/10*z ≤ J z ∧ J z ≤ 11/10*z := by
  have hc : IsCompact timeSet := isCompact_Icc
  obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn ⟨_,hz⟩ hj.cj.abs.continuousOn
  have h (t) (ht : t ∈ timeSet) : |K t - 1| ≤ 1/100 * |J x| * 2 := by
    have H := time_error hj.dk (D := 1/100 * |J x|) (fun y hy => by
      rw [abs_mul]
      exact mul_le_mul (hb y hy) (hm hy) (abs_nonneg _) (by norm_num)) ht
    rw [hj.k0] at H
    exact H.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  have he (t) (ht : t ∈ timeSet) : |K t| ≤ 1/100 * |J x| * 2 + 1 := by
    linarith [abs_sub_abs_le_abs_sub (K t) 1,h t ht,abs_one (α := ℝ)]
  have hJ := time_error hj.dj he hx
  rw [hj.j0,sub_zero] at hJ
  have hj' : |J x| ≤ 3 := by
    linarith [hJ.trans (mul_le_mul_of_nonneg_left hx.2 (by positivity))]
  have hk (t) (ht : t ∈ timeSet) : |K t-1| ≤ 1/10 := by linarith [h t ht]
  have H := time_growth hj.dj (l := 9/10) (r := 11/10) (fun t ht => by
    constructor <;> linarith [(abs_le.mp (hk t ht)).1,(abs_le.mp (hk t ht)).2]) hz
  rw [hj.j0, sub_zero] at H
  exact ⟨(show |J z| ≤ |J x| from hm hz).trans hj',hk z hz,H⟩

def variation (Q : Profile) (p : Point) (j k : ℝ) : Point :=
  ![speedU p*j,-(speedV p*j),k+engine Q p 2*j,-(k+engine Q p 3*j)]

def linear (Q : Profile) (p y : Point) : Point :=
  ![speedU p*y 2,speedV p*y 3,
    -2*((du (du Q) (uv p)*y 0 + du (dv Q) (uv p)*y 1)*speedU p +
      du Q (uv p)*(speedU p*y 2)),
    -2*((du (dv Q) (uv p)*y 0 + dv (dv Q) (uv p)*y 1)*speedV p +
      dv Q (uv p)*(speedV p*y 3))]

theorem engine_deriv (hq : ContDiff ℝ ∞ Q) (p y : Point) :
    fderiv ℝ (engine Q) p y = linear Q p y := by
  let R (r : ℝ) := p + r • y
  have hr : R 0 = p := by simp [R]
  have hd : HasDerivAt R y 0 := by
    simpa [R] using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add p
  have H := ((engine_smooth hq).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hd
  rw [hr] at H
  apply H.unique
  have D := hasDerivAt_pi.mp hd
  have U := profile_path (du_smooth hq) (D 0) (D 1)
  have V := profile_path (dv_smooth hq) (D 0) (D 1)
  have X := (D 2).exp
  have Y := (D 3).exp
  rw [hr,(hess_smooth hq.contDiffAt (t := (p 0,p 1))).fst.right] at U
  rw [hr] at V X Y
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · exact X
  · exact Y
  · change HasDerivAt (fun t => -2 * du Q (uv (R t)) * Real.exp (R t 2)) _ _
    simp_rw [mul_assoc]
    have A := (U.mul X).const_mul (-2)
    rw [hr] at A
    exact A
  · change HasDerivAt (fun t => -2 * dv Q (uv (R t)) * Real.exp (R t 3)) _ _
    simp_rw [mul_assoc]
    have A := (V.mul Y).const_mul (-2)
    rw [hr] at A
    exact A

theorem Beam.variation_ode (hj : Beam Q γ J K) (hg : Trajectory B Q a γ)
    (hq : ContDiff ℝ ∞ Q) (hz : z ∈ timeSet) :
    HasDerivAt (fun s => variation Q (γ s) (J s) (K s))
      (fderiv ℝ (engine Q) (γ z) (variation Q (γ z) (J z) (K z))) z := by
  rw [engine_deriv hq]
  have U := hg.along hz (du_smooth hq)
  have V := hg.along hz (dv_smooth hq)
  rw [(hess_smooth (t := uv (γ z)) hq.contDiffAt).fst.right] at U
  obtain ⟨_,_,hl,hr⟩ := hg.dx hz
  have X := hl.exp
  have Y := hr.exp
  have dJ := hj.dj z hz
  have dK := hj.dk z hz
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · convert X.mul dJ using 1
    · rfl
    · simp [linear,variation,engine,speedU]
      ring
  · convert (Y.mul dJ).neg using 1
    · rfl
    · simp [linear,variation,engine,speedV]
      ring
  · convert dK.add ((((U.const_mul (-2)).mul X)).mul dJ) using 1
    · rfl
    · simp [linear,variation,engine,tidal,speedU,speedV]
      ring
  · convert (dK.add ((((V.const_mul (-2)).mul Y)).mul dJ)).neg using 1
    · rfl
    · simp [linear,variation,engine,tidal,speedU,speedV]
      ring

theorem variation_cont (hj : Beam Q γ J K) (hg : Trajectory B Q a γ) (hq : ContDiff ℝ ∞ Q) :
    Continuous (fun s => variation Q (γ s) (J s) (K s)) := by
  have h := (engine_smooth hq).continuous.comp hg.cont
  apply continuous_pi
  intro j
  fin_cases j
  · exact (((continuous_apply 2).comp hg.cont).rexp.mul hj.cj)
  · exact (((continuous_apply 3).comp hg.cont).rexp.mul hj.cj).neg
  · exact hj.ck.add (((continuous_apply 2).comp h).mul hj.cj)
  · exact (hj.ck.add (((continuous_apply 3).comp h).mul hj.cj)).neg

theorem angle_derivative {Γ : ℝ → ℝ → Point}
    (hΓ : ∀ x, |x| < B → Trajectory B Q x (Γ x)) (ha : |a| < B)
    (hj : Beam Q (Γ a) J K) (hq : ContDiff ℝ ∞ Q) (hz : z ∈ timeSet) :
    HasDerivAt (fun x => Γ x z) (variation Q (Γ a z) (J z) (K z)) a := by
  obtain ⟨R,hR⟩ := (show IsCompact (tube B) from isCompact_Icc).exists_bound_of_continuousOn
    (continuous_id.continuousOn)
  refine flow_derivative (γ := Γ) (Y := fun s => variation Q (Γ a s) (J s) (K s))
    (R := R) (engine_smooth hq) (hΓ a ha).cont
    (variation_cont hj (hΓ a ha) hq) ?_ (fun _ ht => hj.variation_ode (hΓ a ha) hq ht) hz
  have hc : Continuous (fun r : ℝ => |a+r|) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
    (show |a+0| < B by simpa using ha))] with r hr
  have H := hΓ (a+r) hr
  refine ⟨?_,fun t ht => ⟨H.ode t ht,hR _ (H.mem t ht)⟩⟩
  rw [H.init,(hΓ a ha).init,hj.j0,hj.k0]
  ext j
  fin_cases j <;> simp [seed,variation]; ring

/-! ## Reconstruction of affine position, velocity and clock -/

def optical (P G : Profile) : Profile := fun t => G t + 2*P t

theorem optical_smooth (hp : ContDiff ℝ ∞ P) (hg : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (optical P G) := hg.add (contDiff_const.mul hp)

theorem optical_grad (hp : ContDiff ℝ ∞ P) (hg : ContDiff ℝ ∞ G) (t : ℝ × ℝ) :
    Grad (optical P G) t (du G t + 2*du P t) (dv G t + 2*dv P t) :=
  (grad_smooth hg.contDiffAt).add ((grad_smooth hp.contDiffAt).scale 2)

def rayPoint (σ b z : ℝ) (p : Point) : Point := ![p 0,p 1,b,σ*z]
def tangent (σ : ℝ) (p : Point) : Point := ![speedU p,speedV p,0,σ]
def boost (P : Profile) (a b : ℝ) (p : Point) := Real.exp (2*P (uv p)) / frequency a b

def rayFan (Γ : ℝ → ℝ → Point) (P : Profile) : Fan where
  pos := fun σ a b z => rayPoint σ b z (Γ a z)
  vel := fun σ a b z => boost P a b (Γ a z) • tangent σ (Γ a z)
  clock := fun _ a b z => ∫ t in (0:ℝ)..z, (boost P a b (Γ a t))⁻¹

variable {σ : ℝ} {Γ : ℝ → ℝ → Point}

theorem boost_pos (P : Profile) (a b : ℝ) (p : Point) : 0 < boost P a b p :=
  div_pos (Real.exp_pos _) (freq_pos _ _)

theorem boost_inv (P : Profile) (a b : ℝ) (p : Point) :
    (boost P a b p)⁻¹ = frequency a b * Real.exp (-(2*P (uv p))) := by
  rw [boost,inv_div,Real.exp_neg,div_eq_mul_inv]

theorem ray_normal (hd : Direction B σ a b) (Γ : ℝ → ℝ → Point) (P : Profile) (z : ℝ) :
    σ * (rayFan Γ P).vel σ a b z 3 = boost P a b (Γ a z) := by
  simp [rayFan,tangent,mul_left_comm σ,hd.sign]

theorem ray_null (hd : Direction B σ a b) (p : Point) (s : ℝ)
    (he : speedU p * speedV p = Real.exp (-2*optical P G (uv p))) :
    pairing (ripple B ε P G) (rayPoint σ b z p) (s • tangent σ p) (s • tangent σ p) = 0 := by
  have H : Real.exp (2 * (G (p 0,p 1)+P (p 0,p 1))) * (speedU p * speedV p) =
      Real.exp (-(2*P (p 0,p 1))) := by
    rw [he,← Real.exp_add,optical,uv]; congr 1; ring
  simp [pairing,ripple,rayPoint,tangent,Fin.sum_univ_four,mate]
  linear_combination Real.exp (-(2 * P (p 0,p 1))) * s^2 * hd.sign - s^2 * H

theorem ray_gamma (hp : ContDiff ℝ ∞ P) (hg : ContDiff ℝ ∞ G)
    (hr : 0 < rad B ε (uv p)) (i j k : Fin 4) :
    christoffel (ripple B ε P G) k i j p =
    coeff (du G (uv p)+du P (uv p)) (dv G (uv p)+dv P (uv p))
      (du (rad B ε) (uv p)/rad B ε (uv p)+du P (uv p))
      (dv (rad B ε) (uv p)/rad B ε (uv p)+dv P (uv p))
      (-du P (uv p)) (-dv P (uv p))
      (ratio (baseExp P G) (boostExp B ε P) (uv p))
      (2 * Real.exp (-2*optical P G (uv p))) k i j := by
  have ha := (grad_smooth (t := uv p) hg.contDiffAt).add (grad_smooth hp.contDiffAt)
  have hu := ((grad_smooth (t := uv p) (rad_smooth B ε).contDiffAt).log hr.ne').add
    (grad_smooth hp.contDiffAt)
  have hx := (grad_smooth (t := uv p) hp.contDiffAt).neg
  rw [gamma_congr (ripple_local P G hr), gamma_exp (A := baseExp P G) (U := boostExp B ε P)
    (X := transExp P) ha hu hx]
  rw [show ratio (baseExp P G) (transExp P) (uv p) =
      2 * Real.exp (-2*optical P G (uv p)) by
    unfold ratio baseExp transExp optical
    ring_nf]

def transport (P G : Profile) (σ s : ℝ) (p : Point) : Point :=
  let X := speedU p
  let Y := speedV p
  let m := 2*(du P (uv p)*X+dv P (uv p)*Y)
  ![s*m*X+s*(X*(-2*du (optical P G) (uv p)*X)),
    s*m*Y+s*(Y*(-2*dv (optical P G) (uv p)*Y)),0,s*m*σ]

theorem ray_accel (hd : Direction B σ a b) (hp : ContDiff ℝ ∞ P) (hg : ContDiff ℝ ∞ G)
    (hr : 0 < rad B ε (uv p)) {s : ℝ} (hs : 0 < s)
    (he : speedU p * speedV p = Real.exp (-2*optical P G (uv p))) (z : ℝ) :
    s⁻¹ • acceleration (ripple B ε P G) (rayPoint σ b z p) (s • tangent σ p) =
      transport P G σ s p := by
  have h := ray_gamma (p := rayPoint σ b z p) hp hg hr
  have hq := optical_grad hp hg (uv p)
  ext k
  simp only [Pi.smul_apply,smul_eq_mul,acceleration,h,Fin.sum_univ_four,
    show uv (rayPoint σ b z p) = uv p from rfl,← he]
  fin_cases k <;> simp [coeff,table,tangent,transport,hq.left,hq.right]
  all_goals field_simp
  all_goals rcases hd.1 with rfl | rfl <;> ring

theorem boost_d (ht : Trajectory B Q a γ) (hp : ContDiff ℝ ∞ P) (hz : z ∈ timeSet) (b : ℝ) :
    HasDerivAt (fun t => boost P a b (γ t))
      (boost P a b (γ z)*(2*(du P (uv (γ z))*speedU (γ z)+dv P (uv (γ z))*speedV (γ z)))) z := by
  unfold boost
  convert ((ht.along hz hp).const_mul 2).exp.div_const (frequency a b) using 1
  ring

theorem ray_velocity (hd : Direction B σ a b) (ht : Trajectory B (optical P G) a (Γ a))
    (hp : ContDiff ℝ ∞ P) (hg : ContDiff ℝ ∞ G) (h0 : optical P G (0,0) = 0)
    (hz : z ∈ timeSet) (hr : 0 < rad B ε (uv (Γ a z))) :
    HasDerivAt ((rayFan Γ P).vel σ a b)
      ((boost P a b (Γ a z))⁻¹ • acceleration (ripple B ε P G)
        ((rayFan Γ P).pos σ a b z) ((rayFan Γ P).vel σ a b z)) z := by
  have H := ray_accel hd hp hg hr (boost_pos P a b (Γ a z))
    (ht.null (optical_smooth hp hg) h0 hz) z
  refine H.symm ▸ ?_
  have hb := boost_d ht hp hz b
  obtain ⟨_,_,hu,hv⟩ := ht.dx hz
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · exact hb.mul hu.exp
  · exact hb.mul hv.exp
  · simp [rayFan,tangent,transport]; exact hasDerivAt_const _ _
  · exact hb.mul_const σ

theorem Trajectory.speed (ht : Trajectory B Q a γ) (hg : Gentle B Q) (hz : z ∈ timeSet) :
    (9/10 * Real.exp a ≤ speedU (γ z) ∧ speedU (γ z) ≤ 11/10 * Real.exp a) ∧
    9/10 * Real.exp (-a) ≤ speedV (γ z) ∧ speedV (γ z) ≤ 11/10 * Real.exp (-a) := by
  have H (y : ℝ) (hy : y ∈ timeSet) := (engine_bounds hg (ht.mem _ hy)).2
  have aux (j : Fin 4) (h : ∀ y ∈ timeSet, |engine Q (γ y) j| ≤ 1/32) :
      |γ z j - seed a j| ≤ 1/16 := by
    have D := time_error (fun t h => hasDerivAt_pi.mp (ht.ode t h) j) h hz
    rw [ht.init] at D
    linarith [hz.2]
  exact ⟨speed_bound (aux 2 fun _ h => (H _ h).1),speed_bound (aux 3 fun _ h => (H _ h).2)⟩

theorem Trajectory.position (ht : Trajectory B Q a γ) (hg : Gentle B Q) (hz : z ∈ timeSet) :
    (9/10 * Real.exp a * z ≤ γ z 0 ∧ γ z 0 ≤ 11/10 * Real.exp a * z) ∧
    9/10 * Real.exp (-a) * z ≤ γ z 1 ∧ γ z 1 ≤ 11/10 * Real.exp (-a) * z := by
  have h1 := time_growth (fun _ hs => (ht.dx hs).1) (fun _ hs => (ht.speed hg hs).1) hz
  have h2 := time_growth (fun _ hs => (ht.dx hs).2.1) (fun _ hs => (ht.speed hg hs).2) hz
  simpa [ht.init,seed] using And.intro h1 h2

theorem Trajectory.slab (ht : Trajectory B Q a γ) (hg : Gentle B Q)
    (hd : Direction B σ a b) (hz : z ∈ Ioc (0:ℝ) 2) :
    rayPoint σ b z (γ z) ∈ GravityRipples.slab B := by
  have hz' := hz.1
  have H := ht.position hg (show z ∈ timeSet from ⟨hz'.le,hz.2⟩)
  have aux (r x : ℝ) (hr : r < B)
      (h : 9/10*Real.exp r*z ≤ x ∧ x ≤ 11/10*Real.exp r*z) :
      x ∈ Ioo (edge B) (4*Real.exp B) ∧ 0 < x := by
    have hh := lt_of_lt_of_le (by positivity) h.1
    exact ⟨⟨(edge_neg B).trans hh, by
      linarith [h.2,mul_le_mul_of_nonneg_left hz.2 (Real.exp_pos r).le,
        Real.exp_lt_exp.mpr hr,Real.exp_pos r]⟩,hh⟩
  obtain ⟨ha,hb⟩ := abs_lt.mp hd.2.1
  obtain ⟨hu,h₁⟩ := aux a _ hb H.1
  obtain ⟨hv,h₂⟩ := aux (-a) _ (by linarith) H.2
  have h3 := (hd.slab hz).2.2.2
  exact ⟨hu,hv,add_pos h₁ h₂,h3⟩

theorem clock_deriv (ht : Trajectory B Q a (Γ a)) (hp : ContDiff ℝ ∞ P)
    (σ b z : ℝ) : HasDerivAt ((rayFan Γ P).clock σ a b) (boost P a b (Γ a z))⁻¹ z := by
  have hc : Continuous (fun t => (boost P a b (Γ a t))⁻¹) := by
    simp_rw [boost_inv]
    exact continuous_const.mul (continuous_const.mul
      (hp.continuous.comp (uv_smooth.continuous.comp ht.cont))).neg.rexp
  exact integral_hasDerivAt_right (hc.intervalIntegrable ..)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

def Faint (B : ℝ) (P : Profile) : Prop := ∀ t ∈ square B, |2*P t| ≤ 1/16

theorem clock_bound (ht : Trajectory B Q a (Γ a)) (hp : ContDiff ℝ ∞ P) (hf : Faint B P)
    (σ b : ℝ) (hz : z ∈ timeSet) :
    9/10*frequency a b*z ≤ (rayFan Γ P).clock σ a b z ∧
      (rayFan Γ P).clock σ a b z ≤ 11/10*frequency a b*z := by
  have aux (s) (hs : s ∈ timeSet) : (boost P a b (Γ a s))⁻¹ ∈
      Icc (9/10*frequency a b) (11/10*frequency a b) := by
    rw [boost_inv,mul_comm (frequency a b)]
    have H := speed_bound (a := 0) (r := -(2*P (uv (Γ a s)))) (by
      simpa using hf _ (ht.in_square hs))
    rw [Real.exp_zero,mul_one,mul_one] at H
    exact ⟨mul_le_mul_of_nonneg_right H.1 (freq_pos ..).le,
      mul_le_mul_of_nonneg_right H.2 (freq_pos ..).le⟩
  have H := time_growth (fun t _ => clock_deriv ht hp σ b t) aux hz
  simpa [rayFan] using H

theorem unique_clock (ht : Trajectory B Q a (Γ a)) (hp : ContDiff ℝ ∞ P)
    (hf : Faint B P) (σ b : ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ∃! z, AtLength (rayFan Γ P) σ a b s z := by
  have hc : ContinuousOn ((rayFan Γ P).clock σ a b) timeSet :=
    HasDerivAt.continuousOn fun t _ => clock_deriv ht hp σ b t
  have hm := strictMonoOn_of_deriv_pos (convex_Icc _ _) hc (fun t _ => by
    rw [(clock_deriv ht hp σ b t).deriv]; exact inv_pos.mpr (boost_pos ..))
  have H := (clock_bound ht hp hf σ b (show (2:ℝ) ∈ timeSet by constructor <;> norm_num)).1
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 2) hc
    (show s ∈ Icc _ _ from ⟨by simpa [rayFan] using hs.1,by linarith [hs.2,freq_ge a b]⟩)
  exact ⟨z,⟨hz,he⟩,fun _ hx => hm.injOn hx.1 hz (hx.2.trans he.symm)⟩

theorem ray_position_d (ht : Trajectory B Q a (Γ a)) (hz : z ∈ timeSet)
    (P : Profile) (σ b : ℝ) :
    HasDerivAt ((rayFan Γ P).pos σ a b) ((boost P a b (Γ a z))⁻¹ •
      (rayFan Γ P).vel σ a b z) z := by
  simp only [rayFan,smul_smul,inv_mul_cancel₀ (boost_pos ..).ne',one_smul]
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · exact (ht.dx hz).1
  · exact (ht.dx hz).2.1
  · exact hasDerivAt_const z b
  · simpa [rayPoint,tangent] using (hasDerivAt_id' z).const_mul σ

theorem ray_da (hΓ : ∀ x, |x| < B → Trajectory B Q x (Γ x)) (ha : |a| < B)
    (hj : Beam Q (Γ a) J K) (hq : ContDiff ℝ ∞ Q) (hz : z ∈ timeSet) (P : Profile) (σ b : ℝ) :
    HasDerivAt (fun x => (rayFan Γ P).pos σ x b z)
      ![speedU (Γ a z)*J z,-(speedV (Γ a z)*J z),0,0] a := by
  have H := hasDerivAt_pi.mp (angle_derivative hΓ ha hj hq hz)
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · exact H 0
  · exact H 1
  · exact hasDerivAt_const a b
  · exact hasDerivAt_const a (σ*z)

theorem ray_db (Γ : ℝ → ℝ → Point) (P : Profile) (σ a b z : ℝ) :
    HasDerivAt (fun y => (rayFan Γ P).pos σ a y z) ![0,0,1,0] b := by
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · exact hasDerivAt_const b (Γ a z 0)
  · exact hasDerivAt_const b (Γ a z 1)
  · exact hasDerivAt_id' b
  · exact hasDerivAt_const b (σ*z)

/-! ## Sufficient conditions for the fan and its distance lower bound -/

structure Admissible (B ε h : ℝ) (P G : Profile) : Prop where
  small : Small B ε
  wave : Wave B ε h P G
  pol : ContDiff ℝ ∞ P
  pot : ContDiff ℝ ∞ G
  gentle : Gentle B (optical P G)
  faint : Faint B P
  tidal_bound : ∀ t ∈ square B,
    |4 * Real.exp (-2*optical P G t) * du (dv (optical P G)) t| ≤ 1/100

theorem Admissible.smooth (hr : Admissible B ε h P G) :
    ContDiff ℝ ∞ (optical P G) := optical_smooth hr.pol hr.pot

theorem Admissible.corner (hr : Admissible B ε h P G) {t : ℝ × ℝ}
    (ht : t ∈ square B) (hu : t.1 < onset B) (hv : t.2 < onset B) :
    P t = 0 ∧ optical P G t = 0 ∧ du (optical P G) t = 0 ∧ dv (optical P G) t = 0 := by
  have H := (hr.wave.2.1 _ ht.1 _ ht.2).2.2.1 hu.le hv.le
  let R := min (onset B) (4*Real.exp B)
  have hl : edge B < R := lt_min (edge_onset B) (domain_lt B)
  have aux (z : ℝ × ℝ) (hz : z ∈ Icc (edge B) R ×ˢ Icc (edge B) R) : optical P G z = 0 := by
    obtain ⟨hp,hg⟩ := (hr.wave.2.1 z.1 ⟨hz.1.1,hz.1.2.trans (min_le_right ..)⟩
      z.2 ⟨hz.2.1,hz.2.2.trans (min_le_right ..)⟩).2.2.1
      (hz.1.2.trans (min_le_left ..)) (hz.2.2.trans (min_le_left ..))
    simp only [Prod.mk.eta] at hp hg
    rw [optical,hp,hg]; ring
  have h1 : t.1 ∈ Icc (edge B) R := ⟨ht.1.1,le_min hu.le ht.1.2⟩
  have h2 : t.2 ∈ Icc (edge B) R := ⟨ht.2.1,le_min hv.le ht.2.2⟩
  have hd := grad_smooth (t := t) hr.smooth.contDiffAt
  exact ⟨H.1,aux t ⟨h1,h2⟩,
    same_deriv hl h1 (fun x hx => aux (x,t.2) ⟨hx,h2⟩) hd.fst (hasDerivAt_const _ 0),
    same_deriv hl h2 (fun y hy => aux (t.1,y) ⟨h1,hy⟩) hd.snd (hasDerivAt_const _ 0)⟩

theorem Admissible.origin (hr : Admissible B ε h P G) : optical P G (0,0) = 0 := by
  have hm : (0:ℝ) ∈ domain B := ⟨(edge_neg B).le,by positivity⟩
  exact (hr.corner (t := (0,0)) ⟨hm,hm⟩ (onset_pos B) (onset_pos B)).2.1

theorem Admissible.tides (hr : Admissible B ε h P G)
    (ht : Trajectory B (optical P G) a γ) (s) (hs : s ∈ timeSet) :
    |tidal (optical P G) (γ s)| ≤ 1/100 := by
  rw [tidal,mul_assoc 4,ht.null hr.smooth hr.origin hs]
  exact hr.tidal_bound _ (ht.in_square hs)

theorem constant_speed {F : ℝ → ℝ} (hz : 0 ≤ z) {d : ℝ}
    (hd : ∀ s ∈ Icc (0:ℝ) z, HasDerivAt F d s) : F z = F 0 + d*z := by
  have H := integral_eq_sub_of_hasDerivAt (a := 0) (b := z) (f' := fun _ => d)
    (fun s hs => hd s (by rwa [uIcc_of_le hz] at hs)) intervalIntegrable_const
  rw [integral_const,sub_zero,smul_eq_mul] at H
  linarith

theorem Admissible.initial (hr : Admissible B ε h P G) (hd : Direction B σ a b)
    (ht : Trajectory B (optical P G) a (Γ a)) (hz : z ∈ timeSet)
    (h0 : z * Real.exp B ≤ onset B / 2) :
    (rayFan Γ P).pos σ a b z = initialPath σ a b z ∧
    (rayFan Γ P).vel σ a b z = launch σ a b ∧
    (rayFan Γ P).clock σ a b z = frequency a b * z := by
  have hm (s) (hs : s ∈ Icc (0:ℝ) z) : s ∈ timeSet := ⟨hs.1,hs.2.trans hz.2⟩
  have hc (s) (hs : s ∈ Icc (0:ℝ) z) :
      P (uv (Γ a s)) = 0 ∧ optical P G (uv (Γ a s)) = 0 ∧
      du (optical P G) (uv (Γ a s)) = 0 ∧ dv (optical P G) (uv (Γ a s)) = 0 := by
    have H := ht.position hr.gentle (hm s hs)
    obtain ⟨ha,hb⟩ := abs_lt.mp hd.2.1
    have aux (x : ℝ) (hx : x < B) : 11/10*Real.exp x*s < onset B := by
      linarith [mul_le_mul (Real.exp_le_exp.mpr hx.le) hs.2 hs.1 (Real.exp_pos B).le,onset_pos B]
    exact hr.corner (ht.in_square (hm s hs)) (H.1.2.trans_lt (aux a hb))
      (H.2.2.trans_lt (aux _ (by linarith)))
  have hlogs (s) (hs : s ∈ Icc (0:ℝ) z) : Γ a s 2 = a ∧ Γ a s 3 = -a := by
    have hsub : Icc (0:ℝ) s ⊆ Icc (0:ℝ) z := Icc_subset_Icc_right hs.2
    have h₁ := constant_speed (F := fun t => Γ a t 2) hs.1 (d := 0) (fun t h => by
      have H := (ht.dx (hm t (hsub h))).2.2.1
      simpa [(hc t (hsub h)).2.2.1] using H)
    have h₂ := constant_speed (F := fun t => Γ a t 3) hs.1 (d := 0) (fun t h => by
      have H := (ht.dx (hm t (hsub h))).2.2.2
      simpa [(hc t (hsub h)).2.2.2] using H)
    simpa [ht.init,seed] using And.intro h₁ h₂
  have hu := constant_speed (F := fun t => Γ a t 0) hz.1 (d := Real.exp a) (fun t h => by
    simpa [speedU,(hlogs t h).1] using (ht.dx (hm t h)).1)
  have hv := constant_speed (F := fun t => Γ a t 1) hz.1 (d := Real.exp (-a)) (fun t h => by
    simpa [speedV,(hlogs t h).2] using (ht.dx (hm t h)).2.1)
  have H := constant_speed (F := (rayFan Γ P).clock σ a b) hz.1 (d := frequency a b)
    (fun s hs => by simpa [boost_inv,(hc s hs).1] using clock_deriv ht hr.pol σ b s)
  have hz' := right_mem_Icc.mpr hz.1
  refine ⟨?_,?_,?_⟩
  · simp [rayFan,rayPoint,initialPath,hu,hv,ht.init,seed]
  · simp [rayFan,tangent,launch,boost,speedU,speedV,(hc z hz').1,(hlogs z hz').1,(hlogs z hz').2]
  · simpa [rayFan] using H

def Family (B : ℝ) (Q : Profile) (Γ : ℝ → ℝ → Point) :=
  ∀ x, |x| < B → Trajectory B Q x (Γ x)

theorem Admissible.family (hr : Admissible B ε h P G) (hb : 0 < B) :
    ∃ Γ, Family B (optical P G) Γ := by
  have H (x : ℝ) : ∃ γ, |x| < B → Trajectory B (optical P G) x γ := by
    by_cases h : |x| < B
    · obtain ⟨γ,hγ⟩ := engine_exists hb hr.smooth hr.gentle h
      exact ⟨γ,fun _ => hγ⟩
    · exact ⟨0,fun hx => False.elim (h hx)⟩
  choose Γ hΓ using H
  exact ⟨Γ,hΓ⟩

theorem Admissible.rays (hr : Admissible B ε h P G) (hΓ : Family B (optical P G) Γ) :
    Rays B (ripple B ε P G) (rayFan Γ P) := by
  intro σ a b hd
  have ht := hΓ _ hd.2.1
  refine ⟨fun _ => hr.initial hd ht,?_,fun _ => unique_clock ht hr.pol hr.faint σ b⟩
  intro z hz
  have hz' : z ∈ timeSet := ⟨hz.1.le,hz.2⟩
  have hm := ht.slab hr.gentle hd hz
  obtain ⟨J,K,hJ⟩ := beam_exists ht hr.smooth (hr.tides ht)
  have H := boost_pos P a b (Γ a z)
  rw [ray_normal hd]
  refine ⟨hm,rfl,mul_pos H (Real.exp_pos _),mul_pos H (Real.exp_pos _),H,?_,
    clock_deriv ht hr.pol σ b z,ray_position_d ht hz' P σ b,
    ray_velocity hd ht hr.pol hr.pot hr.origin hz' (hr.small.pos (p := rayPoint σ b z (Γ a z)) hm),
    (ray_da hΓ hd.2.1 hJ hr.smooth hz' P σ b).differentiableAt,
    (ray_db Γ P σ a b z).differentiableAt⟩
  exact ray_null hd _ _ (ht.null hr.smooth hr.origin hz')

theorem Admissible.area (hr : Admissible B ε h P G) (hΓ : Family B (optical P G) Γ)
    (hd : Direction B σ a b) (hj : Beam (optical P G) (Γ a) J K) (hz : z ∈ timeSet) :
    distanceSq (ripple B ε P G) (rayFan Γ P) σ a b z =
      Real.cosh a * Real.cosh b^2 * (rad B ε (uv (Γ a z)) * J z) := by
  by_cases he : z = 0
  · simp [distanceSq,he,hj.j0]
  have ht := hΓ _ hd.2.1
  have hm := ht.slab hr.gentle hd (show z ∈ Ioc (0:ℝ) 2 from
    ⟨lt_of_le_of_ne hz.1 (Ne.symm he),hz.2⟩)
  have hb := (hj.bounds (hr.tides ht) hz).2.2.1
  exact area_formula _ he (hr.small.pos (p := rayPoint σ b z (Γ a z)) hm).le (le_trans (mul_nonneg (by norm_num) hz.1) hb)
    (ray_da hΓ hd.2.1 hj hr.smooth hz P σ b) (ray_db Γ P σ a b z)
    (ht.null hr.smooth hr.origin hz)

theorem radius_lower (hs : Small B ε) (ht : Trajectory B Q a γ) (hg : Gentle B Q)
    (hz : z ∈ timeSet) : 27/40 * Real.cosh a * z ≤ rad B ε (uv (γ z)) := by
  obtain ⟨hu,hv⟩ := ht.position hg hz
  have hz' := hz.1
  have he : 0 ≤ γ z 0 := le_trans (by positivity) hu.1
  have hf : 0 ≤ γ z 1 := le_trans (by positivity) hv.1
  have hi := ht.in_square hz
  have hu' := hs.lower he hi.1.2
  have hv' := hs.lower hf hi.2.2
  rw [Real.cosh_eq,rad,uv,radius]
  dsimp
  linarith [hu.1,hv.1]

theorem Admissible.lower (hr : Admissible B ε h P G) (hΓ : Family B (optical P G) Γ)
    (hd : Direction B σ a b) (hz : z ∈ timeSet) :
    ((rayFan Γ P).clock σ a b z / 2)^2 ≤ distanceSq (ripple B ε P G) (rayFan Γ P) σ a b z := by
  have ht := hΓ _ hd.2.1
  obtain ⟨J,K,hj⟩ := beam_exists ht hr.smooth (hr.tides ht)
  rw [hr.area hΓ hd hj hz]
  have H := clock_bound ht hr.pol hr.faint σ b hz
  have h₁ := radius_lower hr.small ht hr.gentle hz
  have h₂ := (hj.bounds (hr.tides ht) hz).2.2.1
  have hn := freq_pos a b
  have ha := Real.cosh_pos a
  have hz' := hz.1
  have h0 := le_trans (by positivity) H.1
  calc
    _ ≤ (11/10 * frequency a b * z / 2)^2 := by gcongr; exact H.2
    _ ≤ Real.cosh a * Real.cosh b^2 * (27/40 * Real.cosh a * z * (9/10*z)) := by
      unfold frequency
      nlinarith [show 0 ≤ Real.cosh a^2 * Real.cosh b^2 * z^2 by positivity]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (by positivity)
      (le_trans (by positivity) h₁)) (by positivity)

variable {F H : Fields B} {d : Bool}

/-! ## Dependence on the amplitude and verification of the smallness conditions -/

def Fine (F : Fields B) : Prop := Uniform (fun i z => F i z / (i.ε * i.h))

theorem Fine.mul (h : Fine F) (g : Uniform H) : Fine (fun i z => F i z * H i z) := by
  unfold Fine at *
  exact (h.mul g).congr fun _ _ _ => by ring

theorem Fine.add (h : Fine F) (g : Fine H) : Fine (fun i z => F i z + H i z) := by
  unfold Fine at *
  exact (h.add g).congr fun _ _ _ => by ring

theorem Fine.sub (h : Fine F) (g : Fine H) : Fine (fun i z => F i z - H i z) := by
  unfold Fine at *
  exact (h.sub g).congr fun _ _ _ => by ring

theorem Fine.integrate (hf : Fine F) (d : Bool) :
    Fine (fun i => lineInt d (edge B) (F i)) := by
  unfold Fine at *
  exact (hf.integrate d).congr fun i z _ => by simp [lineInt, integral_div]

theorem fine_w (B : ℝ) : Fine (B := B) (fun i => i.w) := by
  have hc : Uniform (B := B) (fun _ => wt (edge B) (rate B)) :=
    uni_compact (f := fun z => wt (edge B) (rate B) z.2) ((wt_cont ..).comp continuous_snd)
  obtain ⟨C,hc,hb⟩ := hc
  refine ⟨4*C,by positivity,fun i z hz => ?_⟩
  rcases i.ae.1.eq_or_lt with he|he
  · simp [← he,hc]
  have hp := i.ah.1
  rw [abs_div,abs_of_pos (by positivity : 0 < i.ε*i.h),div_le_iff₀ (by positivity)]
  apply (i.estimate z).trans
  rw [abs_of_pos (by positivity : 0 < i.ε*i.h)]
  have H := (le_abs_self _).trans (hb i z hz)
  linarith [mul_le_mul_of_nonneg_left H (show 0 ≤ i.ε*i.h by positivity)]

theorem fine_force (B : ℝ) : Fine (B := B) (fun i => i.force) := by
  unfold Fine
  exact ((slow_kernel B).val.mul (fine_w B)).congr fun i z _ => by unfold Packet.force; ring

theorem Uniform.mask (h : Uniform F) (he : ∀ i z, z ∈ square B → 0 < i.ε → F i z = H i z)
    (hz : ∀ i z, i.ε = 0 → H i z = 0) : Uniform H := by
  obtain ⟨C,hc,h⟩ := h
  refine ⟨C,hc,fun i z ht => ?_⟩
  rcases i.ae.1.eq_or_lt with ha|ha
  · rw [hz _ _ ha.symm,abs_zero]; exact hc
  · rw [← he _ _ ht ha]; exact h _ _ ht

theorem fine_dw (B : ℝ) (d : Bool) :
    Fine (B := B) (fun i z => pd d i.w z - leading B i.ε i.h (axis d z)) := by
  have hs := ((slow_axis (B := B) d
    (contDiff_infty_iff_deriv.mp (carrier_smooth B)).2).val).mul (tame_sin B d).val
  have hi := (fine_force B).integrate (!d)
  unfold Fine at *
  apply (hs.sub hi).mask
  · intro i z _ he
    simp only [i.dw,signal_deriv _ _ _ _ i.ah.1]
    have := i.ah.1
    field_simp
    ring
  · intro i z he; simp [he]

theorem fine_pol (B : ℝ) (d : Bool) :
    Fine (B := B) (fun i z => pd d i.pol z - i.mainTerm d z) := by
  have H := ((fine_dw B d).mul (slow_amp B).val).add
    ((fine_w B).mul ((slow_amp B).diff d).val)
  unfold Fine at *
  exact H.congr fun i z _ => by
    simp only [i.pol_eq,pd_mul d i.smooth ((slow_amp B).smooth i),Packet.mainTerm]
    ring

theorem fine_flow (B : ℝ) (d : Bool) :
    Fine (B := B) (fun i z => i.flow d z - harmonic B i.ε i.h (axis d z)) := by
  have h := (((fine_pol B d).mul ((controlled_pol B).deriv d |>.val.add
    (main_uniform B d))).mul ((uni_const 2).mul (slow_rad B).val)).mul (slow_recip B d).val
  unfold Fine at *
  apply h.congr
  intro i z hz
  dsimp only
  rw [← i.main_cancel d hz,Packet.flow,flux]
  ring

theorem main_bound (B : ℝ) (d : Bool) : Uniform (B := B) (fun i t => i.mainTerm d t / i.ε) := by
  apply (((slow_axis d (envelope_smooth B)).val.mul (tame_cos B d).val).mul (slow_amp B).val).mask
  · intro i z hz he
    simp only [Packet.mainTerm,leading]
    field_simp
  · intro i z he; simp [he]

theorem harmonic_bound (B : ℝ) (d : Bool) :
    Uniform (B := B) (fun i t => harmonic B i.ε i.h (axis d t) / i.ε) := by
  have ha := (slow_axis (B := B) d (envelope_smooth B)).val
  have hc : Uniform (B := B) (fun i z => Real.cos (2*osc B i.h (axis d z))) :=
    ⟨1,zero_le_one,fun _ _ _ => Real.abs_cos_le_one _⟩
  apply (((uni_eps.mul (ha.mul ha)).mul (slow_recip B d).val).mul hc).mask
  · intro i z _ he
    simp only [harmonic,avg]
    field_simp
  · intro i z he; simp [he]

theorem pol_bound (B : ℝ) (d : Bool) :
    Uniform (B := B) (fun i z => pd d i.pol z / i.ε) := by
  have hf := fine_pol B d
  unfold Fine at hf
  apply ((hf.mul uni_h).add (main_bound B d)).congr
  intro i z _
  have := i.ah.1
  rw [← div_div,div_mul_cancel₀ _ i.ah.1.ne']
  ring

theorem q_bound (B : ℝ) (d : Bool) :
    Uniform (B := B) (fun i z => pd d (optical i.pol i.pot) z / i.ε) := by
  have hf := fine_flow B d
  unfold Fine at hf
  apply (((hf.mul uni_h).add (harmonic_bound B d)).add
    ((uni_const 2).mul (pol_bound B d))).congr
  intro i z hz
  have H : pd d (optical i.pol i.pot) z = i.flow d z + 2 * pd d i.pol z := by
    rw [← i.flow_eq d hz]
    have G := optical_grad ((controlled_pol B).smooth i) ((controlled_pot B).smooth i) z
    cases d
    · exact G.left
    · exact G.right
  dsimp only
  rw [H,← div_div,div_mul_cancel₀ _ i.ah.1.ne']
  ring

theorem Packet.mixed (i : Packet B) (ht : t ∈ square B) :
    du (dv i.pot) t = -(du i.pol t * dv i.pol t) := by
  have hp := (controlled_pol B).smooth i
  have hg := (controlled_pot B).smooth i
  have H := pd_congr false (dv_smooth hg) ((tame_flow B true).smooth i)
    (fun _ hz => i.flow_eq true hz) ht
  have e := (i.wave.2.1 _ ht.1 _ ht.2).2.2.2.1
  have hP := hess_smooth (t := t) hp.contDiffAt
  have D := flux_deriv (c := i.ε^2*envelope B t.2^2) (a := du i.pol t) (rad_grad B i.ε t).fst
    hP.snd.fst (slope_pos B i.ε t.2).ne' (by
      rw [(i.small.slope_local ht.2).self_of_nhds]
      simp only [Prod.mk.eta] at e
      unfold rad
      linarith)
  exact H.trans (D.deriv.trans (congrArg Neg.neg (mul_comm ..)))

theorem Packet.qmix (i : Packet B) (ht : t ∈ square B) :
    du (dv (optical i.pol i.pot)) t =
      -(du i.pol t * dv i.pol t) + 2 * du (dv i.pol) t := by
  have hp := (controlled_pol B).smooth i
  have hg := (controlled_pot B).smooth i
  rw [show dv (optical i.pol i.pot) = _ from funext fun z => (optical_grad hp hg z).right]
  rw [← i.mixed ht]
  exact ((grad_smooth (dv_smooth hg).contDiffAt).add
    ((grad_smooth (dv_smooth hp).contDiffAt).scale 2)).left

theorem qmix_bound (B : ℝ) : Uniform (B := B) (fun i t =>
    du (dv (optical i.pol i.pot)) t / i.ε) := by
  have hs (d : Bool) : Uniform (B := B) (fun i t => safeSlope B i.ε (axis d t)) :=
    uni_compact (joint_slope B d).continuous
  have hr : Uniform (B := B) (fun i t => (4 * safeR B i.ε t)⁻¹) :=
    uni_compact ((continuous_const.mul (joint_safe B).continuous).inv₀ fun _ =>
      (mul_pos (by norm_num) (safe_pos ..)).ne')
  have h1 : Uniform (B := B) (fun i t => du (dv i.pol) t / i.ε) := by
    apply ((((hs true).mul (pol_bound B false)).add
      ((hs false).mul (pol_bound B true))).neg.mul hr).congr
    intro i z hz
    simp only [axis,pd,reduceCtorEq,↓reduceIte,i.wave.mixed_eq i.small hz,
      (i.small.slope_local hz.1).self_of_nhds,(i.small.slope_local hz.2).self_of_nhds]
    ring
  apply (((pol_bound B false).mul ((controlled_pol B).deriv true).val).neg.add
    ((uni_const 2).mul h1)).congr
  intro i t ht
  simp only [pd,↓reduceIte,reduceCtorEq,i.qmix ht]
  ring

theorem tidal_bound (B : ℝ) : Uniform (B := B) (fun i t =>
    (4 * Real.exp (-2*optical i.pol i.pot t) * du (dv (optical i.pol i.pot)) t) / i.ε) := by
  have hq : Uniform (B := B) (fun i => optical i.pol i.pot) :=
    (controlled_pot B).val.add ((uni_const 2).mul (controlled_pol B).val)
  exact (((uni_const 4).mul ((uni_const (-2)).mul hq).exp).mul (qmix_bound B)).congr
    fun _ _ _ => by ring

theorem admissible_small (B : ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ i : Packet B,
    0 < i.ε → i.ε < δ → i.h < δ → Admissible B i.ε i.h i.pol i.pot := by
  obtain ⟨C,hc,h⟩ := common_bound (A := fun d i t => pd d (optical i.pol i.pot) t / i.ε)
    (q_bound B)
  obtain ⟨D,hd,h'⟩ := tidal_bound B
  obtain ⟨M,hm,hp⟩ := tiny_pol B
  have H : ∀ᶠ r : ℝ in 𝓝 0, C*r*Real.exp B < 1/256 ∧ D*r < 1/100 ∧ 2*M*r < 1/16 := by
    have aux {g : ℝ → ℝ} {c : ℝ} (h : Continuous g) (hc : g 0 < c) :
        ∀ᶠ r in 𝓝 0, g r < c := h.continuousAt.eventually (gt_mem_nhds hc)
    exact (aux (g := fun r => C*r*Real.exp B) (by fun_prop) (by norm_num)).and
      ((aux (g := fun r => D*r) (by fun_prop) (by norm_num)).and
        (aux (g := fun r => 2*M*r) (by fun_prop) (by norm_num)))
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp H
  refine ⟨δ,hδ,fun i he hl hu => ⟨i.small,i.wave,(controlled_pol B).smooth i,
    (controlled_pot B).smooth i,?_,?_,?_⟩⟩
  · intro t ht
    have aux (d) : |pd d (optical i.pol i.pot) t| * Real.exp B ≤ 1/256 := by
      have H := h d i t ht
      rw [abs_div,abs_of_pos he,div_le_iff₀ he] at H
      exact (mul_le_mul_of_nonneg_right H (Real.exp_pos B).le).trans
        (hh (y := i.ε) (by simpa [Real.dist_eq,abs_of_pos he] using hl)).1.le
    exact ⟨aux false,aux true⟩
  · intro t ht
    have H := hp i t ht
    rw [abs_div,abs_of_pos i.ah.1,div_le_iff₀ i.ah.1] at H
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [(hh (y := i.h) (by simpa [Real.dist_eq,abs_of_pos i.ah.1] using hu)).2.2]
  · intro t ht
    have H := h' i t ht
    rw [abs_div,abs_of_pos he,div_le_iff₀ he] at H
    exact H.trans (hh (y := i.ε) (by simpa [Real.dist_eq,abs_of_pos he] using hl)).2.1.le

/-! ## Uniform estimates along the rays -/

structure Trace (B : ℝ) where
  i : Packet B
  pos : 0 < i.ε
  adm : Admissible B i.ε i.h i.pol i.pot
  a : ℝ
  b : ℝ
  ha : |a| < B
  hb : |b| < B
  γ : ℝ → Point
  traj : Trajectory B (optical i.pol i.pot) a γ
  J : ℝ → ℝ
  K : ℝ → ℝ
  beam : Beam (optical i.pol i.pot) γ J K

abbrev Paths (B : ℝ) := Trace B → ℝ → ℝ

def Trace.ρ (j : Trace B) := j.i.ε * j.i.h
theorem Trace.rpos (j : Trace B) : 0 < j.ρ := mul_pos j.pos j.i.ah.1

def Limited (F : Paths B) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ j t, t ∈ timeSet → |F j t| ≤ C

variable {A Z T R : Paths B}

theorem Limited.congr (ha : Limited A) (h : ∀ j t, t ∈ timeSet → A j t = Z j t) :
    Limited Z := by
  obtain ⟨C,hc,h'⟩ := ha
  exact ⟨C,hc,fun j t ht => by rw [← h j t ht]; exact h' j t ht⟩

theorem Limited.add (ha : Limited A) (hb : Limited Z) :
    Limited (fun j t => A j t + Z j t) := by
  obtain ⟨C,hc,h⟩ := ha
  obtain ⟨D,hd,g⟩ := hb
  exact ⟨_,add_nonneg hc hd,fun j t ht =>
    (abs_add_le ..).trans (add_le_add (h j t ht) (g j t ht))⟩

theorem Limited.sub (ha : Limited A) (hb : Limited Z) :
    Limited (fun j t => A j t - Z j t) := by
  obtain ⟨C,hc,h⟩ := ha
  obtain ⟨D,hd,g⟩ := hb
  exact ⟨_,add_nonneg hc hd,fun j t ht =>
    (abs_sub ..).trans (add_le_add (h j t ht) (g j t ht))⟩

theorem Limited.mul (ha : Limited A) (hb : Limited Z) :
    Limited (fun j t => A j t * Z j t) := by
  obtain ⟨C,hc,h⟩ := ha
  obtain ⟨D,hd,g⟩ := hb
  exact ⟨_,mul_nonneg hc hd,fun j t ht => by
    rw [abs_mul]; exact mul_le_mul (h _ _ ht) (g _ _ ht) (abs_nonneg _) hc⟩

theorem Limited.inv (hd : 0 < D) (he : ∀ (j : Trace B) t, t ∈ timeSet → D ≤ A j t) :
    Limited (fun j t => (A j t)⁻¹) :=
  ⟨D⁻¹,by positivity,fun j t ht => by
    rw [abs_of_pos (inv_pos.mpr (hd.trans_le (he j t ht)))]
    exact one_div_le_one_div_of_le hd (he j t ht) |>.trans_eq (one_div _) |>.trans' (one_div _).symm.le⟩

theorem lim_const (c : ℝ) : Limited (B := B) (fun _ _ => c) :=
  ⟨_,abs_nonneg _,fun _ _ _ => le_rfl⟩

theorem Uniform.pull {F : Fields B} (h : Uniform F) :
    Limited (B := B) (fun j t => F j.i (uv (j.γ t))) := by
  obtain ⟨C,hc,h⟩ := h
  exact ⟨C,hc,fun j t ht => h _ _ (j.traj.in_square ht)⟩

structure Stable (A : Paths B) : Prop where
  val : Limited A
  diff : ∀ j t, t ∈ timeSet → DifferentiableAt ℝ (A j) t
  bound : Limited (fun j => deriv (A j))

theorem stable_of (ha : Limited A) (hb : Limited Z)
    (h : ∀ j t, t ∈ timeSet → HasDerivAt (A j) (Z j t) t) : Stable A :=
  ⟨ha,fun j t ht => (h j t ht).differentiableAt,hb.congr fun j t ht => (h j t ht).deriv.symm⟩

theorem stable_const (c : ℝ) : Stable (B := B) (fun _ _ => c) :=
  stable_of (lim_const c) (lim_const 0) (fun _ _ _ => hasDerivAt_const _ _)

theorem stable_eps (B : ℝ) : Stable (B := B) (fun j _ => j.i.ε) :=
  stable_of uni_eps.pull (lim_const 0) (fun _ _ _ => hasDerivAt_const _ _)

theorem Stable.add (ha : Stable A) (hb : Stable Z) :
    Stable (fun j t => A j t + Z j t) :=
  stable_of (ha.val.add hb.val) (ha.bound.add hb.bound) fun j t ht =>
    (ha.diff j t ht).hasDerivAt.add (hb.diff j t ht).hasDerivAt

theorem Stable.mul (ha : Stable A) (hb : Stable Z) :
    Stable (fun j t => A j t * Z j t) :=
  stable_of (ha.val.mul hb.val) ((ha.bound.mul hb.val).add (ha.val.mul hb.bound))
    fun j t ht => (ha.diff j t ht).hasDerivAt.mul (hb.diff j t ht).hasDerivAt

theorem Stable.inv (ha : Stable A) (hd : 0 < D)
    (he : ∀ j t, t ∈ timeSet → D ≤ A j t) : Stable (fun j t => (A j t)⁻¹) := by
  have hv := Limited.inv hd he
  apply stable_of hv ((((lim_const (-1)).mul ha.bound).mul hv).mul hv)
  intro j t ht
  convert (ha.diff j t ht).hasDerivAt.inv (hd.trans_le (he j t ht)).ne' using 1
  ring

/-! ## Oscillatory integration

A weak error is the time derivative of a term bounded by a constant times εh,
plus a remainder of the same size. The product rule allows multiplication by any
amplitude whose value and first derivative are uniformly bounded. -/

def Weak (A : Paths B) : Prop := ∃ U V : Paths B, Limited U ∧ Limited V ∧
  ∀ j t, t ∈ timeSet → HasDerivAt (fun s => j.ρ * U j s) (A j t + j.ρ * V j t) t

theorem weak_of {A : Paths B} (ha : Limited (fun j t => A j t / j.ρ)) : Weak A := by
  refine ⟨fun _ _ => 0,fun j t => -(A j t / j.ρ),lim_const 0,?_,?_⟩
  · exact ((lim_const 0).sub ha).congr fun _ _ _ => zero_sub _
  · intro j t _
    rw [mul_neg,mul_div_cancel₀ _ j.rpos.ne',add_neg_cancel]
    exact hasDerivAt_const _ _

theorem Weak.congr (ha : Weak A) (he : ∀ j t, t ∈ timeSet → A j t = Z j t) : Weak Z := by
  obtain ⟨U,V,hU,hV,h⟩ := ha
  exact ⟨U,V,hU,hV,fun j t ht => by rw [← he j t ht]; exact h j t ht⟩

theorem Weak.add (ha : Weak A) (hb : Weak Z) : Weak (fun j t => A j t + Z j t) := by
  obtain ⟨U,V,hU,hV,h⟩ := ha
  obtain ⟨X,Y,hX,hY,g⟩ := hb
  refine ⟨_,_,hU.add hX,hV.add hY,?_⟩
  intro j t ht
  convert (h j t ht).add (g j t ht) using 1
  · ext s; simp [mul_add]
  · ring

theorem Weak.mul (ha : Weak A) (hb : Stable Z) : Weak (fun j t => A j t * Z j t) := by
  obtain ⟨U,V,hU,hV,h⟩ := ha
  refine ⟨_,_,hU.mul hb.val,(hV.mul hb.val).add (hU.mul hb.bound),?_⟩
  intro j t ht
  convert (h j t ht).mul (hb.diff j t ht).hasDerivAt using 1
  · ext s; simp [mul_assoc]
  · ring

theorem Weak.primitive (ha : Weak A)
    (hd : ∀ j t, t ∈ timeSet → HasDerivAt (Z j) (A j t) t) :
    Limited (fun j t => (Z j t - Z j 0) / j.ρ) := by
  obtain ⟨U,V,⟨C,hc,hU⟩,⟨M,hm,hV⟩,h⟩ := ha
  refine ⟨2*C+M*2,by positivity,?_⟩
  intro j t ht
  have H (s) (hs : s ∈ timeSet) :
      HasDerivAt (fun r => U j r - Z j r / j.ρ) (V j s) s := by
    have d := ((h j s hs).sub (hd j s hs)).div_const j.ρ
    convert d using 1
    · ext r; simp [div_eq_mul_inv]; have := j.rpos; field_simp
    · have := j.rpos; field_simp; ring
  have E := time_error H (hV j) ht
  dsimp only; rw [sub_div]
  have h0 : (0:ℝ) ∈ timeSet := ⟨le_rfl,by norm_num⟩
  rw [abs_le] at E ⊢
  have H1 := abs_le.mp (hU j t ht)
  have H2 := abs_le.mp (hU j 0 h0)
  constructor <;> linarith [mul_le_mul_of_nonneg_left ht.2 hm]

def Trace.atUV (j : Trace B) (t : ℝ) := uv (j.γ t)
def Trace.coord (j : Trace B) (d : Bool) (t : ℝ) := axis d (j.atUV t)
def Trace.logV (j : Trace B) (d : Bool) (t : ℝ) := if d then j.γ t 3 else j.γ t 2
def Trace.speed (j : Trace B) (d : Bool) (t : ℝ) := Real.exp (j.logV d t)
def Trace.label (j : Trace B) (d : Bool) := if d then -j.a else j.a

theorem Trace.hB (j : Trace B) : 0 < B := (abs_nonneg _).trans_lt j.ha

theorem Trace.angle (j : Trace B) (d : Bool) : |j.label d| < B := by
  cases d <;> simp [label,j.ha]

theorem Trace.speed_bounds (j : Trace B) (d : Bool) {t : ℝ} (ht : t ∈ timeSet) :
    9/10*Real.exp (j.label d) ≤ j.speed d t ∧ j.speed d t ≤ 11/10*Real.exp (j.label d) := by
  cases d
  · exact (j.traj.speed j.adm.gentle ht).1
  · exact (j.traj.speed j.adm.gentle ht).2

theorem Trace.coord_bounds (j : Trace B) (d : Bool) {t : ℝ} (ht : t ∈ timeSet) :
    9/10*Real.exp (j.label d)*t ≤ j.coord d t ∧ j.coord d t ≤ 11/10*Real.exp (j.label d)*t := by
  cases d
  · exact (j.traj.position j.adm.gentle ht).1
  · exact (j.traj.position j.adm.gentle ht).2

theorem Trace.min_speed (j : Trace B) (d : Bool) {t : ℝ} (ht : t ∈ timeSet) :
    9/10*Real.exp (-B) ≤ j.speed d t :=
  le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_lt.mp (j.angle d)).1.le)
    (by norm_num)) (j.speed_bounds d ht).1

theorem Trace.max_speed (j : Trace B) (d : Bool) {t : ℝ} (ht : t ∈ timeSet) :
    j.speed d t ≤ 2*Real.exp B := by
  linarith [(j.speed_bounds d ht).2,Real.exp_lt_exp.mpr (abs_lt.mp (j.angle d)).2,Real.exp_pos B]

theorem Trace.coord_d (j : Trace B) (d : Bool) {t : ℝ} (ht : t ∈ timeSet) :
    HasDerivAt (j.coord d) (j.speed d t) t := by
  cases d
  · exact (j.traj.dx ht).1
  · exact (j.traj.dx ht).2.1

theorem Trace.log_d (j : Trace B) (d : Bool) {t : ℝ} (ht : t ∈ timeSet) :
    HasDerivAt (j.logV d)
      (-2 * pd d (optical j.i.pol j.i.pot) (j.atUV t) * j.speed d t) t := by
  cases d
  · exact (j.traj.dx ht).2.2.1
  · exact (j.traj.dx ht).2.2.2

theorem stable_speed (B : ℝ) (d : Bool) : Stable (B := B) (fun j => j.speed d) := by
  have hv : Limited (B := B) (fun j => j.speed d) := by
    refine ⟨2*Real.exp B,by positivity,fun j t ht => ?_⟩
    rw [abs_of_pos (show 0 < j.speed d t from Real.exp_pos _)]
    exact j.max_speed d ht
  have hl : Limited (B := B) (fun j t =>
      -2 * pd d (optical j.i.pol j.i.pot) (j.atUV t) * j.speed d t) := by
    refine ⟨1/32,by norm_num,fun j t ht => ?_⟩
    have H := (engine_bounds j.adm.gentle (j.traj.mem _ ht)).2
    cases d
    · exact H.1
    · exact H.2
  exact stable_of hv (hv.mul hl) fun j _ ht => (j.log_d d ht).exp

theorem stable_inv_speed (B : ℝ) (d : Bool) :
    Stable (B := B) (fun j t => (j.speed d t)⁻¹) :=
  (stable_speed B d).inv (by positivity : 0 < 9/10*Real.exp (-B)) fun j _ ht =>
    j.min_speed d ht

theorem Controlled.pull {F : Fields B} (h : Controlled F) :
    Stable (B := B) (fun j t => F j.i (j.atUV t)) :=
  stable_of h.val.pull
    (((h.deriv false).val.pull.mul (stable_speed B false).val).add
      ((h.deriv true).val.pull.mul (stable_speed B true).val))
    fun j _ ht => j.traj.along ht (h.smooth j.i)

theorem stable_coord (B : ℝ) (d : Bool) : Stable (B := B) (fun j => j.coord d) :=
  (slow_axis d (B := B) (f := id) contDiff_id).control.pull

theorem stable_beam (B : ℝ) : Stable (B := B) (fun j => j.J) := by
  have H (j : Trace B) (t) (ht : t ∈ timeSet) := j.beam.bounds (j.adm.tides j.traj) ht
  apply stable_of (Z := fun j => j.K) ⟨3,by norm_num,fun j t ht => (H j t ht).1⟩
    ⟨2,by norm_num,fun j t ht => ?_⟩ (fun j => j.beam.dj)
  have h := abs_le.mp (H j t ht).2.1
  rw [abs_le]
  constructor <;> linarith

theorem weak_osc {φ φ' : Paths B} (hw : Stable Z)
    (hd : ∀ j t, t ∈ timeSet → HasDerivAt (φ j) (φ' j t) t) :
    Weak (fun j t => j.i.ε * (Z j t * φ' j t) * Real.cos (φ j t / j.i.h)) := by
  have hs : Limited (fun j t => Real.sin (φ j t / j.i.h)) :=
    ⟨1,zero_le_one,fun _ _ _ => Real.abs_sin_le_one _⟩
  refine ⟨_,_,hw.val.mul hs,hw.bound.mul hs,?_⟩
  intro j t ht
  convert (((hw.diff _ _ ht).hasDerivAt.mul ((hd j t ht).div_const j.i.h).sin).const_mul j.ρ)
    using 1
  · unfold Trace.ρ
    have := j.i.ah.1
    field_simp
    ring

theorem stable_env (B : ℝ) (d : Bool) :
    Stable (B := B) (fun j t => envelope B (j.coord d t)) :=
  (slow_axis (B := B) d (envelope_smooth B)).control.pull

theorem weak_single (B : ℝ) (d : Bool) (n : ℝ) (hn : 0 < n) :
    Weak (B := B) (fun j t => j.i.ε * envelope B (j.coord d t) *
      Real.cos (n * osc B j.i.h (j.coord d t))) := by
  have H := (((stable_coord B d).mul (stable_env B d)).mul
    (stable_inv_speed B d)).mul (stable_const n⁻¹)
  have Hd (j : Trace B) (t) (ht : t ∈ timeSet) :
      HasDerivAt (fun s => n * theta B (j.coord d s))
        (n * (deriv (theta B) (j.coord d t) * j.speed d t)) t :=
    ((((theta_smooth B).differentiable (by simp) _).hasDerivAt.comp t
      (j.coord_d d ht))).const_mul n
  apply (weak_osc H Hd).congr
  intro j t ht
  have hs : 0 < j.speed d t := Real.exp_pos _
  have he := carrier_cancel B (j.coord d t)
  unfold carrier at he
  dsimp only [osc]
  rw [mul_div_assoc]
  congr 2
  field_simp
  exact he

theorem weak_main (B : ℝ) (d : Bool) :
    Weak (B := B) (fun j t => j.i.mainTerm d (j.atUV t)) := by
  apply ((weak_single B d 1 zero_lt_one).mul (slow_amp B).control.pull).congr
  intro j t _
  simp [Packet.mainTerm,leading,Trace.coord,Trace.atUV]

theorem weak_harmonic (B : ℝ) (d : Bool) :
    Weak (B := B) (fun j t => harmonic B j.i.ε j.i.h (j.coord d t)) := by
  have H := ((stable_eps B).mul (stable_env B d)).mul (slow_recip B d).control.pull
  apply ((weak_single B d 2 (by norm_num)).mul H).congr
  intro j t _
  simp only [Trace.coord,Trace.atUV,harmonic,avg]
  ring

theorem Fine.weak {F : Fields B} (hf : Fine F) :
    Weak (B := B) (fun j t => F j.i (j.atUV t)) :=
  weak_of (Uniform.pull hf)

theorem weak_log (B : ℝ) (d : Bool) :
    Weak (B := B) (fun j t => -2 * pd d (optical j.i.pol j.i.pot) (j.atUV t) * j.speed d t) := by
  have hw := (weak_main B d).add (fine_pol B d).weak
  have hg := (weak_harmonic B d).add (fine_flow B d).weak
  apply (((hg.add (hw.mul (stable_const 2))).mul (stable_const (-2))).mul
    (stable_speed B d)).congr
  intro j t ht
  have H : pd d (optical j.i.pol j.i.pot) (j.atUV t) =
      j.i.flow d (j.atUV t) + 2 * pd d j.i.pol (j.atUV t) := by
    rw [← j.i.flow_eq d (t := j.atUV t) (j.traj.in_square ht)]
    have h := optical_grad ((controlled_pol B).smooth j.i) ((controlled_pot B).smooth j.i) (j.atUV t)
    cases d
    · exact h.left
    · exact h.right
  simp only [H,Trace.coord]
  ring

theorem log_est (B : ℝ) (d : Bool) :
    Limited (B := B) (fun j t => (j.logV d t - j.label d) / j.ρ) := by
  apply ((weak_log B d).primitive (Z := fun j => j.logV d) (fun j _ ht => j.log_d d ht)).congr
  intro j t _
  cases d <;> simp [Trace.logV,j.traj.init,seed,Trace.label]

theorem speed_est (B : ℝ) (d : Bool) :
    Limited (B := B) (fun j t => (j.speed d t - Real.exp (j.label d)) / j.ρ) := by
  obtain ⟨C,hc,h⟩ := log_est B d
  refine ⟨2*Real.exp B*C,by positivity,?_⟩
  intro j t ht
  have aux (x y : ℝ) (hx : Real.exp x ≤ 2*Real.exp B) :
      Real.exp x - Real.exp y ≤ 2*Real.exp B * |x-y| := by
    have H := Real.add_one_le_exp (y-x)
    rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at H
    linarith [mul_le_mul (le_abs_self (x-y)) hx (Real.exp_pos x).le (abs_nonneg _)]
  have H := aux (j.logV d t) (j.label d) (j.max_speed d ht)
  have H' := aux (j.label d) (j.logV d t) (by
    linarith [Real.exp_lt_exp.mpr (abs_lt.mp (j.angle d)).2, Real.exp_pos B])
  rw [abs_sub_comm] at H'
  have h1 := h j t ht
  rw [abs_div,abs_of_pos j.rpos,div_le_iff₀ j.rpos] at h1
  dsimp only [Trace.speed]
  rw [abs_div,abs_of_pos j.rpos,div_le_iff₀ j.rpos,abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left h1 (Real.exp_pos B).le]

theorem coord_est (B : ℝ) (d : Bool) :
    Limited (B := B) (fun j t => (j.coord d t - Real.exp (j.label d)*t)/j.ρ) := by
  obtain ⟨C,hc,h⟩ := speed_est B d
  refine ⟨2*C,by positivity,fun j t ht => ?_⟩
  have D (s) (hs : s ∈ timeSet) :
      HasDerivAt (fun y => j.coord d y - Real.exp (j.label d)*y)
        (j.speed d s - Real.exp (j.label d)) s := by
    convert (j.coord_d d hs).sub ((hasDerivAt_id' s).const_mul (Real.exp (j.label d))) using 1; ring
  have H := time_error D (D := C*j.ρ) (fun s hs => by
    have H := h j s hs
    rwa [abs_div,abs_of_pos j.rpos,div_le_iff₀ j.rpos] at H) ht
  have h0 : j.coord d 0 = 0 := by cases d <;> simp [Trace.coord,Trace.atUV,j.traj.init,seed,axis,uv]
  rw [h0,mul_zero,sub_zero,sub_zero] at H
  dsimp only
  rw [abs_div,abs_of_pos j.rpos,div_le_iff₀ j.rpos]
  linarith [H.trans (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hc j.rpos.le))]

theorem log_coord_est (B : ℝ) (d : Bool) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (j : Trace B) t, t ∈ timeSet → onset B < j.coord d t →
      |theta B (j.coord d t) - (j.label d + Real.log t)| ≤ C*j.ρ := by
  obtain ⟨C,hc,h⟩ := log_est B d
  refine ⟨C,hc,?_⟩
  intro j t ht hx
  have h0 : j.coord d 0 = 0 := by cases d <;> simp [Trace.coord,Trace.atUV,j.traj.init,seed,axis,uv]
  have hp := (onset_pos B).trans hx
  have ht' : 0 < t := ht.1.lt_of_ne (by intro e; rw [← e,h0] at hp; exact lt_irrefl _ hp)
  have hb (s) (hs : s ∈ timeSet) :
      j.speed d s ∈ Icc (Real.exp (j.label d-C*j.ρ)) (Real.exp (j.label d+C*j.ρ)) := by
    have H := h j s hs
    rw [abs_div,abs_of_pos j.rpos,div_le_iff₀ j.rpos,abs_le] at H
    constructor <;> apply Real.exp_le_exp.mpr <;> linarith
  have H := time_growth (fun _ hs => j.coord_d d hs) hb ht
  rw [h0,sub_zero] at H
  have hl := Real.log_le_log (mul_pos (Real.exp_pos _) ht') H.1
  have hu := Real.log_le_log hp H.2
  rw [Real.log_mul (Real.exp_pos _).ne' ht'.ne',Real.log_exp] at hl hu
  rw [theta,raised_eq (onset_pos B) hx.le,abs_le]
  constructor <;> linarith

def Trace.phase (j : Trace B) (d : Bool) (s : ℝ) := osc B j.i.h (j.coord d s)
def Trace.beat (j : Trace B) (s : ℝ) := Real.cos (j.phase false s - j.phase true s)

theorem beat_est (B : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (j : Trace B) t, t ∈ timeSet →
    onset B < j.coord false t → onset B < j.coord true t →
    |j.beat t - Real.cos (2*j.a/j.i.h)| ≤ C*j.i.ε := by
  obtain ⟨C,hc,h⟩ := log_coord_est B false
  obtain ⟨D,hd,g⟩ := log_coord_est B true
  refine ⟨C+D+1,by positivity,?_⟩
  intro j t ht hu hv
  obtain ⟨x,_,he⟩ := increment Real.hasDerivAt_cos (2*j.a/j.i.h) (j.phase false t - j.phase true t)
  rw [Trace.beat,he,abs_mul,abs_neg]
  apply (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one x)).trans
  have H := abs_le.mp (h j t ht hu)
  have G := abs_le.mp (g j t ht hv)
  simp only [Trace.label,↓reduceIte,reduceCtorEq,Trace.ρ] at H G
  rw [Trace.phase,Trace.phase,osc,osc,← sub_div,← sub_div,abs_div,abs_of_pos j.i.ah.1,
    div_le_iff₀ j.i.ah.1,abs_le]
  have e := mul_pos j.pos j.i.ah.1
  constructor <;> linarith

def Trace.arg (j : Trace B) (d : Bool) (s : ℝ) := raised (onset B) (j.coord d s)

theorem stable_arg (B : ℝ) (d : Bool) : Stable (B := B) (fun j => j.arg d) :=
  (slow_axis d (B := B) (raised_smooth (onset B))).control.pull

theorem sum_cancel (B x y X Y : ℝ) (hx : 0 < X) (hy : 0 < Y) :
    let u := raised (onset B) x
    let v := raised (onset B) y
    (envelope B x * envelope B y * (u*v) * (X*v+Y*u)⁻¹) *
      (deriv (theta B) x*X + deriv (theta B) y*Y) = envelope B x * envelope B y := by
  by_cases ha : onset B < x
  · by_cases hb : onset B < y
    · simp only [raised_eq (onset_pos B) ha.le,raised_eq (onset_pos B) hb.le,theta_deriv ha,
        theta_deriv hb]
      have := (onset_pos B).trans ha
      have := (onset_pos B).trans hb
      field_simp
    · simp [envelope_zero (le_of_not_gt hb)]
  · simp [envelope_zero (le_of_not_gt ha)]

/-! ## Separation of the sum and difference phases -/

theorem weak_sum (B : ℝ) :
    Weak (B := B) (fun j t => j.i.ε * (envelope B (j.coord false t) * envelope B (j.coord true t)) *
      Real.cos (j.phase false t + j.phase true t)) := by
  have hp := onset_pos B
  have H := ((stable_speed B false).mul (stable_arg B true)).add
    ((stable_speed B true).mul (stable_arg B false))
  have hi := H.inv (by positivity : 0 < 9/10*Real.exp (-B)*(onset B/2)) (by
    intro j s hs
    exact le_add_of_le_of_nonneg
      (mul_le_mul (j.min_speed false hs) (raised_min hp _) (by positivity) (Real.exp_pos _).le)
      (mul_nonneg (Real.exp_pos _).le (raised_pos hp _).le))
  have hw := (((stable_env B false).mul (stable_env B true)).mul
    ((stable_arg B false).mul (stable_arg B true))).mul hi
  have hd (j : Trace B) (d : Bool) (t) (ht : t ∈ timeSet) :
      HasDerivAt (fun s => theta B (j.coord d s))
        (deriv (theta B) (j.coord d t) * j.speed d t) t :=
    ((theta_smooth B).differentiable (by simp) _).hasDerivAt.comp t (j.coord_d d ht)
  apply (weak_osc hw (φ := fun j s => theta B (j.coord false s) + theta B (j.coord true s))
    (fun j t ht => (hd j false t ht).add (hd j true t ht))).congr
  intro j t _
  simp only [Trace.arg,Trace.phase,osc,add_div]
  rw [sum_cancel _ _ _ _ _ (show 0 < j.speed false t from Real.exp_pos _)
    (show 0 < j.speed true t from Real.exp_pos _)]

theorem weak_mixed_pol (B : ℝ) :
    Weak (B := B) (fun j t => du (dv j.i.pol) (j.atUV t)) := by
  have hw (d) := (weak_main B d).add (fine_pol B d).weak
  have hs (d) : Stable (B := B) (fun j t => safeSlope B j.i.ε (j.coord d t)) :=
    (show Slow (B := B) (fun i t => safeSlope B i.ε (axis d t)) from
      ⟨_,joint_slope B d,rfl⟩).control.pull
  have hr : Stable (B := B) (fun j t => -(4 * safeR B j.i.ε (j.atUV t))⁻¹) :=
    (show Slow (B := B) (fun i t => -(4 * safeR B i.ε t)⁻¹) from
      ⟨_,((contDiff_const.mul (joint_safe B)).inv fun _ =>
        (mul_pos (by norm_num) (safe_pos ..)).ne').neg,rfl⟩).control.pull
  apply ((((hw false).mul (hs true)).add ((hw true).mul (hs false))).mul hr).congr
  intro j t ht
  have hm : j.atUV t ∈ square B := j.traj.in_square ht
  simp only [pd,Trace.coord,axis,↓reduceIte,reduceCtorEq,j.i.wave.mixed_eq j.i.small hm,
    (j.i.small.slope_local hm.1).self_of_nhds,(j.i.small.slope_local hm.2).self_of_nhds]
  ring

theorem fine_product (B : ℝ) : Fine (B := B) (fun i z =>
    du i.pol z * dv i.pol z - i.mainTerm false z * i.mainTerm true z) := by
  have h := ((fine_pol B false).mul ((controlled_pol B).deriv true).val).add
    ((fine_pol B true).mul (main_uniform B false))
  unfold Fine at *
  exact h.congr fun _ _ _ => by simp only [pd,↓reduceIte,reduceCtorEq]; ring

def Trace.strength (j : Trace B) (t : ℝ) :=
  j.speed false t * j.speed true t * j.J t *
    (envelope B (j.coord false t) * envelope B (j.coord true t)) *
    amp B j.i.ε (j.atUV t)^2

def Trace.focus (j : Trace B) (t : ℝ) := 2*j.i.ε^2 * j.strength t * j.beat t

theorem weak_focus (B : ℝ) : Weak (B := B) (fun j t =>
    tidal (optical j.i.pol j.i.pot) (j.γ t) * j.J t + j.focus t) := by
  have ha := (slow_amp B).control.pull
  have H := (weak_sum B).mul ((((stable_eps B).mul ha).mul ha).mul (stable_const (1/2)))
  have H' := ((((weak_mixed_pol B).mul (stable_const 2)).add
    (((fine_product B).weak.add H).mul (stable_const (-1)))).mul
    (((stable_speed B false).mul (stable_speed B true)).mul (stable_beam B))).mul (stable_const 4)
  apply H'.congr
  intro j t ht
  have hm : j.atUV t ∈ square B := j.traj.in_square ht
  have htide : tidal (optical j.i.pol j.i.pot) (j.γ t) =
      4 * j.speed false t * j.speed true t *
        (-(du j.i.pol (j.atUV t) * dv j.i.pol (j.atUV t)) +
          2 * du (dv j.i.pol) (j.atUV t)) := by
    rw [← j.i.qmix hm]; rfl
  have he := Real.two_mul_cos_mul_cos (j.phase false t) (j.phase true t)
  have hl (d) : j.i.mainTerm d (j.atUV t) =
      j.i.ε * envelope B (j.coord d t) * Real.cos (j.phase d t) * amp B j.i.ε (j.atUV t) := rfl
  rw [htide,hl,hl,Trace.focus,Trace.strength,Trace.beat]
  rw [show Real.cos (j.phase false t - j.phase true t) = _ from eq_sub_of_add_eq he.symm]
  ring

theorem Trace.coord_cont (j : Trace B) (d : Bool) : Continuous (j.coord d) := by
  cases d
  · exact (continuous_apply 0).comp j.traj.cont
  · exact (continuous_apply 1).comp j.traj.cont

theorem Trace.focus_cont (j : Trace B) : Continuous j.focus := by
  have h (d : Bool) : Continuous (j.phase d) :=
    ((theta_smooth B).continuous.comp (j.coord_cont d)).div_const _
  have ha := ((slow_amp B).smooth j.i).continuous.comp (uv_smooth.continuous.comp j.traj.cont)
  have h₁ := (envelope_smooth B).continuous.comp (j.coord_cont false)
  have h₂ := (envelope_smooth B).continuous.comp (j.coord_cont true)
  have hu : Continuous (j.speed false) := ((continuous_apply 2).comp j.traj.cont).rexp
  have hv : Continuous (j.speed true) := ((continuous_apply 3).comp j.traj.cont).rexp
  exact (continuous_const.mul ((((hu.mul hv).mul j.beam.cj).mul
    (h₁.mul h₂)).mul (ha.pow 2))).mul (Real.continuous_cos.comp ((h false).sub (h true)))

theorem focus_est (B : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : Trace B) t, t ∈ timeSet →
    |j.J t - t + primitive (primitive j.focus) t| ≤ C * j.ρ := by
  have H := (weak_focus B).primitive (Z := fun j t => j.K t + primitive j.focus t)
    (fun j t ht => (j.beam.dk _ ht).add (primitive_deriv j.focus_cont _))
  obtain ⟨C,hc,h⟩ := H
  refine ⟨2*C,by positivity,?_⟩
  intro j t ht
  have hd (s) (hs : s ∈ timeSet) :
      HasDerivAt (fun y => j.J y-y+primitive (primitive j.focus) y)
        (j.K s-1+primitive j.focus s) s :=
    ((j.beam.dj s hs).sub (hasDerivAt_id' s)).add
      (primitive_deriv (continuous_iff_continuousAt.mpr fun y =>
        (primitive_deriv j.focus_cont y).continuousAt) _)
  have E := time_error hd (D := C*j.ρ) (fun s hs => by
    have H := h j s hs
    rw [abs_div,abs_of_pos j.rpos,div_le_iff₀ j.rpos,j.beam.k0] at H
    simpa [primitive,sub_eq_add_neg,add_right_comm] using H) ht
  simp only [j.beam.j0,primitive,integral_same,sub_zero,add_zero] at E
  unfold primitive
  linarith [E.trans (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hc j.rpos.le))]

/-! ## A common interval where both incoming envelopes equal one -/

def late (B : ℝ) := 1 / (2*Real.exp B^2)
theorem late_pos (B : ℝ) : 0 < late B := by unfold late; positivity

def window (B : ℝ) := Icc (13/20 * late B) (4/5 * late B)

theorem Trace.window (j : Trace B) (d : Bool) {t : ℝ} (ht : t ∈ timeSet)
    (hw : t ∈ GravityRipples.window B) : 2*onset B ≤ j.coord d t := by
  have he : Real.exp (-3*B) = (Real.exp B)⁻¹ ^ 3 := by
    rw [show -3*B = -(B+B+B) by ring,Real.exp_neg,Real.exp_add,Real.exp_add]
    ring
  apply le_trans _ (j.coord_bounds d ht).1
  apply le_trans _ (mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (abs_lt.mp (j.angle d)).1.le) (by norm_num)) hw.1
    (mul_nonneg (by norm_num) (late_pos B).le) (by positivity))
  rw [onset,he,Real.exp_neg,late]
  field_simp
  norm_num

theorem Trace.strength_nonneg (j : Trace B) {t : ℝ} (ht : t ∈ timeSet) :
    0 ≤ j.strength t := by
  have H := (j.beam.bounds (j.adm.tides j.traj) ht).2.2.1
  have hj : 0 ≤ j.J t := (mul_nonneg (by norm_num) ht.1).trans H
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
    (Real.exp_pos _).le) hj) (mul_nonneg (envelope_mem ..).1 (envelope_mem ..).1)) (sq_nonneg _)

theorem strength_min (B : ℝ) : ∃ m : ℝ, 0 < m ∧ ∀ (j : Trace B) t, t ∈ timeSet →
    t ∈ window B → m ≤ j.strength t := by
  obtain ⟨C,hc,h⟩ := (slow_safe B).val
  have hm := late_pos B
  refine ⟨(9/10*Real.exp (-B))*(9/10*Real.exp (-B))*(late B/2)*(C+1)⁻¹,by positivity,?_⟩
  intro j t ht hw
  have he : (C+1)⁻¹ ≤ amp B j.i.ε (j.atUV t)^2 := by
    have hp := safe_pos B j.i.ε (j.atUV t)
    rw [amp,inv_pow,Real.sq_sqrt hp.le]
    apply one_div_le_one_div_of_le hp _ |>.trans_eq (one_div _) |>.trans' (one_div _).symm.le
    exact ((le_abs_self _).trans (h j.i _ (j.traj.in_square ht))).trans (le_add_of_nonneg_right zero_le_one)
  have hj : late B / 2 ≤ j.J t := by
    linarith [(j.beam.bounds (j.adm.tides j.traj) ht).2.2.1,hw.1]
  rw [Trace.strength,envelope_one (j.window false ht hw),envelope_one (j.window true ht hw),
    one_mul,mul_one]
  have hu := j.min_speed false ht
  have hv := j.min_speed true ht
  have H : 0 < j.speed false t := Real.exp_pos _
  have H' : 0 < j.speed true t := Real.exp_pos _
  have hj' : 0 < j.J t := (half_pos hm).trans_le hj
  gcongr

variable {η τ z : ℝ}

theorem window_integral {F : ℝ → ℝ} {m c : ℝ} (hf : Continuous F) (hm : 0 < m)
    (hz : 9/10*m ≤ z) (hn : ∀ s ∈ Icc (0:ℝ) z, 0 ≤ F s)
    (hl : ∀ s ∈ Icc (13/20*m) (4/5*m), c ≤ F s) :
    (3/200)*m^2*c ≤ primitive (primitive F) z := by
  have H (G : ℝ → ℝ) (hg : Continuous G) (a b t C : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
      (hb : b ≤ t) (hn : ∀ s ∈ Icc 0 t, 0 ≤ G s) (hl : ∀ s ∈ Icc a b, C ≤ G s) :
      (b-a)*C ≤ primitive G t := by
    have h := integral_mono_on (μ := MeasureTheory.volume) hab intervalIntegrable_const
      (hg.intervalIntegrable ..) hl
    rw [integral_const,smul_eq_mul] at h
    exact h.trans (integral_mono_interval ha hab hb
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
        hn _ (Ioc_subset_Icc_self hs)) (hg.intervalIntegrable ..))
  have hc : Continuous (primitive F) :=
    continuous_iff_continuousAt.mpr fun y => (primitive_deriv hf y).continuousAt
  rw [show 3/200*m^2*c = (9/10*m-4/5*m)*((4/5*m-13/20*m)*c) by ring]
  exact H _ hc _ _ _ _ (by positivity) (by linarith) hz
    (fun s hs => integral_nonneg hs.1 fun y hy => hn _ ⟨hy.1,hy.2.trans hs.2⟩)
    (fun _ hs => H F hf _ _ _ _ (by positivity) (by linarith) hs.1
      (fun y hy => hn y ⟨hy.1,hy.2.trans (hs.2.trans hz)⟩) hl)

theorem primitive_scale (c : ℝ) (F : ℝ → ℝ) :
    primitive (fun t => c*F t) = fun t => c*primitive F t := by
  ext t
  simp [primitive,integral_const_mul]

theorem signed_focus (hη : 0 < η) (B : ℝ) :
    ∃ e m : ℝ, 0 < e ∧ 0 < m ∧ ∀ (j : Trace B), j.i.ε < e → ∀ z ∈ timeSet,
      9/10 * late B ≤ z → ∀ τ : ℝ, |τ| = 1 → η ≤ τ * Real.cos (2*j.a/j.i.h) →
      m * j.i.ε^2 ≤ τ * primitive (primitive j.focus) z := by
  obtain ⟨C,hc,h⟩ := beat_est B
  obtain ⟨D,hd,g⟩ := strength_min B
  have hL := late_pos B
  refine ⟨η/(2*C),3/200*late B^2*(D*η),by positivity,by positivity,?_⟩
  intro j he z hz hl τ hτ hs
  have aux (t : ℝ) (ht : t ∈ timeSet) (hu : onset B < j.coord false t)
      (hv : onset B < j.coord true t) : η/2 ≤ τ * j.beat t := by
    have H := h j t ht hu hv
    have hm : |τ*(j.beat t - Real.cos (2*j.a/j.i.h))| ≤ C*j.i.ε := by
      rw [abs_mul,hτ,one_mul]; exact H
    rw [lt_div_iff₀ (by positivity)] at he
    linarith [(abs_le.mp hm).1]
  have hn (t) (ht : t ∈ Icc (0:ℝ) z) : 0 ≤ τ*j.focus t := by
    have ht' : t ∈ timeSet := ⟨ht.1,ht.2.trans hz.2⟩
    rcases le_or_gt (j.coord false t) (onset B) with hu|hu
    · simp [Trace.focus,Trace.strength,envelope_zero hu]
    rcases le_or_gt (j.coord true t) (onset B) with hv|hv
    · simp [Trace.focus,Trace.strength,envelope_zero hv]
    rw [Trace.focus,mul_left_comm τ]
    exact mul_nonneg (mul_nonneg (by positivity) (j.strength_nonneg ht'))
      ((half_pos hη).le.trans (aux t ht' hu hv))
  have hw (t) (ht : t ∈ window B) : D*η*j.i.ε^2 ≤ τ*j.focus t := by
    have ht' : t ∈ timeSet := ⟨by linarith [ht.1],by linarith [ht.2,hz.2]⟩
    have H (d) : onset B < j.coord d t := by linarith [onset_pos B,j.window d ht' ht]
    have hbeat := aux t ht' (H false) (H true)
    rw [Trace.focus,mul_left_comm τ]
    calc
      _ = 2*j.i.ε^2*D*(η/2) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (g j t ht' ht) (by positivity)) hbeat
        (by positivity) (mul_nonneg (by positivity) (j.strength_nonneg ht'))
  have H := window_integral (continuous_const.mul j.focus_cont) hL hl hn hw
  change _ ≤ primitive (primitive (fun t => τ*j.focus t)) z at H
  rw [primitive_scale,primitive_scale] at H
  linarith

variable {σ r s : ℝ}

/-! ## Comparison at equal affine length -/

def Trace.elapsed (j : Trace B) (z : ℝ) :=
  ∫ t in (0:ℝ)..z, (boost j.i.pol j.a j.b (j.γ t))⁻¹

def Match (j : Trace B) (z r : ℝ) : Prop :=
  z ∈ timeSet ∧ r ∈ timeSet ∧ j.elapsed z = frequency j.a j.b * r

theorem Trace.elapsed_d (j : Trace B) (z : ℝ) :
    HasDerivAt j.elapsed (boost j.i.pol j.a j.b (j.γ z))⁻¹ z :=
  clock_deriv (Γ := fun _ => j.γ) j.traj j.adm.pol 1 j.b z

theorem exp_pol (B c : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (j : Trace B) t, t ∈ timeSet →
    |Real.exp (c*j.i.pol (j.atUV t))-1| ≤ M*j.i.h := by
  have H : Tiny (B := B) (fun i z => c*i.pol z) := by
    have h := (tiny_pol B).mul (uni_const c)
    unfold Tiny at *
    exact h.congr fun _ _ _ => by ring
  obtain ⟨M,hm,h⟩ := H.exp_sub
  exact ⟨M,hm,fun j _ ht => by
    have he := h j.i _ (j.traj.in_square ht)
    rw [abs_div,abs_of_pos j.i.ah.1,div_le_iff₀ j.i.ah.1] at he
    exact he⟩

theorem clock_error (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : Trace B) z r, Match j z r → |z-r| ≤ C*j.i.h := by
  obtain ⟨M,hm,h⟩ := exp_pol B (-2)
  refine ⟨2*M,by positivity,?_⟩
  intro j z r hr
  let N := frequency j.a j.b
  have hn : 0 < N := freq_pos ..
  have D (t : ℝ) (_ : t ∈ timeSet) :
      HasDerivAt (fun y => j.elapsed y / N - y)
        (Real.exp (-2*j.i.pol (j.atUV t))-1) t := by
    convert ((j.elapsed_d t).div_const N).sub (hasDerivAt_id' t) using 1
    · rw [boost_inv,neg_mul]
      exact (congrArg (· - 1) (mul_div_cancel_left₀ _ hn.ne')).symm
  have H := time_error D (h j) hr.1
  have h0 : j.elapsed 0 = 0 := by simp [Trace.elapsed]
  rw [h0,zero_div,sub_zero,sub_zero,hr.2.2,mul_div_cancel_left₀ _ hn.ne',abs_sub_comm] at H
  linarith [H.trans (mul_le_mul_of_nonneg_left hr.1.2 (mul_nonneg hm j.i.ah.1.le))]

theorem Trace.label_le (j : Trace B) (d : Bool) : Real.exp (j.label d) ≤ Real.exp B :=
  Real.exp_le_exp.mpr (abs_lt.mp (j.angle d)).2.le

theorem Trace.rho_le (j : Trace B) : j.ρ ≤ j.i.h :=
  mul_le_of_le_one_left j.i.ah.1.le j.i.ae.2

theorem coord_match (B : ℝ) (d : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : Trace B) z r, Match j z r →
      |j.coord d z - Real.exp (j.label d)*r| ≤ C*j.i.h := by
  obtain ⟨M,hm,h⟩ := coord_est B d
  obtain ⟨D,hd,g⟩ := clock_error B
  refine ⟨M+Real.exp B*D,by positivity,?_⟩
  intro j z r hr
  have H := h j z hr.1
  rw [abs_div,abs_of_pos j.rpos,div_le_iff₀ j.rpos] at H
  have G := g j z r hr
  apply (abs_sub_le _ (Real.exp (j.label d)*z) _).trans
  rw [← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _),add_mul,mul_assoc]
  exact add_le_add (H.trans (mul_le_mul_of_nonneg_left j.rho_le hm))
    (mul_le_mul (j.label_le d) G (abs_nonneg _) (Real.exp_pos _).le)

theorem speed_match (B : ℝ) (d : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : Trace B) z, z ∈ timeSet →
      |boost j.i.pol j.a j.b (j.γ z) * j.speed d z -
        (frequency j.a j.b)⁻¹ * Real.exp (j.label d)| ≤ C*j.i.h := by
  obtain ⟨C,hc,h⟩ := speed_est B d
  obtain ⟨D,hd,g⟩ := exp_pol B 2
  refine ⟨D*(2*Real.exp B)+C,by positivity,?_⟩
  intro j z hz
  have H := h j z hz
  rw [abs_div,abs_of_pos j.rpos,div_le_iff₀ j.rpos] at H
  have G := g j z hz
  let N := frequency j.a j.b
  have hn : 0 < N := freq_pos ..
  have he : boost j.i.pol j.a j.b (j.γ z) * j.speed d z -
      (frequency j.a j.b)⁻¹ * Real.exp (j.label d) =
      ((Real.exp (2*j.i.pol (j.atUV z))-1) * j.speed d z +
        (j.speed d z - Real.exp (j.label d))) / N := by
    unfold boost Trace.atUV N; ring
  rw [he,abs_div,abs_of_pos hn]
  apply (div_le_self (abs_nonneg _) (freq_ge _ _)).trans
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_pos (show 0 < j.speed d z from Real.exp_pos _),add_mul,
    mul_right_comm D]
  exact add_le_add (mul_le_mul G (j.max_speed d hz) (Real.exp_pos _).le
    (mul_nonneg hd j.i.ah.1.le)) (H.trans (mul_le_mul_of_nonneg_left j.rho_le hc))

theorem pos_vel_match (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : Trace B) (σ z r : ℝ), |σ| = 1 → Match j z r →
      ‖rayPoint σ j.b z (j.γ z) - initialPath σ j.a j.b r‖ +
      ‖boost j.i.pol j.a j.b (j.γ z) • tangent σ (j.γ z) - launch σ j.a j.b‖ ≤ C*j.i.h := by
  obtain ⟨A,hA,ha⟩ := coord_match B false
  obtain ⟨D,hD,hd⟩ := coord_match B true
  obtain ⟨E,hE,he⟩ := clock_error B
  obtain ⟨F,hF,hf⟩ := speed_match B false
  obtain ⟨G,hG,hg⟩ := speed_match B true
  obtain ⟨H,hH,hh⟩ := exp_pol B 2
  refine ⟨(A+D+E)+(F+G+H+1),by positivity,?_⟩
  intro j σ z r hσ hm
  have ht := j.i.ah.1
  have help (a b : ℝ) (h : a ≤ b) := mul_le_mul_of_nonneg_right h ht.le
  rw [add_mul]
  apply add_le_add
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro k
    rw [Real.norm_eq_abs]
    fin_cases k
    · exact (ha j z r hm).trans (help _ _ (by linarith))
    · exact (hd j z r hm).trans (help _ _ (by linarith))
    · simp [rayPoint,initialPath]; positivity
    · change |σ*z-σ*r| ≤ _
      rw [← mul_sub,abs_mul,hσ,one_mul]
      exact (he j z r hm).trans (help _ _ (by linarith))
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro k
    rw [Real.norm_eq_abs]
    fin_cases k
    · exact (hf j z hm.1).trans (help _ _ (by linarith))
    · exact (hg j z hm.1).trans (help _ _ (by linarith))
    · simp [tangent,launch]; positivity
    · change |boost j.i.pol j.a j.b (j.γ z)*σ - (frequency j.a j.b)⁻¹ * σ| ≤ _
      rw [← sub_mul,abs_mul,hσ,mul_one,boost,← one_div,← sub_div,abs_div,abs_of_pos (freq_pos ..)]
      exact (div_le_self (abs_nonneg _) (freq_ge ..)).trans
        ((hh j z hm.1).trans (help _ _ (by linarith)))

theorem scale_lip (hs : Small B ε) (hu : u ∈ domain B) (hv : v ∈ domain B) :
    |lineScale B ε u - lineScale B ε v| ≤ |u-v| := by
  have H := (convex_Icc (edge B) (4*Real.exp B)).norm_image_sub_le_of_norm_deriv_le
    (f := lineScale B ε) (C := 1) (fun x _ => (scale_hd B ε x).differentiableAt)
    (fun x hx => by
      have h := hs.slope hx.2
      rw [Real.norm_eq_abs,abs_of_nonneg (le_trans (by norm_num) h.1)]; exact h.2) hv hu
  simpa [Real.norm_eq_abs] using H

theorem scale_max (hs : Small B ε) (hu : u ∈ domain B) : lineScale B ε u ≤ 4*Real.exp B := by
  rcases le_total u 0 with h|h
  · rw [scale_eq ε (h.trans (onset_pos B).le)]; exact hu.2
  have H := scale_lip hs hu (show (0:ℝ) ∈ domain B from ⟨(edge_neg B).le,by positivity⟩)
  rw [scale_eq ε (onset_pos B).le,sub_zero,sub_zero,abs_of_nonneg h] at H
  exact (le_abs_self _).trans (H.trans hu.2)

def Trace.refR (j : Trace B) (r : ℝ) :=
  radius B j.i.ε (Real.exp j.a*r) (Real.exp (-j.a)*r)

def Trace.curR (j : Trace B) (t : ℝ) := rad B j.i.ε (j.atUV t)

theorem Trace.ref_mem (j : Trace B) (d : Bool) (hr : r ∈ timeSet) :
    Real.exp (j.label d) * r ∈ domain B := by
  have he := Real.exp_pos B
  refine ⟨(edge_neg B).le.trans (mul_nonneg (Real.exp_pos _).le hr.1),?_⟩
  linarith [mul_le_mul (j.label_le d) hr.2 hr.1 he.le]

theorem Trace.ref_bounds (j : Trace B) (hr : r ∈ timeSet) :
    j.refR r ∈ Icc (0:ℝ) (4*Real.exp B) := by
  have hu : Real.exp j.a*r ∈ domain B := j.ref_mem false hr
  have hv : Real.exp (-j.a)*r ∈ domain B := j.ref_mem true hr
  rw [refR,radius]
  have hz := hr.1
  constructor
  · linarith [j.i.small.lower (by positivity) hu.2,j.i.small.lower (by positivity) hv.2,
      mul_nonneg (Real.exp_pos j.a).le hz,mul_nonneg (Real.exp_pos (-j.a)).le hz]
  · linarith [scale_max j.i.small hu,scale_max j.i.small hv]

theorem Trace.cur_bounds (j : Trace B) (hz : z ∈ timeSet) :
    j.curR z ∈ Icc (z/2) (4*Real.exp B) := by
  have h := j.traj.in_square hz
  have H := radius_lower j.i.small j.traj j.adm.gentle hz
  constructor
  · change z/2 ≤ rad B j.i.ε (uv (j.γ z))
    linarith [mul_le_mul_of_nonneg_right (Real.one_le_cosh j.a) hz.1,hz.1]
  · have hu := scale_max j.i.small h.1
    have hv := scale_max j.i.small h.2
    unfold curR rad Trace.atUV radius
    linarith

theorem radius_match (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : Trace B) z r, Match j z r →
      |j.curR z - j.refR r| ≤ C*j.i.h := by
  obtain ⟨M,hm,h⟩ := coord_match B false
  obtain ⟨N,hn,g⟩ := coord_match B true
  refine ⟨(M+N)/2,by positivity,?_⟩
  intro j z r hr
  have H := j.traj.in_square hr.1
  have u : |lineScale B j.i.ε (j.γ z 0) - lineScale B j.i.ε (Real.exp j.a*r)| ≤ M*j.i.h :=
    (scale_lip j.i.small H.1 (j.ref_mem false hr.2.1)).trans (h j z r hr)
  have v : |lineScale B j.i.ε (j.γ z 1) - lineScale B j.i.ε (Real.exp (-j.a)*r)| ≤ N*j.i.h :=
    (scale_lip j.i.small H.2 (j.ref_mem true hr.2.1)).trans (g j z r hr)
  rw [abs_le] at u v ⊢
  unfold Trace.curR Trace.refR Trace.atUV rad uv radius
  dsimp
  constructor <;> linarith

theorem cosh_bound {a : ℝ} (ha : |a| < B) : Real.cosh a ≤ Real.exp B := by
  obtain ⟨hu,hv⟩ := abs_lt.mp ha
  rw [Real.cosh_eq]
  linarith [Real.exp_lt_exp.mpr hv,Real.exp_lt_exp.mpr (show -a < B by linarith)]

theorem Trace.late_time (j : Trace B) (hz : z ∈ timeSet) (hs : 1/2 ≤ j.elapsed z) :
    9/10 * late B ≤ z := by
  have H : j.elapsed z ≤ 11/10 * frequency j.a j.b*z :=
    (clock_bound (Γ := fun _ => j.γ) j.traj j.adm.pol j.adm.faint 1 j.b hz).2
  have hb : frequency j.a j.b ≤ Real.exp B ^ 2 := by
    rw [sq]
    exact mul_le_mul (cosh_bound j.ha) (cosh_bound j.hb) (Real.cosh_pos _).le (Real.exp_pos _).le
  rw [late,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hb hz.1]

def Trace.W (j : Trace B) := Real.cosh j.a * Real.cosh j.b ^ 2
def Trace.realArea (j : Trace B) (z : ℝ) := j.W * (j.curR z * j.J z)
def Trace.refArea (j : Trace B) (r : ℝ) := j.W * (j.refR r * r)

theorem Trace.W_bounds (j : Trace B) : j.W ∈ Icc (1:ℝ) (Real.exp B ^ 3) := by
  unfold W
  constructor
  · exact one_le_mul_of_one_le_of_one_le (Real.one_le_cosh _) (one_le_pow₀ (Real.one_le_cosh _))
  · rw [show Real.exp B^3 = Real.exp B * Real.exp B^2 by ring]
    exact mul_le_mul (cosh_bound j.ha)
      (pow_le_pow_left₀ (Real.cosh_pos _).le (cosh_bound j.hb) _) (sq_nonneg _) (Real.exp_pos _).le

def cap (B : ℝ) := Real.exp B^3 * (4*Real.exp B*3)

theorem Trace.area_bounds (j : Trace B) (hr : Match j z r) :
    j.realArea z ∈ Icc (0:ℝ) (cap B) ∧ j.refArea r ∈ Icc (0:ℝ) (cap B) := by
  have H := j.cur_bounds hr.1
  have E := j.ref_bounds hr.2.1
  have K := j.beam.bounds (j.adm.tides j.traj) hr.1
  have ha : 0 ≤ j.W := zero_le_one.trans j.W_bounds.1
  have hc : 0 ≤ j.curR z := (div_nonneg hr.1.1 (by norm_num : (0:ℝ) ≤ 2)).trans H.1
  have hj : 0 ≤ j.J z := (mul_nonneg (by norm_num) hr.1.1).trans K.2.2.1
  have ht := hr.2.1.1
  have he := E.1
  exact ⟨⟨mul_nonneg ha (mul_nonneg hc hj),mul_le_mul j.W_bounds.2
    (mul_le_mul H.2 ((le_abs_self _).trans K.1) hj (by positivity)) (mul_nonneg hc hj)
    (by positivity)⟩,
    ⟨mul_nonneg ha (mul_nonneg he ht),mul_le_mul j.W_bounds.2
      (mul_le_mul E.2 (by linarith [hr.2.1.2]) ht (by positivity)) (mul_nonneg he ht)
      (by positivity)⟩⟩

/-! ## Transfer of the signed beam estimate to the distance gap -/

theorem area_error (B : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (j : Trace B) z r, Match j z r →
    |j.refArea r - j.realArea z - j.W*j.curR z*primitive (primitive j.focus) z| ≤ C*j.i.h := by
  obtain ⟨A,ha,h⟩ := focus_est B
  obtain ⟨D,hd,g⟩ := radius_match B
  obtain ⟨M,hm,m⟩ := clock_error B
  refine ⟨Real.exp B^3 * (D*2+4*Real.exp B*(A+M))+1,by positivity,?_⟩
  intro j z r hr
  have H : |r-j.J z-primitive (primitive j.focus) z| ≤ (A+M)*j.i.h := by
    have h1 := (h j z hr.1).trans (mul_le_mul_of_nonneg_left j.rho_le ha)
    have h2 := m j z r hr
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  rw [show j.refArea r - j.realArea z - j.W*j.curR z*primitive (primitive j.focus) z =
    j.W * ((j.refR r - j.curR z)*r + j.curR z*(r-j.J z-primitive (primitive j.focus) z)) by
      unfold Trace.refArea Trace.realArea; ring,abs_mul,abs_of_nonneg (zero_le_one.trans j.W_bounds.1)]
  have H1 : |(j.refR r-j.curR z)*r| ≤ D*j.i.h*2 := by
    rw [abs_mul,abs_sub_comm,abs_of_nonneg hr.2.1.1]
    exact mul_le_mul (g j z r hr) hr.2.1.2 hr.2.1.1 (mul_nonneg hd j.i.ah.1.le)
  have H2 : |j.curR z*(r-j.J z-primitive (primitive j.focus) z)| ≤
      4*Real.exp B*((A+M)*j.i.h) := by
    have hv := j.cur_bounds hr.1
    rw [abs_mul,abs_of_nonneg ((div_nonneg hr.1.1 (by norm_num : (0:ℝ) ≤ 2)).trans hv.1)]
    exact mul_le_mul hv.2 H (abs_nonneg _) (by positivity)
  apply (mul_le_mul j.W_bounds.2 ((abs_add_le ..).trans (add_le_add H1 H2))
    (abs_nonneg _) (by positivity)).trans
  linarith [j.i.ah.1]

def margin (B m ε : ℝ) := late B/4 * m * ε^2

theorem margin_pos (B : ℝ) {m : ℝ} (hm : 0 < m) (he : 0 < ε) : 0 < margin B m ε := by
  have := late_pos B
  unfold margin; positivity

theorem signed_area (B : ℝ) (hη : 0 < η) :
    ∃ e m C : ℝ, 0 < e ∧ 0 < m ∧ 0 < C ∧ ∀ (j : Trace B), j.i.ε < e →
      C*j.i.h < margin B m j.i.ε → ∀ z r, Match j z r → 1/2 ≤ j.elapsed z →
      ∀ τ : ℝ, |τ| = 1 → η ≤ τ * Real.cos (2*j.a/j.i.h) →
        margin B m j.i.ε < τ * (j.refArea r-j.realArea z) := by
  obtain ⟨e,m,he,hm,h⟩ := signed_focus hη B
  obtain ⟨C,hc,g⟩ := area_error B
  refine ⟨e,m/2,C,he,half_pos hm,hc,?_⟩
  intro j hε hh z r hr hs τ hτ ha
  have ht := j.late_time hr.1 hs
  have H := h j hε z hr.1 ht τ hτ ha
  have hR : late B / 4 ≤ j.W * j.curR z := by
    have hc := (j.cur_bounds hr.1).1
    exact le_trans (by linarith [late_pos B] : late B / 4 ≤ j.curR z)
      (le_mul_of_one_le_left (by linarith [late_pos B]) j.W_bounds.1)
  have H' := mul_le_mul hR H (by positivity) (le_trans (div_nonneg (late_pos B).le
    (by norm_num : (0:ℝ) ≤ 4)) hR)
  have E := g j z r hr
  have he' : |τ*(j.refArea r - j.realArea z -
      j.W*j.curR z*primitive (primitive j.focus) z)| ≤ C*j.i.h := by
    rw [abs_mul,hτ,one_mul]; exact E
  unfold margin at *
  linarith [(abs_le.mp he').1]

def distanceGap (B q : ℝ) := q / (2*Real.sqrt (cap B)+1)

theorem distanceGap_pos (B : ℝ) {q : ℝ} (hq : 0 < q) : 0 < distanceGap B q :=
  div_pos hq (by positivity)

theorem root_gap {q x y : ℝ} (hq : 0 < q) (hx : x ∈ Icc (0:ℝ) (cap B))
    (hy : y ∈ Icc (0:ℝ) (cap B)) (he : q < y-x) :
    Real.sqrt x + distanceGap B q < Real.sqrt y := by
  have hd := distanceGap_pos B hq
  have hm : distanceGap B q * (2*Real.sqrt (cap B)+1) = q := div_mul_cancel₀ _ (by positivity)
  have H := Real.sqrt_le_sqrt hx.2
  have H' := Real.sqrt_le_sqrt hy.2
  by_contra! h
  have hu : Real.sqrt y - Real.sqrt x ≤ distanceGap B q := by linarith
  have hv := mul_le_mul hu (show Real.sqrt y + Real.sqrt x ≤ 2*Real.sqrt (cap B)+1 by linarith)
    (by positivity) hd.le
  nlinarith [Real.sq_sqrt hx.1,Real.sq_sqrt hy.1]
/-! ## The two assertions -/

/-- The characteristic waves exist, give exact smooth vacuum metrics and have uniform
bounds in the fixed chart. The common smooth limit has nonzero Ricci curvature. -/
theorem crossing_vacua (B : ℝ) (hB : 0 < B) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      Lorentz B (background B ε) ∧ FlatStart B (background B ε) ∧
      (∀ p ∈ slab B, ricci (background B ε) 0 0 p =
        ε ^ 2 * envelope B (p 0) ^ 2 / radius B ε (p 0) (p 1)) ∧
      0 < ricci (background B ε) 0 0 ![1, 1, 0, 0] ∧
      ∀ h ∈ Set.Ioc (0 : ℝ) 1,
        (∃ P G : Profile, Wave B ε h P G) ∧
        ∀ P G : Profile, Wave B ε h P G →
          Lorentz B (ripple B ε P G) ∧ FlatStart B (ripple B ε P G) ∧
          (∀ p ∈ slab B, ∀ i j : Fin 4, ricci (ripple B ε P G) i j p = 0) ∧
          MetricBounds B h C (ripple B ε P G) (background B ε) := by
  obtain ⟨e,he,hsmall⟩ := eventually_small B
  obtain ⟨C,hc,hc'⟩ := packet_bounds B
  refine ⟨min e 1,lt_min he zero_lt_one,C,hc,?_⟩
  intro ε hε
  have hs := hsmall ε ⟨hε.1,lt_of_lt_of_le hε.2 (min_le_left ..)⟩
  obtain ⟨hl,hf,hr,hp⟩ := hs.background_geometry hB hε.1
  refine ⟨hl,hf,hr,hp,?_⟩
  intro h hh
  refine ⟨wave_exists hs hh.1,?_⟩
  intro P G hw
  obtain ⟨hl,hf,hv⟩ := hw.geometry hs
  refine ⟨hl,hf,hv,?_⟩
  obtain ⟨w,sw,eq,est⟩ := field_exists B ε h
  let i : Packet B := ⟨ε,h,hs,⟨hε.1.le,hε.2.le.trans (min_le_right ..)⟩,hh,w,sw,eq,est⟩
  exact bounds_transfer (fun _ hp => hw.metric_local i.wave hs hp) (hc' i)

/-- Exact vacuum examples on arbitrarily large fixed sky patches. Rays and velocities
converge at rate h, while opposite distance errors persist on explicit stripes of scale h
simultaneously throughout the second half of the affine interval. -/
theorem crossing_distance_stripes (B η : ℝ) (hB : 0 < B) (hη : 0 < η) (hη' : η < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧
    ∃ d : ℝ, 0 < d ∧ ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧
    Lorentz B (background B ε) ∧ FlatStart B (background B ε) ∧
    0 < ricci (background B ε) 0 0 ![1, 1, 0, 0] ∧
    ∃ F : Fan, Rays B (background B ε) F ∧
      (∀ σ a b : ℝ, Direction B σ a b → ∀ z ∈ Set.Icc (0 : ℝ) 2,
        (F.clock σ a b z / 2) ^ 2 ≤ distanceSq (background B ε) F σ a b z) ∧
      ∀ h ∈ Set.Ioo (0 : ℝ) h₀,
        ∃ P G : Profile, Wave B ε h P G ∧
          Lorentz B (ripple B ε P G) ∧ FlatStart B (ripple B ε P G) ∧
          (∀ p ∈ slab B, ∀ i j : Fin 4, ricci (ripple B ε P G) i j p = 0) ∧
          MetricBounds B h C (ripple B ε P G) (background B ε) ∧
          ∃ H : Fan, Rays B (ripple B ε P G) H ∧
            (∀ σ a b : ℝ, Direction B σ a b → ∀ z ∈ Set.Icc (0 : ℝ) 2,
              (H.clock σ a b z / 2) ^ 2 ≤ distanceSq (ripple B ε P G) H σ a b z) ∧
            ∀ σ a b : ℝ, Direction B σ a b →
              ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ z r : ℝ,
                AtLength H σ a b s z → AtLength F σ a b s r →
                  ‖H.pos σ a b z - F.pos σ a b r‖ +
                    ‖H.vel σ a b z - F.vel σ a b r‖ ≤ C * h ∧
                  (1 / 2 ≤ s → η ≤ Real.cos (2 * a / h) →
                    Real.sqrt (distanceSq (ripple B ε P G) H σ a b z) + d <
                      Real.sqrt (distanceSq (background B ε) F σ a b r)) ∧
                  (1 / 2 ≤ s → Real.cos (2 * a / h) ≤ -η →
                    Real.sqrt (distanceSq (background B ε) F σ a b r) + d <
                      Real.sqrt (distanceSq (ripple B ε P G) H σ a b z)) := by
  have hstripe : η ∈ Set.Ioo (0 : ℝ) 1 := ⟨hη, hη'⟩
  obtain ⟨δ,hδ,adm⟩ := admissible_small B
  obtain ⟨e,m,M,he,hm,hM,gap⟩ := signed_area B hstripe.1
  obtain ⟨r₀,hr₀,small⟩ := eventually_small B
  obtain ⟨C₁,hC₁,metrics⟩ := packet_bounds B
  obtain ⟨C₂,hC₂,rays⟩ := pos_vel_match B
  obtain ⟨ε,hε,hu⟩ := exists_between
    (lt_min (lt_min hδ he) (lt_min hr₀ (zero_lt_one : (0:ℝ) < 1)))
  obtain ⟨⟨hεδ,hεe⟩,hεr,hε1⟩ := (show (ε < δ ∧ ε < e) ∧ ε < r₀ ∧ ε < 1 by
    simpa only [lt_min_iff] using hu)
  have hs := small ε ⟨hε,hεr⟩
  obtain ⟨hl,hf,_,hp⟩ := hs.background_geometry hB hε
  have hd := margin_pos B hm hε
  let h₀ := min (min δ 1) (margin B m ε / M)
  have hh₀ : 0 < h₀ := lt_min (lt_min hδ zero_lt_one) (div_pos hd hM)
  have hb : h₀ ≤ 1 := (min_le_left ..).trans (min_le_right ..)
  let C := max C₁ C₂
  refine ⟨ε,hε,C,lt_max_of_lt_left hC₁,distanceGap B (margin B m ε),distanceGap_pos B hd,
    h₀,hh₀,hb,hl,hf,hp,straight,hs.straight_rays,fun _ _ _ ha _ hz => hs.straight_lower ha hz,?_⟩
  intro h hh
  obtain ⟨w,hw,eq,est⟩ := field_exists B ε h
  let i : Packet B := ⟨ε,h,hs,⟨hε.le,hε1.le⟩,⟨hh.1,hh.2.le.trans hb⟩,w,hw,eq,est⟩
  have ha := adm i hε hεδ (hh.2.trans_le ((min_le_left ..).trans (min_le_left ..)))
  obtain ⟨Γ,hΓ⟩ := ha.family hB
  obtain ⟨hl',hf',hr'⟩ := i.wave.geometry hs
  refine ⟨i.pol,i.pot,i.wave,hl',hf',hr',?_,rayFan Γ i.pol,ha.rays hΓ,
    fun _ _ _ hd _ hz => ha.lower hΓ hd hz,?_⟩
  · intro p hps j
    obtain ⟨hval,hfst,hsnd⟩ := metrics i p hps j
    have hle : C₁ ≤ C := le_max_left ..
    exact ⟨hval.trans (mul_le_mul_of_nonneg_right hle hh.1.le),
      fun k => (hfst k).trans hle,fun k l => (hsnd k l).trans (div_le_div_of_nonneg_right hle hh.1.le)⟩
  intro σ a b hdir s _ z r hz hr
  have ht := hΓ _ hdir.2.1
  obtain ⟨J,K,hJ⟩ := beam_exists ht ha.smooth (ha.tides ht)
  let j : Trace B := ⟨i,hε,ha,a,b,hdir.2.1,hdir.2.2,Γ a,ht,J,K,hJ⟩
  have hj : j.elapsed z = s := hz.2
  have hmatch : Match j z r := ⟨hz.1,hr.1,hj.trans hr.2.symm⟩
  have hσ : |σ| = 1 := by rcases hdir.1 with rfl | rfl <;> norm_num
  refine ⟨(rays j σ z r hσ hmatch).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) hh.1.le),?_⟩
  have hlh : M*h < margin B m ε := by
    rw [mul_comm]
    exact (lt_div_iff₀ hM).mp (hh.2.trans_le (min_le_right ..))
  have he := gap j hεe hlh z r hmatch
  have h₁ : distanceSq (ripple B ε i.pol i.pot) (rayFan Γ i.pol) σ a b z = j.realArea z :=
    ha.area hΓ hdir hJ hz.1
  have h₂ : distanceSq (background B ε) straight σ a b r = j.refArea r :=
    hs.straight_distance hdir hr.1
  rw [h₁,h₂]
  obtain ⟨hc,hb'⟩ := j.area_bounds hmatch
  constructor
  · intro ht hcos
    apply root_gap hd hc hb'
    simpa only [one_mul] using he (hj.symm ▸ ht) 1 (by norm_num) (by rwa [one_mul])
  · intro ht hcos
    apply root_gap hd hb' hc
    have H : η ≤ -1 * Real.cos (2*j.a/j.i.h) := by
      change η ≤ -1 * Real.cos (2*a/h)
      linarith
    simpa only [neg_one_mul,neg_sub] using he (hj.symm ▸ ht) (-1) (by norm_num) H

end GravityRipples
