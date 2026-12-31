module
public import Mathlib
@[expose] public section
noncomputable section

namespace MagneticHeat

open MeasureTheory Filter
open scoped Topology

/- Work on the real lift of the box of period 2π in each coordinate.
   Spatial averages are normalized to give the whole box mass one.
   The observation interval is [0,1]. For t > 1 the velocity and force
   are held at their terminal values. Euler is asserted for t ≤ 1. -/

/-- Temporal rate of wave n, starting at one. -/
def rate (n : ℕ) : ℝ := (n : ℝ) + 1

/-- Positive integer spatial frequency of wave n. -/
def freq (n : ℕ) : ℝ := rate n ^ 4

/-- Amplitude scale for the induced magnetic coefficient. -/
def weight (n : ℕ) : ℝ := 1 / Real.sqrt (rate n)

/-- Sine coefficient of vertical velocity. The constant term makes the
integral of this coefficient over the observation interval zero. -/
def speedCoeff (n : ℕ) (t : ℝ) : ℝ :=
  let a := rate n
  let s := a * max (1 - t) 0
  weight n * a / freq n * ((s - 1) * Real.exp (-s) + Real.exp (-a))

/-- Sine coefficient of the imposed vertical acceleration. -/
def forceCoeff (n : ℕ) (t : ℝ) : ℝ :=
  let a := rate n
  let s := a * max (1 - t) 0
  weight n * a ^ 2 / freq n * ((s - 2) * Real.exp (-s))

/-- Vertical speed at horizontal coordinate x. -/
def speed (t x : ℝ) : ℝ :=
  ∑' n : ℕ, speedCoeff n t * Real.sin (freq n * x)

/-- Vertical drive at horizontal coordinate x. -/
def drive (t x : ℝ) : ℝ :=
  ∑' n : ℕ, forceCoeff n t * Real.sin (freq n * x)

/-- The prescribed fluid velocity at (x,y,z). -/
def velocity (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (0, 0, speed t p.1)

/-- Body force per unit mass, with pressure identically zero. -/
def bodyForce (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (0, 0, drive t p.1)

/-- Incompressible forced Euler in shear coordinates. The two horizontal
components vanish and the vertical derivative is zero, giving div u = 0
and (u · ∇)u = 0. Thus the time derivative equals the body force.
Both fields are smooth before time one and continuous through time one.
At time one the spatial difference quotients at zero are unbounded. -/
theorem forced_euler :
    Continuous (fun w : ℝ × ℝ => speed w.1 w.2) ∧
    Continuous (fun w : ℝ × ℝ => drive w.1 w.2) ∧
    (∀ m : ℕ,
      ContDiffOn ℝ m (fun w : ℝ × (ℝ × ℝ × ℝ) => velocity w.1 w.2)
        {w | w.1 < 1} ∧
      ContDiffOn ℝ m (fun w : ℝ × (ℝ × ℝ × ℝ) => bodyForce w.1 w.2)
        {w | w.1 < 1}) ∧
    (∀ t : ℝ, Function.Periodic (speed t) (2 * Real.pi) ∧
      Function.Periodic (drive t) (2 * Real.pi) ∧
      ∀ x : ℝ, Summable (fun n => speedCoeff n t * Real.sin (freq n * x)) ∧
        Summable (fun n => forceCoeff n t * Real.sin (freq n * x))) ∧
    (∀ t : ℝ, t ≤ 1 → ∀ p : ℝ × ℝ × ℝ,
      HasDerivWithinAt (fun r => velocity r p) (bodyForce t p) (Set.Iic 1) t ∧
      HasDerivAt (fun z : ℝ => velocity t (p.1, p.2.1, z)) 0 p.2.2) ∧
    ∀ L δ : ℝ, 0 < L → 0 < δ → ∃ x ∈ Set.Ioo (0 : ℝ) δ,
      L * x < |speed 1 x - speed 1 0| := by
  sorry

/-- Position at time t of the particle at p at time s. -/
def path (s : ℝ) (p : ℝ × ℝ × ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1, p.2.2 + ∫ r in s..t, speed r p.1)

/-- Unique particle histories in both directions, with a uniform bound on
motion in time. The lifted maps preserve volume and have continuous
inverses obtained by reversing the times. -/
theorem particle_paths (s : ℝ) :
    (∀ p : ℝ × ℝ × ℝ, path s p s = p ∧
      (∀ t : ℝ, HasDerivAt (path s p) (velocity t (path s p t)) t) ∧
      ∀ t r : ℝ, dist (path s p t) (path s p r) ≤ 6 * |t - r|) ∧
    (∀ a b : ℝ, s ∈ Set.Icc a b → ∀ γ : ℝ → ℝ × ℝ × ℝ,
      ContinuousOn γ (Set.Icc a b) →
      (∀ t ∈ Set.Ioo a b, HasDerivAt γ (velocity t (γ t)) t) →
      Set.EqOn γ (path s (γ s)) (Set.Icc a b)) ∧
    ∀ t : ℝ, Continuous (fun p => path s p t) ∧
      MeasurePreserving (fun p => path s p t) volume volume ∧
      ∀ p : ℝ × ℝ × ℝ, path t (path s p t) s = p := by
  sorry

/-- Vertical magnetic component in the indicated cosine modes. -/
def vertical (b : ℕ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∑' n : ℕ, b n t * Real.cos (freq n * x)

/-- Magnetic field with constant first component and zero second component. -/
def magnetic (b : ℕ → ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1, 0, vertical b t p.1)

/-- The second component of the current, given by the sine series for
minus the horizontal derivative of the vertical magnetic component. -/
def current (b : ℕ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∑' n : ℕ, freq n * b n t * Real.sin (freq n * x)

/-- Fourier form of induction for the solenoidal field B = (1,0,β).
The cross product u × B is (0,speed,0), so only the vertical equation
∂t β = ∂x speed + η ∂xx β remains. The initial field is (1,0,0). -/
def IsInduction (η : ℝ) (b : ℕ → ℝ → ℝ) : Prop :=
  ∀ n : ℕ, b n 0 = 0 ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt (b n) (freq n * speedCoeff n t - η * freq n ^ 2 * b n t)
      (Set.Icc 0 1) t

/-- Magnetic coefficients obtained by the integrating factor formula. -/
def induced (η : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  let d := η * freq n ^ 2
  Real.exp (-d * t) * (∫ r in (0 : ℝ)..t,
    Real.exp (d * r) * (freq n * speedCoeff n r))

/-- Half the spatial mean of the squared magnetic magnitude in Fourier coordinates. -/
def energy (b : ℕ → ℝ → ℝ) (t : ℝ) : ℝ :=
  1 / 2 + (∑' n : ℕ, (b n t) ^ 2) / 4

/-- Contribution of one current mode to the heat on [0,1]. -/
def modeHeat (η : ℝ) (b : ℕ → ℝ → ℝ) (n : ℕ) : ℝ :=
  η * freq n ^ 2 / 2 * (∫ t in (0 : ℝ)..1, (b n t) ^ 2)

/-- Total resistive heat in Fourier coordinates. -/
def heat (η : ℝ) (b : ℕ → ℝ → ℝ) : ℝ :=
  ∑' n : ℕ, modeHeat η b n

/-- The explicit induction solution is unique in these modes for every
nonnegative resistance. Its energy and heat have uniform bounds.
At positive resistance even the current has a summable majorant uniform in time. -/
theorem induction_bounds (η : ℝ) (hη : 0 ≤ η) :
    IsInduction η (induced η) ∧
    (∀ b : ℕ → ℝ → ℝ, IsInduction η b →
      ∀ n : ℕ, Set.EqOn (b n) (induced η n) (Set.Icc 0 1)) ∧
    (∀ p : ℝ × ℝ × ℝ, magnetic (induced η) 0 p = (1, 0, 0)) ∧
    (∀ n : ℕ, IntervalIntegrable (fun t => (induced η n t) ^ 2)
      volume (0 : ℝ) 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      Summable (fun n => |induced η n t|) ∧
      Summable (fun n => (induced η n t) ^ 2) ∧
      energy (induced η) t ≤ 5 / 2) ∧
    (0 < η → ∃ M : ℕ → ℝ, Summable M ∧ ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      freq n * |induced η n t| ≤ M n) ∧
    Summable (modeHeat η (induced η)) ∧
    0 ≤ heat η (induced η) ∧ heat η (induced η) ≤ 17 / 4 := by
  sorry

/-- The entire motion returns every particle to its label and the ideal
induction field to its seed, with initial energy restored and zero heat. -/
theorem ideal_return :
    (∀ n : ℕ, induced 0 n 1 = 0) ∧
    (∀ p : ℝ × ℝ × ℝ, path 0 p 1 = p ∧ magnetic (induced 0) 1 p = (1, 0, 0)) ∧
    energy (induced 0) 1 = 1 / 2 ∧ heat 0 (induced 0) = 0 := by
  sorry

/-- Through all positive resistances tending to zero, the integrated heat
converges to the strictly positive number 1/84. -/
theorem heat_limit :
    Tendsto (fun η : ℝ => heat η (induced η)) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 84)) := by
  sorry

/-- Spatial mean square on a period, for a scalar depending only on x. -/
def meanSquare (f : ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..(2 * Real.pi), (f x) ^ 2) / (2 * Real.pi)

/-- At positive resistance the series solve the shear induction equation
pointwise before time one. The current is the indicated spatial derivative,
and the spectral energy and heat equal the ordinary spatial integral formulas. -/
theorem physical_laws (η : ℝ) (hη : 0 < η) :
    let b := induced η
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      Continuous (vertical b t) ∧ Continuous (current b t) ∧
      (∀ x : ℝ, HasDerivAt (vertical b t) (-current b t x) x) ∧
      energy b t = (1 + meanSquare (vertical b t)) / 2) ∧
    (∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x : ℝ, ∃ wx jx : ℝ,
      HasDerivAt (speed t) wx x ∧ HasDerivAt (current b t) jx x ∧
      HasDerivWithinAt (fun r => vertical b r x) (wx - η * jx) (Set.Icc 0 1) t) ∧
    IntervalIntegrable (fun t => meanSquare (current b t)) volume (0 : ℝ) 1 ∧
    heat η b = η * (∫ t in (0 : ℝ)..1, meanSquare (current b t)) := by
  sorry

end MagneticHeat
