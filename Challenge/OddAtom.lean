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

/-- A. Global existence and uniqueness, smoothness in time and continuity in the initial state. -/
theorem global_motion (L : ℝ) (hL : 0 < L) (U : Config n → ℝ) (hU : IsEnergy L U)
    (M : Atom n → ℝ) (hM : ∀ i, 0 < M i) :
    (∀ z : Phase n, Solves U M z (motion U M z) ∧
      (∀ q : ℝ → Phase n, Solves U M z q → q = motion U M z) ∧
      ContDiff ℝ ∞ (motion U M z)) ∧
    (∀ t : ℝ, Continuous (fun z : Phase n => motion U M z t)) := by
  sorry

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
  sorry

/-- C. For a fixed number of atoms in a fixed periodic box and at one temperature, agreement of the four measurements is equivalent to the specified pair energy up to a constant. This is the fixed-volume theorem; the infinite liquid is not treated in this file. -/
theorem one_odd_atom (L T m μ : ℝ) (hL : 0 < L) (hT : 0 < T)
    (hm : 0 < m) (hμ : 0 < μ) (hne : μ ≠ m)
    (U : Config n → ℝ) (hU : IsEnergy L U) (p : Vec → ℝ) (hp : IsPair L p) :
    readings L T m μ U = readings L T m μ (pairEnergy (n := n) p) ↔
      ∃ C : ℝ, ∀ x : Config n, U x = pairEnergy p x + C := by
  sorry

/-- D. In the same fixed box, the true liquid's data alone reconstruct the error for every trial pair law, with any uniform cosine approximations. -/
theorem reconstruct_error (L T m μ : ℝ) (hL : 0 < L) (hT : 0 < T)
    (hm : 0 < m) (hμ : 0 < μ) (hne : μ ≠ m)
    (U : Config n → ℝ) (hU : IsEnergy L U) (p : Vec → ℝ) (hp : IsPair L p) :
    Integrable (errorSq U p) (positions L T U) ∧
    (∃ c d : ℕ → Coeff, Approximates L p c ∧ Approximates L (curvatureSq p) d) ∧
    ∀ c d : ℕ → Coeff, Approximates L p c → Approximates L (curvatureSq p) d →
      Tendsto (fun l => estimate T m μ (readings L T m μ U) (c l) (d l))
        atTop (𝓝 (meanError L T U p)) := by
  sorry

/-- E. Every positive box size admits a three-atom energy, even under spatial inversion, with no pair representation. -/
theorem three_atom_example (L : ℝ) (hL : 0 < L) :
    ∃ U : Config 1 → ℝ, IsEnergy L U ∧ (∀ x : Config 1, U (-x) = U x) ∧
      ∀ p : Vec → ℝ, ¬ ∃ C : ℝ, ∀ x : Config 1, U x = pairEnergy p x + C := by
  sorry

end OddAtom
