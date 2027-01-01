module
public import Mathlib
public import WaveGroups
@[expose] public section
noncomputable section

namespace WavesFull

open MeasureTheory WaveGroups

/-- Spatial coordinates divided by the side length of the physical box. -/
abbrev Torus := UnitAddTorus (Fin 3)

/-- All integer Fourier indices, including the initially empty modes. -/
abbrev Mode := Fin 3 → ℤ

/-- Convert the library's integer triples to the indices of the torus Fourier basis. -/
def modeIndex (v : ℤ × ℤ × ℤ) : Mode := ![v.1, v.2.1, v.2.2]

/-- Squared physical frequency at an arbitrary Fourier index. -/
def omega (L : ℝ) (m : Mode) : ℝ := freqSq L (m 0, m 1, m 2)

/-- Normalized Haar measure on the three-dimensional torus. -/
def boxMeasure : Measure Torus :=
  Measure.pi (fun _ : Fin 3 => (AddCircle.haarAddCircle : Measure UnitAddCircle))

/-- Fourier amplitudes of the rescaled field u(t,y) = L^(3/2) ψ(t,Ly). -/
def amplitude (f : C(Torus, ℂ)) : Mode → ℂ :=
  UnitAddTorus.mFourierCoeff (fun y : Torus => f y)

/-- The trigonometric polynomial with the prescribed finite list of amplitudes. -/
def polynomialWave {d : ℕ} (k : Fin d → ℤ × ℤ × ℤ) (x : Fin d → ℂ) :
    C(Torus, ℂ) :=
  ∑ i, x i • UnitAddTorus.mFourier (modeIndex (k i))

/-- The pointwise cubic nonlinearity, with no projection. -/
def fullCubic (f : C(Torus, ℂ)) : C(Torus, ℂ) := f * star f * f

/-- Time regularity and locally summable bounds on the weighted Fourier squares
of the field and its time derivative. Every smooth space-time solution has these bounds. -/
def Regular (L : ℝ) (u : ℝ → C(Torus, ℂ)) : Prop :=
  ContDiff ℝ 1 u ∧
  ∀ t : ℝ, ∃ b : Mode → ℝ, Summable b ∧
    ∀ s ∈ Set.Ioo (t - 1) (t + 1), ∀ m : Mode,
      (1 + omega L m) *
        (‖amplitude (u s) m‖ ^ 2 + ‖amplitude (deriv u s) m‖ ^ 2) ≤ b m

/-- The global unprojected Schrödinger equation in spatial Fourier coordinates.
The equation is imposed at every lattice point, with the actual pointwise cubic. -/
def SolvesFull {d : ℕ} (k : Fin d → ℤ × ℤ × ℤ) (L lam : ℝ)
    (x : Fin d → ℂ) (u : ℝ → C(Torus, ℂ)) : Prop :=
  u 0 = polynomialWave k x ∧ Regular L u ∧
  ∀ (t : ℝ) (m : Mode),
    amplitude (deriv u t) m =
      -Complex.I * ((omega L m : ℂ) * amplitude (u t) m +
        (coupling L lam : ℂ) * amplitude (fullCubic (u t)) m)

/-- One term of the squared H¹ distance from the free wave. -/
def errorTerm {d : ℕ} (k : Fin d → ℤ × ℤ × ℤ) (L : ℝ)
    (u : ℝ → C(Torus, ℂ)) (x : Fin d → ℂ) (t : ℝ) (m : Mode) : ℝ :=
  (1 + omega L m) *
    ‖amplitude (u t - polynomialWave k (freeWave k L t x)) m‖ ^ 2

/-- Comparison energy with the full Fourier sum and the spatial interaction integral. -/
def fullError {d : ℕ} (k : Fin d → ℤ × ℤ × ℤ) (L lam : ℝ)
    (u : ℝ → C(Torus, ℂ)) (x : Fin d → ℂ) (t : ℝ) : ℝ :=
  (∑' m : Mode, errorTerm k L u x t m) +
    coupling L lam / 2 * ∫ y, ‖u t y‖ ^ 4 ∂boxMeasure

/-- Absolute intensity change at a single arbitrary lattice point. -/
def changeTerm (u : ℝ → C(Torus, ℂ)) (t : ℝ) (m : Mode) : ℝ :=
  |‖amplitude (u t) m‖ ^ 2 - ‖amplitude (u 0) m‖ ^ 2|

/-- Sum of absolute intensity changes over the entire lattice. -/
def fullChange (u : ℝ → C(Torus, ℂ)) (t : ℝ) : ℝ :=
  ∑' m : Mode, changeTerm u t m

/-- Maximum comparison energy on the observation interval. -/
def fullPeakError {d : ℕ} (k : Fin d → ℤ × ℤ × ℤ) (L lam : ℝ)
    (U : (Fin d → ℂ) → ℝ → C(Torus, ℂ)) (T : ℝ) (x : Fin d → ℂ) : ℝ :=
  sSup (fullError k L lam (U x) x '' Set.Icc (0 : ℝ) T)

/-- Maximum total absolute intensity change on the observation interval. -/
def fullPeakChange {d : ℕ} (U : (Fin d → ℂ) → ℝ → C(Torus, ℂ))
    (T : ℝ) (x : Fin d → ℂ) : ℝ :=
  sSup (fullChange (U x) '' Set.Icc (0 : ℝ) T)

/-- Proposition rate. Four matching modes force zero two-sided initial derivative
of each mean intensity for the projected dynamics. -/
theorem initial_mean_rate {d : ℕ} (hd : 0 < d) (k : Fin d → ℤ × ℤ × ℤ)
    (L lam : ℝ) (hL : 0 < L) (hlam : 0 < lam) (hk : Function.Injective k)
    (hw : ∀ i, freqSq L (k i) ≤ 1)
    (U : (Fin d → ℂ) → ℝ → Fin d → ℂ)
    (hu : ∀ x, Solves k L lam x (U x))
    (n : Fin d → ℝ) (P : Measure (Fin d → ℂ))
    (hn : ∀ i, 0 ≤ n i) (hS : 0 < varianceSum n)
    (hP : IsProbabilityMeasure P) (hm : Matches 4 n P) :
    ∀ i : Fin d,
      (∀ t : ℝ, Integrable (fun x => ‖U x t i‖ ^ 2) P) ∧
      HasDerivAt (fun t : ℝ => ∫ x, ‖U x t i‖ ^ 2 ∂P) 0 0 := by
  sorry

/-- Theorem full. Both protection estimates for any regular global solution family.
The fixed-time measurability hypothesis on the originally listed coefficients follows
from the H¹ continuous dependence cited in Burq–Gérard–Tzvetkov (2005), pp. 2–3. -/
theorem full_protection {d : ℕ} (hd : 0 < d) (k : Fin d → ℤ × ℤ × ℤ)
    (L lam : ℝ) (hL : 0 < L) (hlam : 0 < lam) (hk : Function.Injective k)
    (hw : ∀ i, freqSq L (k i) ≤ 1)
    (U : (Fin d → ℂ) → ℝ → C(Torus, ℂ))
    (hu : ∀ x, SolvesFull k L lam x (U x))
    (hmeas : ∀ (t : ℝ) (i : Fin d),
      Measurable (fun x => amplitude (U x t) (modeIndex (k i))))
    (n : Fin d → ℝ) (P : Measure (Fin d → ℂ))
    (hn : ∀ i, 0 ≤ n i) (hS : 0 < varianceSum n)
    (hP : IsProbabilityMeasure P) (T : ℝ) (hT : 0 ≤ T) :
    (∀ x,
      (∀ t : ℝ, Summable (errorTerm k L (U x) x t) ∧
        Summable (changeTerm (U x) t)) ∧
      Continuous (fullError k L lam (U x) x) ∧
      Continuous (fullChange (U x))) ∧
    (Matches 4 n P →
      Integrable (fullPeakError k L lam U T) P ∧
      Integrable (fullPeakChange U T) P ∧
      (∫ x, fullPeakError k L lam U T x ∂P) ≤
        varianceSum n * rate L lam n * (1 + 2 * T) ^ 4 ∧
      (∫ x, fullPeakChange U T x ∂P) / (activeCount n : ℝ) ≤
        2 * (varianceSum n / (activeCount n : ℝ)) * Real.sqrt (rate L lam n) *
          (1 + 2 * T) ^ 2) ∧
    ∀ p : ℕ, 2 ≤ p → Matches (2 * p) n P →
      Integrable (fullPeakError k L lam U T) P ∧
      Integrable (fullPeakChange U T) P ∧
      (∫ x, fullPeakError k L lam U T x ∂P) ≤
        varianceSum n * evenBound p (rate L lam n) T ∧
      (∫ x, fullPeakChange U T x ∂P) / (activeCount n : ℝ) ≤
        2 * (varianceSum n / (activeCount n : ℝ)) *
          Real.sqrt (evenBound p (rate L lam n) T) := by
  sorry

end WavesFull
