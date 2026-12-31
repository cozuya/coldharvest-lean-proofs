module
public import Mathlib
@[expose] public section
noncomputable section

namespace WaveGroups

open MeasureTheory ProbabilityTheory

/-- Squared physical frequency of an integer wave vector on a box of side L. -/
def freqSq (L : ℝ) (m : ℤ × ℤ × ℤ) : ℝ :=
  (2 * Real.pi / L) ^ 2 *
    ((m.1 : ℝ) ^ 2 + (m.2.1 : ℝ) ^ 2 + (m.2.2 : ℝ) ^ 2)

/-- Cubic coupling in the orthonormal Fourier basis. -/
def coupling (L lam : ℝ) : ℝ := lam / L ^ 3

/-- The cubic convolution, retaining precisely the interactions with j - l + r = i
in wave-vector coordinates. -/
def cubic {d : ℕ} (k : Fin d → ℤ × ℤ × ℤ) (a : Fin d → ℂ) (i : Fin d) : ℂ :=
  ∑ j, ∑ l, ∑ r,
    if k j - k l + k r = k i then a j * star (a l) * a r else 0

/-- Global solution of the defocusing cubic Schrödinger equation projected to these
Fourier modes on a three-dimensional periodic box of side L. The initial vector is x. -/
def Solves {d : ℕ} (k : Fin d → ℤ × ℤ × ℤ) (L lam : ℝ) (x : Fin d → ℂ)
    (a : ℝ → Fin d → ℂ) : Prop :=
  a 0 = x ∧ ∀ (t : ℝ) (i : Fin d),
    HasDerivAt (fun s => a s i)
      (-Complex.I * ((freqSq L (k i) : ℂ) * a t i +
        (coupling L lam : ℂ) * cubic k (a t) i)) t

/-- Total wave intensity. -/
def mass {d : ℕ} (a : Fin d → ℂ) : ℝ := ∑ i, ‖a i‖ ^ 2

/-- The quartic Fourier sum, before multiplication by the coupling. -/
def quartic {d : ℕ} (k : Fin d → ℤ × ℤ × ℤ) (a : Fin d → ℂ) : ℝ :=
  ∑ i, (star (a i) * cubic k a i).re

/-- Total energy, including the defocusing interaction energy. -/
def energy {d : ℕ} (k : Fin d → ℤ × ℤ × ℤ) (L lam : ℝ) (a : Fin d → ℂ) : ℝ :=
  (∑ i, freqSq L (k i) * ‖a i‖ ^ 2) + coupling L lam / 2 * quartic k a

/-- Free Schrödinger evolution from x. -/
def freeWave {d : ℕ} (k : Fin d → ℤ × ℤ × ℤ) (L t : ℝ) (x : Fin d → ℂ) : Fin d → ℂ :=
  fun i => Complex.exp (-Complex.I * ((freqSq L (k i) * t : ℝ) : ℂ)) * x i

/-- Independent centered circular complex Gaussians of variances n i.
A zero variance gives the constant zero amplitude. -/
def gaussianLaw {d : ℕ} (n : Fin d → ℝ) : Measure (Fin d → ℂ) :=
  let r := fun i : Fin d => gaussianReal 0 (n i / 2).toNNReal
  (Measure.pi fun i : Fin d => (r i).prod (r i)).map
    (fun (z : Fin d → ℝ × ℝ) i => ((z i).1 : ℂ) + Complex.I * ((z i).2 : ℂ))

/-- Equality of joint laws on every group of at most K distinct modes. -/
def Matches {d : ℕ} (K : ℕ) (n : Fin d → ℝ) (P : Measure (Fin d → ℂ)) : Prop :=
  ∀ s : Finset (Fin d), s.card ≤ K →
    P.map (fun x (i : ↥s) => x i.val) =
      (gaussianLaw n).map (fun x (i : ↥s) => x i.val)

/-- Number of initially excited modes. -/
def activeCount {d : ℕ} (n : Fin d → ℝ) : ℕ :=
  (Finset.univ.filter fun i => 0 < n i).card

/-- Sum of the initial variances. -/
def varianceSum {d : ℕ} (n : Fin d → ℝ) : ℝ := ∑ i, n i

/-- Nonlinear frequency scale μ. -/
def rate {d : ℕ} (L lam : ℝ) (n : Fin d → ℝ) : ℝ :=
  coupling L lam * varianceSum n

/-- Signed intensity change in mode i. -/
def change {d : ℕ} (U : (Fin d → ℂ) → ℝ → Fin d → ℂ) (t : ℝ)
    (i : Fin d) (x : Fin d → ℂ) : ℝ :=
  ‖U x t i‖ ^ 2 - ‖x i‖ ^ 2

/-- Largest sum of absolute intensity changes over the entire observation interval. -/
def peakChange {d : ℕ} (U : (Fin d → ℂ) → ℝ → Fin d → ℂ) (T : ℝ)
    (x : Fin d → ℂ) : ℝ :=
  sSup ((fun t : ℝ => ∑ i, |change U t i x|) '' Set.Icc (0 : ℝ) T)

/-- Squared H¹ distance from the free wave plus the interaction energy. -/
def errorEnergy {d : ℕ} (k : Fin d → ℤ × ℤ × ℤ) (L lam : ℝ)
    (U : (Fin d → ℂ) → ℝ → Fin d → ℂ) (t : ℝ) (x : Fin d → ℂ) : ℝ :=
  (∑ i, (1 + freqSq L (k i)) * ‖U x t i - freeWave k L t x i‖ ^ 2) +
    coupling L lam / 2 * quartic k (U x t)

/-- Maximum of the comparison energy on [0,T]. -/
def peakError {d : ℕ} (k : Fin d → ℤ × ℤ × ℤ) (L lam : ℝ)
    (U : (Fin d → ℂ) → ℝ → Fin d → ℂ) (T : ℝ) (x : Fin d → ℂ) : ℝ :=
  sSup ((fun t : ℝ => errorEnergy k L lam U t x) '' Set.Icc (0 : ℝ) T)

/-- Four matched modes protect the spectrum through the μ^(-1/4) scale.
The theorem also supplies the unique global dynamics and both conservation laws. -/
theorem four_mode_protection {d : ℕ} (hd : 0 < d) (k : Fin d → ℤ × ℤ × ℤ)
    (L lam : ℝ) (hL : 0 < L) (hlam : 0 < lam) (hk : Function.Injective k)
    (hw : ∀ i, freqSq L (k i) ≤ 1) :
    ∃ U : (Fin d → ℂ) → ℝ → Fin d → ℂ,
      (∀ x, Solves k L lam x (U x)) ∧
      (∀ x a, Solves k L lam x a → a = U x) ∧
      (∀ t, Continuous (fun x => U x t)) ∧
      (∀ x t, mass (U x t) = mass x ∧ energy k L lam (U x t) = energy k L lam x) ∧
      ∀ (n : Fin d → ℝ) (P : Measure (Fin d → ℂ)),
        (∀ i, 0 ≤ n i) → 0 < varianceSum n → IsProbabilityMeasure P → Matches 4 n P →
        ∀ T : ℝ, 0 ≤ T →
          Integrable (peakError k L lam U T) P ∧ Integrable (peakChange U T) P ∧
          (∫ x, peakError k L lam U T x ∂P) ≤
            varianceSum n * rate L lam n * (1 + 2 * T) ^ 4 ∧
          (∫ x, peakChange U T x ∂P) / (activeCount n : ℝ) ≤
            2 * (varianceSum n / (activeCount n : ℝ)) * Real.sqrt (rate L lam n) *
              (1 + 2 * T) ^ 2 := by
  sorry

/-- Explicit comparison-energy bound divided by the sum of variances for 2p matching modes. -/
def evenBound (p : ℕ) (μ T : ℝ) : ℝ :=
  (2 + 128 * T) * μ + ((256 : ℝ) ^ p * (Nat.factorial p : ℝ) / 2) *
    μ ^ (p - 1) * T ^ (2 * p)

/-- The higher matched moment extends the protected time to o(μ^(-(p-1)/(2p)))
for each fixed p at least two. -/
theorem even_mode_protection {d : ℕ} (hd : 0 < d) (k : Fin d → ℤ × ℤ × ℤ)
    (L lam : ℝ) (hL : 0 < L) (hlam : 0 < lam) (hk : Function.Injective k)
    (hw : ∀ i, freqSq L (k i) ≤ 1) (p : ℕ) (hp : 2 ≤ p) :
    ∃ U : (Fin d → ℂ) → ℝ → Fin d → ℂ,
      (∀ x, Solves k L lam x (U x)) ∧
      (∀ t, Continuous (fun x => U x t)) ∧
      ∀ (n : Fin d → ℝ) (P : Measure (Fin d → ℂ)),
        (∀ i, 0 ≤ n i) → 0 < varianceSum n → IsProbabilityMeasure P → Matches (2 * p) n P →
        ∀ T : ℝ, 0 ≤ T →
          Integrable (peakError k L lam U T) P ∧ Integrable (peakChange U T) P ∧
          (∫ x, peakError k L lam U T x ∂P) ≤
            varianceSum n * evenBound p (rate L lam n) T ∧
          (∫ x, peakChange U T x ∂P) / (activeCount n : ℝ) ≤
            2 * (varianceSum n / (activeCount n : ℝ)) *
              Real.sqrt (evenBound p (rate L lam n) T) := by
  sorry

/-- A resonant square, with squared frequencies 1/4, 1/2, 1/2, 3/4 at L = 4π. -/
def rectangle : Fin 4 → ℤ × ℤ × ℤ :=
  ![(0, 0, 1), (1, 0, 1), (0, 1, 1), (1, 1, 1)]

/-- Unit variance at every vertex of the square. -/
def unitSpectrum : Fin 4 → ℝ := fun _ => 1

/-- The imaginary part of the product across the two diagonals. -/
def current (x : Fin 4 → ℂ) : ℝ :=
  (x 1 * x 2 * star (x 0) * star (x 3)).im

/-- Bounded change in the density, odd in each of the four amplitudes. -/
def bias (x : Fin 4 → ℂ) : ℝ :=
  8 * current x / (16 + current x ^ 2)

/-- Density relative to the independent four-mode law. -/
def densityRatio (δ : ℝ) (x : Fin 4 → ℂ) : ℝ := 1 + δ * bias x

/-- The coordinated starting law on the four vertices. -/
def coordinated (δ : ℝ) : Measure (Fin 4 → ℂ) :=
  (gaussianLaw unitSpectrum).withDensity (fun x => ENNReal.ofReal (densityRatio δ x))

/-- Relative entropy per mode in natural units, using the displayed density. -/
def informationPerMode (δ : ℝ) : ℝ :=
  (∫ x, Real.log (densityRatio δ x) ∂(coordinated δ)) / 4

/-- The diagonal containing the longest and shortest waves gains intensity. -/
def direction (i : Fin 4) : ℝ := if i = 0 ∨ i = 3 then 1 else -1

/-- Exact triple matching with a quantitative entropy cost and a nonzero initial
transfer rate. The estimates use the full projected cubic equation at every coupling. -/
theorem rectangle_transfer (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1) :
    (∀ x, 0 < densityRatio δ x) ∧
    IsProbabilityMeasure (coordinated δ) ∧
    Matches 3 unitSpectrum (coordinated δ) ∧
    ¬ Matches 4 unitSpectrum (coordinated δ) ∧
    Integrable (fun x => Real.log (densityRatio δ x)) (coordinated δ) ∧
    δ ^ 2 / 1152 ≤ informationPerMode δ ∧ informationPerMode δ ≤ δ ^ 2 / 32 ∧
    Integrable current (coordinated δ) ∧
    δ / 12 ≤ (∫ x, current x ∂(coordinated δ)) ∧
    ∀ lam : ℝ, 0 < lam →
      ∃ U : (Fin 4 → ℂ) → ℝ → Fin 4 → ℂ,
        (∀ x, Solves rectangle (4 * Real.pi) lam x (U x)) ∧
        (∀ t, Continuous (fun x => U x t)) ∧
        ∀ (i : Fin 4) (t : ℝ), 0 ≤ t →
          let τ := rate (4 * Real.pi) lam unitSpectrum * t
          Integrable (change U t i) (gaussianLaw unitSpectrum) ∧
          Integrable (change U t i) (coordinated δ) ∧
          (∫ x, change U t i x ∂(gaussianLaw unitSpectrum)) = 0 ∧
          |direction i * (∫ x, change U t i x ∂(coordinated δ)) -
            τ * (∫ x, current x ∂(coordinated δ))| ≤ 6 * δ * τ ^ 2 ∧
          (τ ≤ 1 / 144 →
            δ * τ / 24 ≤ direction i * (∫ x, change U t i x ∂(coordinated δ))) := by
  sorry

end WaveGroups
