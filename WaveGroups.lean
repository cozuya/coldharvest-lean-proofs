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

/-- Explicit comparison-energy bound divided by the sum of variances for 2p matching modes. -/
def evenBound (p : ℕ) (μ T : ℝ) : ℝ :=
  (2 + 128 * T) * μ + ((256 : ℝ) ^ p * (Nat.factorial p : ℝ) / 2) *
    μ ^ (p - 1) * T ^ (2 * p)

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

open scoped BigOperators

/-! ## Finite spatial averages and orthogonality -/

section

abbrev Vec := ℤ × ℤ × ℤ
abbrev Point := ℝ × ℝ × ℝ
def dotV (m : Vec) (x : Point) : ℝ :=
  m.1 * x.1 + m.2.1 * x.2.1 + m.2.2 * x.2.2

def chi (m : Vec) (x : Point) := Complex.exp ((dotV m x : ℂ) * Complex.I)

lemma chi_shift (m : Vec) (x y : Point) : chi m (x+y) = chi m x * chi m y := by
  unfold chi dotV
  rw [← Complex.exp_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add, Complex.ofReal_add, Complex.ofReal_mul]
  ring

lemma chi_minus (m : Vec) (hm : m ≠ 0) : ∃ y, chi m y = -1 := by
  suffices ∃ y, dotV m y = Real.pi by
    obtain ⟨y, hy⟩ := this
    exact ⟨y, by rw [chi, hy, Complex.exp_pi_mul_I]⟩
  by_cases h : m.1 = 0
  · by_cases h' : m.2.1 = 0
    · have hn : m.2.2 ≠ 0 := fun e => hm (Prod.ext h (Prod.ext h' e))
      exact ⟨(0,0,Real.pi / m.2.2), by simp [dotV, mul_div_cancel₀, hn]⟩
    exact ⟨(0,Real.pi / m.2.1,0), by simp [dotV, mul_div_cancel₀, h']⟩
  exact ⟨(Real.pi / m.1,0,0), by simp [dotV, mul_div_cancel₀, h]⟩

/-- Doubling the grid by a translation cancels one character and preserves earlier zeros. -/
lemma grid_aux (s : Finset Vec) :
    ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α) (q : α → Point),
      ∀ m ∈ s, m ≠ 0 → ∑ j, chi m (q j) = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Unit, inferInstance, inferInstance, fun _ => 0, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨α, i, ne, q, hq⟩ := ih
    by_cases ha : a = 0
    · exact ⟨α, i, ne, q, fun m hm hn => hq m ((Finset.mem_insert.mp hm).resolve_left
        (by rw [ha]; exact hn)) hn⟩
    obtain ⟨y, hy⟩ := chi_minus a ha
    refine ⟨α × Bool, inferInstance, inferInstance,
      fun j => if j.2 then q j.1 + y else q j.1, fun m hm hn => ?_⟩
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
      chi_shift, Finset.sum_add_distrib, ← Finset.sum_mul]
    rcases Finset.mem_insert.mp hm with rfl | h
    · simp [hy]
    simp [hq m h hn]

variable {d : ℕ} (k : Fin d → Vec) {α : Type} [Fintype α]
def wave (a : Fin d → ℂ) (x : Point) := ∑ i, a i * chi (k i) x

structure Grid (q : α → Point) : Prop where
  pair (i j : Fin d) : (𝔼 u, chi (k j - k i) (q u)) = if k j = k i then 1 else 0
  quad (i j l r : Fin d) : (𝔼 u, chi (k j - k l + k r - k i) (q u)) =
    if k j - k l + k r = k i then 1 else 0

lemma grid_exists : ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α) (q : α → Point), Grid k q := by
  let s := Finset.univ.image (fun p : Fin d × Fin d => k p.2 - k p.1) ∪
    Finset.univ.image (fun p : Fin d × Fin d × Fin d × Fin d =>
      k p.2.1 - k p.2.2.1 + k p.2.2.2 - k p.1)
  obtain ⟨β, i, ne, q, h⟩ := grid_aux s
  have he (a b : Vec) (hab : a-b ∈ s) :
      (𝔼 u, chi (a-b) (q u)) = if a = b then 1 else 0 := by
    split
    · next e => simp [e, chi, dotV]
    · next e => rw [Finset.expect_eq_sum_div_card, h _ hab (sub_ne_zero.mpr e), zero_div]
  refine ⟨β, i, ne, q, ?_⟩
  exact ⟨fun i j => he _ _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i,j), by simp, rfl⟩)),
      fun i j l r => he _ _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,j,l,r), by simp, rfl⟩))⟩

lemma chi_sub (a b : Vec) (x : Point) : chi (a-b) x = chi a x * star (chi b x) := by
  simp only [chi, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, ← Complex.exp_add]
  congr 1
  simp [dotV]
  ring

lemma chi_add (a b : Vec) (x : Point) : chi (a+b) x = chi a x * chi b x := by
  unfold chi
  rw [← Complex.exp_add]
  congr 1
  simp [dotV]
  ring

variable {k} {q : α → Point}
lemma Grid.proj (H : Grid k q) (a b : Fin d → ℂ) :
    (𝔼 u, star (wave k b (q u)) * (wave k a (q u) * star (wave k a (q u)) * wave k a (q u))) =
    ∑ i, star (b i) * cubic k a i := by
  have e (i j l r : Fin d) (x : Point) :
      star (b i * chi (k i) x) * (a j * chi (k j) x * star (a l * chi (k l) x) *
        (a r * chi (k r) x)) =
      star (b i) * (a j * star (a l) * a r) * chi (k j - k l + k r - k i) x := by
    simp only [star_mul, chi_sub, chi_add]
    ring
  simp only [wave, star_sum]
  simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  simp only [Finset.expect_sum_comm, e, ← Finset.mul_expect, H.quad, cubic,
    Finset.mul_sum, mul_ite, mul_one, mul_zero]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma Grid.parseval (H : Grid k q) (hk : Function.Injective k) (a : Fin d → ℂ) :
    (𝔼 u, ‖wave k a (q u)‖ ^ 2) = mass a := by
  have e (i j : Fin d) (x : Point) :
      star (a i * chi (k i) x) * (a j * chi (k j) x) =
      star (a i) * a j * chi (k j - k i) x := by
    rw [chi_sub, star_mul]
    ring
  apply Complex.ofReal_injective
  simp only [mass, Finset.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def]
  rw [← Finset.expect_eq_sum_div_card]
  simp only [wave, star_sum, Finset.sum_mul, Finset.mul_sum, e, Finset.expect_sum_comm,
    ← Finset.mul_expect, H.pair, hk.eq_iff, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

lemma Grid.fourth (H : Grid k q) (a : Fin d → ℂ) :
    (∑ i, star (a i) * cubic k a i) = ↑(𝔼 u, ‖wave k a (q u)‖ ^ 4) := by
  rw [← H.proj, Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card,
    Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  rw [show 4 = 2 * 2 from rfl, pow_mul, Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.conj_mul',
    Complex.star_def]
  ring

lemma Grid.quart (H : Grid k q) (a : Fin d → ℂ) :
    quartic k a = 𝔼 u, ‖wave k a (q u)‖ ^ 4 := by
  simpa only [Complex.ofReal_re, Complex.re_sum, quartic] using congrArg Complex.re (H.fourth a)

end

/-! ## Derivatives of the invariants and global dynamics -/

section

open scoped BigOperators NNReal Topology
open Metric Set Filter

lemma der_sq {f : ℝ → ℂ} {t : ℝ} {z : ℂ} (h : HasDerivAt f z t) :
    HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * (star z * f t).re) t := by
  have h' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h.star.mul h)
  convert h' using 1
  · ext s
    change _ = (star (f s) * f s).re
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  · change _ = (star z * f t + star (f t) * z).re
    simp
    ring

lemma der_four {f : ℝ → ℂ} {t : ℝ} {z : ℂ} (h : HasDerivAt f z t) :
    HasDerivAt (fun s => ‖f s‖ ^ 4)
      (4 * (star z * (f t * star (f t) * f t)).re) t := by
  convert (der_sq h).pow 2 using 1
  · ext s
    change _ = (‖f s‖ ^ 2) ^ 2
    ring
  · simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring

variable {d : ℕ} {k : Fin d → Vec} {L lam : ℝ} {a : ℝ → Fin d → ℂ}
  {v : Fin d → ℂ} {t : ℝ}

lemma der_quart (k : Fin d → Vec) (h : HasDerivAt a v t) :
    HasDerivAt (fun s => quartic k (a s)) (4 * ∑ i, (star (v i) * cubic k (a t) i).re) t := by
  obtain ⟨α, i, ne, q, H⟩ := grid_exists k
  have D (u : α) : HasDerivAt (fun s => wave k (a s) (q u)) (wave k v (q u)) t :=
    HasDerivAt.fun_sum fun j _ => (hasDerivAt_pi.mp h j).mul_const _
  simp_rw [H.quart, ← Complex.re_sum, ← H.proj, Finset.expect_eq_sum_div_card]
  convert (HasDerivAt.fun_sum (u := Finset.univ) fun u _ => der_four (D u)).div_const
    (Finset.univ.card (α := α) : ℝ) using 1
  simp [Complex.div_re, Complex.re_sum, ← Finset.mul_sum]
  field_simp
  ring_nf

def rhs (k : Fin d → Vec) (L lam : ℝ) (x : Fin d → ℂ) (i : Fin d) : ℂ :=
  -Complex.I * ((freqSq L (k i) : ℂ) * x i + (coupling L lam : ℂ) * cubic k x i)

lemma mass_der {r : ℝ} (h : HasDerivAt a (r • rhs k L lam (a t)) t) :
    HasDerivAt (fun s => mass (a s)) 0 t := by
  obtain ⟨α, i, ne, q, H⟩ := grid_exists k
  have e := congrArg Complex.im (H.fourth (a t))
  simp only [Complex.im_sum, Complex.ofReal_im] at e
  convert HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => der_sq (hasDerivAt_pi.mp h i)) using 1
  · rfl
  rw [← mul_zero (2 * r * coupling L lam), ← e, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [rhs, Complex.real_smul]
  ring

lemma energy_der (h : HasDerivAt a (rhs k L lam (a t)) t) :
    HasDerivAt (fun s => energy k L lam (a s)) 0 t := by
  convert (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (der_sq (hasDerivAt_pi.mp h i)).const_mul (freqSq L (k i))).add
      ((der_quart k h).const_mul (coupling L lam / 2)) using 1
  · rfl
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  symm
  apply Finset.sum_eq_zero
  intro j _
  simp [rhs]
  ring

lemma const_path {f : ℝ → ℝ} (h : ∀ t, HasDerivAt f 0 t) (t : ℝ) : f t = f 0 :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) _ _

lemma Solves.der {x} (h : Solves k L lam x a) (t : ℝ) :
    HasDerivAt a (rhs k L lam (a t)) t := hasDerivAt_pi.mpr (h.2 t)

lemma Solves.cons {x} (h : Solves k L lam x a) (t : ℝ) :
    mass (a t) = mass x ∧ energy k L lam (a t) = energy k L lam x := by
  rw [← h.1]
  exact ⟨const_path (fun u => mass_der (k := k) (L := L) (lam := lam) (r := 1)
    (by rw [one_smul]; exact h.der u)) t,
    const_path (fun u => energy_der (h.der u)) t⟩

lemma rhs_smooth (k : Fin d → Vec) (L lam : ℝ) : ContDiff ℝ 1 (rhs k L lam) := by
  have hs : ContDiff ℝ 1 (star : ℂ → ℂ) := Complex.conjCLE.contDiff
  apply contDiff_pi.mpr
  intro i
  unfold rhs cubic
  refine contDiff_const.mul ((contDiff_const.mul (contDiff_apply ℝ (fun _ => ℂ) i)).add
    (contDiff_const.mul ?_))
  apply ContDiff.sum
  intro j _
  apply ContDiff.sum
  intro l _
  apply ContDiff.sum
  intro r _
  split <;> fun_prop

section Global
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {F : E → E} {K : ℝ≥0}

omit [CompleteSpace E] in
lemma unique_full (h : LipschitzWith K F) {a b : ℝ → E}
    (ha : ∀ t, HasDerivAt a (F (a t)) t) (hb : ∀ t, HasDerivAt b (F (b t)) t)
    (e : a 0 = b 0) : a = b :=
  ODE_solution_unique_univ (v := fun _ => F) (s := fun _ => univ)
    (fun _ => h.lipschitzOnWith) (fun t => ⟨ha t, trivial⟩) (fun t => ⟨hb t, trivial⟩) e

/-- Glue the bounded-field solutions on open cylinders by uniqueness on overlaps. -/
lemma full_flow (hl : LipschitzWith K F) (hb : HasCompactSupport F) :
    ∃ U : E × ℝ → E, Continuous U ∧ ∀ x, U (x,0) = x ∧
      ∀ t, HasDerivAt (fun s => U (x,s)) (F (U (x,t))) t := by
  obtain ⟨C, hC⟩ := hb.exists_bound_of_continuous hl.continuous
  let B : ℝ≥0 := ⟨C, (norm_nonneg _).trans (hC 0)⟩
  have localF (r : ℝ) (hr : 0 < r) :
      ∃ u : E × ℝ → E, ContinuousOn u (closedBall 0 r ×ˢ Icc (-r) r) ∧
        ∀ x ∈ closedBall (0 : E) r, u (x,0) = x ∧ ∀ t ∈ Ioo (-r) r,
          HasDerivAt (fun s => u (x,s)) (F (u (x,t))) t := by
    let R : ℝ≥0 := ⟨r,hr.le⟩
    have h : IsPicardLindelof (fun _ => F) (⟨0, neg_nonpos.mpr hr.le, hr.le⟩ : Icc (-r) r)
        0 (B*R+R) R B K := by
      refine ⟨fun _ _ => hl.lipschitzOnWith, fun _ _ => continuousOn_const,
        fun _ _ x _ => hC x, ?_⟩
      simp [R]
      change (B : ℝ) * r ≤ (B : ℝ) * r + r - r
      linarith
    obtain ⟨u, hu, hc⟩ := h.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
    exact ⟨u, hc, fun x hx => ⟨(hu x hx).1, fun t ht =>
      ((hu x hx).2 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩⟩
  choose u hc hd using localF
  let r (z : E × ℝ) := ‖z.1‖ + |z.2| + 1
  have hr (z) : 0 < r z := by unfold r; positivity
  have hx (z) : z.1 ∈ ball (0 : E) (r z) := by
    rw [mem_ball, dist_zero_right]; unfold r; linarith [abs_nonneg z.2]
  have ht (z) : z.2 ∈ Ioo (-(r z)) (r z) := by
    rw [mem_Ioo, ← abs_lt]; unfold r; linarith [norm_nonneg z.1]
  let U (z : E × ℝ) := u (r z) (hr z) z
  have eq (z) : U =ᶠ[𝓝 z] u (r z) (hr z) := by
    filter_upwards [isOpen_ball.prod isOpen_Ioo |>.mem_nhds
      (show z ∈ ball (0 : E) (r z) ×ˢ Ioo (-(r z)) (r z) from ⟨hx z, ht z⟩)] with w hw
    have h1 := hd _ (hr w) w.1 (ball_subset_closedBall (hx w))
    have h2 := hd _ (hr z) w.1 (ball_subset_closedBall hw.1)
    have hm := lt_min (hr w) (hr z)
    have sub (a b : ℝ) (h : a ≤ b) := Ioo_subset_Ioo (neg_le_neg h) h
    exact ODE_solution_unique_of_mem_Ioo (v := fun _ => F) (s := fun _ => univ)
      (fun _ _ => hl.lipschitzOnWith) (show (0:ℝ) ∈ Ioo (-(min (r w) (r z))) _ from
        ⟨neg_lt_zero.mpr hm, hm⟩)
      (fun t h => ⟨h1.2 t (sub _ _ (min_le_left _ _) h), trivial⟩)
      (fun t h => ⟨h2.2 t (sub _ _ (min_le_right _ _) h), trivial⟩) (h1.1.trans h2.1.symm)
      (show w.2 ∈ Ioo (-(min (r w) (r z))) _ by
        rw [mem_Ioo, ← abs_lt]; exact lt_min (abs_lt.mpr (ht w)) (abs_lt.mpr hw.2))
  refine ⟨U, continuous_iff_continuousAt.mpr fun z => ?_, fun x =>
    ⟨(hd _ (hr (x,0)) x (ball_subset_closedBall (hx (x,0)))).1, fun t => ?_⟩⟩
  · apply ContinuousAt.congr _ (eq z).symm
    exact (hc _ (hr z)).continuousAt (prod_mem_nhds (closedBall_mem_nhds_of_mem (hx z))
      (Icc_mem_nhds (ht z).1 (ht z).2))
  · exact ((hd _ (hr (x,t)) x (ball_subset_closedBall (hx (x,t)))).2 t (ht (x,t))).congr_of_eventuallyEq
      ((eq (x,t)).comp_tendsto (show Tendsto (fun s => (x,s)) (𝓝 t) (𝓝 (x,t)) from
        continuousAt_const.prodMk_nhds continuousAt_id))
end Global

lemma norm_mass (x : Fin d → ℂ) : ‖x‖ ≤ Real.sqrt (mass x) := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j => ‖x j‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

lemma cut_flow (k : Fin d → Vec) (L lam R : ℝ) (hR : 0 < R) :
    ∃ u : (Fin d → ℂ) × ℝ → Fin d → ℂ, Continuous u ∧
      ∀ x, Real.sqrt (mass x) ≤ R → Solves k L lam x (fun t => u (x,t)) ∧
        ∀ a, Solves k L lam x a → a = fun t => u (x,t) := by
  let b : ContDiffBump (0 : Fin d → ℂ) := ⟨R, R+1, hR, by linarith⟩
  let F := (⇑b) • rhs k L lam
  have hs : HasCompactSupport F := b.hasCompactSupport.smul_right
  have hd : ContDiff ℝ 1 F := (b.contDiff (n := 1)).smul (rhs_smooth k L lam)
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hd (by simp)
  obtain ⟨u, hc, hu⟩ := full_flow hK hs
  refine ⟨u,hc,fun x hx => ?_⟩
  have hF (y) (hy : mass y = mass x) : F y = rhs k L lam y := by
    have hy' : y ∈ closedBall 0 b.rIn := by
      rw [mem_closedBall, dist_zero_right]
      exact (norm_mass y).trans (hy.symm ▸ hx)
    change b y • rhs k L lam y = _
    rw [b.one_of_mem_closedBall hy', one_smul]
  have hm (t) : mass (u (x,t)) = mass x := by
    convert const_path (f := fun s => mass (u (x,s))) (fun s =>
      mass_der (r := b (u (x,s))) (k := k) (L := L) (lam := lam) ((hu x).2 s)) t using 1
    rw [(hu x).1]
  refine ⟨⟨(hu x).1, fun t => hasDerivAt_pi.mp ?_⟩, fun a ha => unique_full hK
    (fun t => by rw [hF _ (ha.cons t).1]; exact ha.der t) (hu x).2 (ha.1.trans (hu x).1.symm)⟩
  have ht := (hu x).2 t
  rw [hF _ (hm t)] at ht
  exact ht

lemma dynamics (k : Fin d → Vec) (L lam : ℝ) :
    ∃ U : (Fin d → ℂ) → ℝ → Fin d → ℂ, (∀ x, Solves k L lam x (U x)) ∧
      (∀ x a, Solves k L lam x a → a = U x) ∧ Continuous (Function.uncurry U) := by
  choose u hc hu using cut_flow k L lam
  let R (x : Fin d → ℂ) := Real.sqrt (mass x) + 1
  have hr (x) : 0 < R x := by unfold R; positivity
  have h (x) := hu _ (hr x) x (le_add_of_nonneg_right zero_le_one)
  let U (x : Fin d → ℂ) (t : ℝ) := u _ (hr x) (x,t)
  refine ⟨U, fun x => (h x).1, fun x => (h x).2, continuous_iff_continuousAt.mpr fun z => ?_⟩
  apply ((hc _ (hr z.1)).continuousAt (x := z)).congr
  have hm : Continuous (fun w : (Fin d → ℂ) × ℝ => Real.sqrt (mass w.1)) := by
    unfold mass
    fun_prop
  filter_upwards [hm.continuousAt.eventually (gt_mem_nhds
    (show Real.sqrt (mass z.1) < R z.1 from lt_add_one _))] with w hw
  exact (congrFun ((hu _ (hr z.1) w.1 (le_of_lt hw)).2 (U w.1) (h w.1).1) w.2).symm

end

open scoped NNReal Topology RealInnerProductSpace

/-! ## Characteristic functions and radial moments of Gaussian linear forms -/

section
def pack (z : ℝ × ℝ) := (z.1 : ℂ) + Complex.I * z.2
def pairLaw (v : ℝ) := (gaussianReal 0 (v / 2).toNNReal).prod (gaussianReal 0 (v / 2).toNNReal)
instance (v : ℝ) : IsProbabilityMeasure (pairLaw v) := by unfold pairLaw; infer_instance

variable {d : ℕ} {n : Fin d → ℝ}
instance (n : Fin d → ℝ) : IsProbabilityMeasure (gaussianLaw n) := by
  unfold gaussianLaw
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

lemma char_pair {v : ℝ} (hv : 0 ≤ v) (c t : ℂ) :
    (∫ z, Complex.exp ((⟪c * pack z, t⟫ : ℂ) * Complex.I) ∂pairLaw v) =
      Complex.exp ((-(‖c‖ ^ 2 * v * ‖t‖ ^ 2 / 4) : ℝ) : ℂ) := by
  let a := c.re * t.re + c.im * t.im
  let b := c.re * t.im - c.im * t.re
  have he (z : ℝ × ℝ) : ⟪c * pack z,t⟫ = a * z.1 + b * z.2 := by
    change (t * star (c * pack z)).re = _
    simp [a,b,pack]
    ring
  simp_rw [he, Complex.ofReal_add, Complex.ofReal_mul, add_mul, Complex.exp_add]
  unfold pairLaw
  rw [integral_prod_mul (fun x : ℝ => Complex.exp (a * (x : ℂ) * Complex.I))
    (fun x : ℝ => Complex.exp (b * (x : ℂ) * Complex.I)), ← charFun_apply_real,
      ← charFun_apply_real, charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  simp [a,b,← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    max_eq_left (show 0 ≤ v/2 by positivity)]
  ring

def form (c x : Fin d → ℂ) := ∑ i, c i * x i
def total (n : Fin d → ℝ) (c : Fin d → ℂ) := ∑ i, ‖c i‖ ^ 2 * n i

lemma form_law (hn : ∀ i, 0 ≤ n i) (c : Fin d → ℂ) :
    (gaussianLaw n).map (form c) = (pairLaw (total n c)).map pack := by
  have hf : Measurable (form c) := by unfold form; fun_prop
  have hp : Measurable pack := by unfold pack; fun_prop
  have ht : 0 ≤ total n c := Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hn i)
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, charFun_apply, integral_map hf.aemeasurable (by fun_prop),
    integral_map hp.aemeasurable (by fun_prop)]
  change (∫ x, _ ∂(Measure.pi fun i => pairLaw (n i)).map
    (fun z i => pack (z i))) = _
  rw [integral_map (by unfold pack; fun_prop) (by apply Continuous.aestronglyMeasurable; unfold form; fun_prop)]
  simp only [form, sum_inner, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun i z => Complex.exp ((⟪c i * pack z,t⟫ : ℂ) * Complex.I))]
  simp_rw [fun i => char_pair (hn i)]
  rw [← Complex.exp_sum]
  have h1 := char_pair ht 1 t
  simp only [one_mul, norm_one, one_pow] at h1
  rw [h1]
  simp [total, Finset.sum_mul, Finset.sum_div, Finset.sum_neg_distrib]

lemma mg_pair {v : ℝ} (hv : 0 ≤ v) {t : ℝ} (ht : 0 < 1 - v*t) :
    (∫ z, Real.exp (t * ‖pack z‖^2) ∂pairLaw v) = (1 - v*t)⁻¹ := by
  have e (z : ℝ × ℝ) : ‖pack z‖^2 = z.1^2 + z.2^2 := by
    simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, pack]
    ring
  simp_rw [e, mul_add, Real.exp_add]
  unfold pairLaw
  rw [integral_prod_mul (fun x => Real.exp (t * x^2)) (fun x => Real.exp (t * x^2)), ← sq]
  rcases hv.eq_or_lt with h | h
  · subst v; simp
  have hn : (v / 2).toNNReal ≠ 0 := by positivity
  rw [integral_gaussianReal_eq_integral_smul hn]
  have hf (x : ℝ) : gaussianPDFReal 0 (v/2).toNNReal x • Real.exp (t * x^2) =
      (1 / Real.sqrt (Real.pi * v)) * Real.exp (-((1-v*t)/v)*x^2) := by
    simp only [gaussianPDFReal, smul_eq_mul, show ((v/2).toNNReal : ℝ) = v/2 by simp [max_eq_left (show 0 ≤ v/2 by positivity)], one_div, sub_zero,
      mul_assoc, ← Real.exp_add]
    have e1 : 2 * (Real.pi * (v/2)) = Real.pi * v := by ring
    rw [e1]
    congr 2; field_simp; ring
  simp_rw [hf]
  rw [integral_const_mul, integral_gaussian, mul_pow, div_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  field_simp

lemma radial_moment {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Ω → ℝ) (v : ℝ) (h : ∀ t, 0 < 1 - v*t → mgf X P t = (1 - v*t)⁻¹) (m : ℕ) :
    Integrable (fun x => X x ^ m) P ∧ (∫ x, X x ^ m ∂P) = m.factorial * v ^ m := by
  have ho : IsOpen {t | 0 < 1 - v*t} := isOpen_lt continuous_const (by fun_prop)
  have hi : 0 ∈ interior (integrableExpSet X P) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [ho.mem_nhds (show (0:ℝ) ∈ {t | 0 < 1-v*t} by simp)] with t ht
    exact mgf_pos_iff.mp (by rw [h t ht]; exact inv_pos.mpr ht)
  have D (j : ℕ) (t : ℝ) (ht : 0 < 1-v*t) :
      iteratedDeriv j (mgf X P) t = (j.factorial : ℝ)*v^j / (1-v*t)^(j+1) := by
    induction j generalizing t with
    | zero => simp [h t ht]
    | succ j ih =>
      rw [iteratedDeriv_succ]
      have he : iteratedDeriv j (mgf X P) =ᶠ[𝓝 t]
          fun s => (j.factorial : ℝ)*v^j / (1-v*s)^(j+1) :=
        Filter.eventually_of_mem (ho.mem_nhds ht) fun s hs => ih s hs
      rw [he.deriv_eq, ((hasDerivAt_const t ((j.factorial : ℝ)*v^j)).fun_div
        (((hasDerivAt_id' t).const_mul v).const_sub 1 |>.fun_pow (j+1))
        (by positivity)).deriv, Nat.factorial_succ]
      push_cast
      field_simp
      ring
  refine ⟨integrable_pow_of_mem_interior_integrableExpSet hi m, ?_⟩
  simpa [iteratedDeriv_mgf_zero hi] using D m 0 (by simp)

lemma form_moment (hn : ∀ i, 0 ≤ n i) (c : Fin d → ℂ) (m : ℕ) :
    Integrable (fun x => ‖form c x‖ ^ (2*m)) (gaussianLaw n) ∧
    (∫ x, ‖form c x‖ ^ (2*m) ∂gaussianLaw n) = m.factorial * total n c ^ m := by
  simp_rw [pow_mul]
  apply radial_moment (fun x => ‖form c x‖ ^ 2)
  intro t ht
  have hf : Measurable (form c) := by unfold form; fun_prop
  unfold mgf
  rw [← integral_map hf.aemeasurable (f := fun z => Real.exp (t * ‖z‖^2)) (by fun_prop),
    form_law hn, integral_map (by unfold pack; fun_prop) (by fun_prop)]
  exact mg_pair (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hn i)) ht

end

/-! ## Moment transfer through coordinate restrictions -/

section
variable {d K m : ℕ} {n : Fin d → ℝ} {P : Measure (Fin d → ℂ)}

lemma Matches.transfer (h : Matches K n P) (s : Finset (Fin d)) (hs : s.card ≤ K)
    {f : (Fin d → ℂ) → ℝ} (hf : Continuous f)
    (hd : ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y)
    (hi : Integrable f (gaussianLaw n)) :
    Integrable f P ∧ (∫ x, f x ∂P) = ∫ x, f x ∂gaussianLaw n := by
  let r := fun (x : Fin d → ℂ) (i : ↥s) => x i.val
  let e := fun (y : ↥s → ℂ) (i : Fin d) => if hi : i ∈ s then y ⟨i,hi⟩ else 0
  have he : Continuous e := by
    apply continuous_pi
    intro i
    unfold e
    split <;> fun_prop
  have hr : Measurable r := by unfold r; fun_prop
  have hg := hf.comp he
  have eq : (f ∘ e) ∘ r = f := funext fun x => hd _ _ fun i hi => by simp [e,r,hi]
  have hmap := h s hs
  have hi' : Integrable (f ∘ e) ((gaussianLaw n).map r) :=
    (integrable_map_measure hg.aestronglyMeasurable hr.aemeasurable).mpr (by rw [eq]; exact hi)
  have H (μ : Measure (Fin d → ℂ)) : (∫ x, (f ∘ e) x ∂μ.map r) = ∫ x, f x ∂μ := by
    rw [integral_map hr.aemeasurable hg.aestronglyMeasurable]
    exact congrArg (fun g => ∫ x, g x ∂μ) eq
  change P.map r = _ at hmap
  refine ⟨?_, by rw [← H P, ← H (gaussianLaw n), hmap]⟩
  rw [← eq, ← integrable_map_measure hg.aestronglyMeasurable hr.aemeasurable, hmap]
  exact hi'

lemma single_moment (hn : ∀ i, 0 ≤ n i) (i : Fin d) (m : ℕ) :
    Integrable (fun x => ‖x i‖ ^ (2*m)) (gaussianLaw n) ∧
    (∫ x, ‖x i‖ ^ (2*m) ∂gaussianLaw n) = m.factorial * n i ^ m := by
  simpa [form, total, ite_mul, apply_ite norm, ite_pow] using form_moment hn (fun j => if j = i then 1 else 0) m

def piece (c : Fin d → ℂ) (p : Fin m → Fin d) (x : Fin d → ℂ) :=
  ∏ i, c (p i) * x (p i)

lemma form_expand (c x : Fin d → ℂ) (m : ℕ) :
    ‖form c x‖ ^ (2*m) = ∑ p : Fin m → Fin d, ∑ q : Fin m → Fin d,
      (star (piece c p x) * piece c q x).re := by
  have E : (form c x)^m = ∑ p : Fin m → Fin d, piece c p x := Fintype.sum_pow _ _
  have h : ((‖form c x‖ ^ (2*m) : ℝ) : ℂ) = star ((form c x)^m) * (form c x)^m := by
    rw [pow_mul, Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.conj_mul',
      mul_pow, Complex.star_def, map_pow]
  rw [E, star_sum] at h
  simp_rw [Finset.sum_mul, Finset.mul_sum] at h
  simpa only [Complex.ofReal_re, Complex.re_sum] using congrArg Complex.re h

lemma piece_int [Nonempty (Fin d)] (hn : ∀ i, 0 ≤ n i) (c : Fin d → ℂ)
    (p q : Fin m → Fin d) :
    Integrable (fun x => (star (piece c p x) * piece c q x).re) (gaussianLaw n) := by
  have hi (i : Fin d) : Integrable (fun x => ‖c i * x i‖ ^ (2*m)) (gaussianLaw n) := by
    simp_rw [norm_mul, mul_pow]
    exact (single_moment hn i m).1.const_mul _
  refine (integrable_finsetSum Finset.univ (fun i _ => hi i)).mono'
    (by apply Continuous.aestronglyMeasurable; unfold piece; fun_prop) (ae_of_all _ fun x => ?_)
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image Finset.univ (fun i => ‖c i * x i‖)
    Finset.univ_nonempty
  have bound (r : Fin m → Fin d) : ‖piece c r x‖ ≤ ‖c j * x j‖ ^ m := by
    rw [piece, norm_prod]
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i => ‖c (r i) * x (r i)‖)
      (g := fun _ => ‖c j * x j‖) (fun _ _ => norm_nonneg _) (fun i _ => hmax (r i) (by simp))
  rw [Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_star]
  refine (mul_le_mul (bound p) (bound q) (norm_nonneg _) (by positivity)).trans ?_
  rw [← pow_add, ← two_mul]
  exact Finset.single_le_sum (f := fun i => ‖c i * x i‖ ^ (2*m)) (fun i _ => by positivity) hj

/-- The two products in each term together involve at most 2m distinct coordinates. -/
lemma Matches.moment [Nonempty (Fin d)] (h : Matches K n P) (hn : ∀ i, 0 ≤ n i)
    (c : Fin d → ℂ) (hm : 2*m ≤ K) :
    Integrable (fun x => ‖form c x‖ ^ (2*m)) P ∧
    (∫ x, ‖form c x‖ ^ (2*m) ∂P) = m.factorial * total n c ^ m := by
  let f (p q : Fin m → Fin d) (x : Fin d → ℂ) := (star (piece c p x) * piece c q x).re
  have hf (p q : Fin m → Fin d) : Integrable (f p q) P ∧
      (∫ x, f p q x ∂P) = ∫ x, f p q x ∂gaussianLaw n := by
    apply h.transfer (Finset.univ.image p ∪ Finset.univ.image q) _
      (by unfold piece; fun_prop) _ (piece_int hn c p q)
    · refine (Finset.card_union_le _ _).trans ?_
      refine (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans ?_
      simpa [two_mul] using hm
    · intro x y e
      have ep (j) := e (p j) (by simp)
      have eq (j) := e (q j) (by simp)
      simp only [piece, ep, eq]
  rw [← (form_moment hn c m).2]
  simp_rw [form_expand]
  have hi (p) := integrable_finsetSum Finset.univ (fun q _ => (hf p q).1)
  have hj (p : Fin m → Fin d) := integrable_finsetSum Finset.univ (fun q _ => piece_int hn c p q)
  refine ⟨integrable_finsetSum _ (fun p _ => hi p), ?_⟩
  rw [integral_finsetSum _ (fun p _ => hi p), integral_finsetSum _ (fun p _ => hj p)]
  apply Finset.sum_congr rfl
  intro p _
  rw [integral_finsetSum _ (fun q _ => (hf p q).1), integral_finsetSum _ (fun q _ => piece_int hn c p q)]
  exact Finset.sum_congr rfl fun q _ => (hf p q).2

end

/-! ## Integrable bounds for finite averages and time integrals -/

section
def Bnd {X : Type} [MeasurableSpace X] (P : Measure X) (f : X → ℝ) (b : ℝ) :=
  Integrable f P ∧ (∫ x, f x ∂P) ≤ b

section
variable {X : Type} [MeasurableSpace X] {P : Measure X} {f g : X → ℝ} {a b : ℝ}

lemma Bnd.plus (h : Bnd P f a) (j : Bnd P g b) :
    Bnd P (fun x => f x + g x) (a+b) :=
  ⟨h.1.add j.1, by rw [integral_add h.1 j.1]; exact add_le_add h.2 j.2⟩

lemma Bnd.scale (h : Bnd P f a) {c : ℝ} (hc : 0 ≤ c) :
    Bnd P (fun x => c * f x) (c*a) :=
  ⟨h.1.const_mul c, by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h.2 hc⟩

lemma Bnd.dom (h : Bnd P f a) (hg : AEStronglyMeasurable g P)
    (hn : ∀ x, 0 ≤ g x) (hle : ∀ x, g x ≤ f x) : Bnd P g a := by
  have hi := h.1.mono' hg (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hn x)]; exact hle x)
  exact ⟨hi, (integral_mono hi h.1 hle).trans h.2⟩

lemma Bnd.avg {α : Type} [Fintype α] [Nonempty α] {F : α → X → ℝ}
    (h : ∀ i, Bnd P (F i) a) : Bnd P (fun x => 𝔼 i, F i x) a := by
  simp_rw [Finset.expect_eq_sum_div_card]
  have hi (i) (_ : i ∈ Finset.univ) := (h i).1
  refine ⟨(integrable_finsetSum _ hi).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ hi, ← Finset.expect_eq_sum_div_card]
  exact Finset.expect_le Finset.univ_nonempty fun i _ => (h i).2

lemma Bnd.time [TopologicalSpace X] [SecondCountableTopology X] [BorelSpace X]
    [IsFiniteMeasure P] {F : ℝ → X → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hc : Continuous (Function.uncurry F)) (hn : ∀ t x, 0 ≤ F t x)
    (h : ∀ t, Bnd P (F t) a) :
    Bnd P (fun x => ∫ t in (0:ℝ)..T, F t x) (T*a) := by
  let μ := volume.restrict (Set.Ioc (0:ℝ) T)
  have : IsFiniteMeasure μ := by unfold μ; infer_instance
  have hi : Integrable (Function.uncurry F) (μ.prod P) := by
    apply (integrable_prod_iff hc.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun t => (h t).1, (integrable_const a).mono' ?_ ?_⟩
    · exact hc.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · refine ae_of_all _ fun t => ?_
      simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_of_nonneg (hn t _)]
      rw [abs_of_nonneg (integral_nonneg (hn t))]
      exact (h t).2
  simp_rw [intervalIntegral.integral_of_le hT]
  refine ⟨hi.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hi]
  refine (integral_mono hi.integral_prod_left (integrable_const a) (fun t => (h t).2)).trans ?_
  simp [μ, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal hT]
end

variable {d K m : ℕ} {n : Fin d → ℝ} {P : Measure (Fin d → ℂ)}
  {k : Fin d → Vec} {L lam T : ℝ} {α : Type} [Fintype α] [Nonempty α] {q : α → Point}

lemma Matches.mass_int (h : Matches K n P) (hn : ∀ i, 0 ≤ n i) (hk : 1 ≤ K) :
    Bnd P mass (varianceSum n) := by
  have he (i : Fin d) :
      Integrable (fun x => ‖x i‖^2) P ∧ (∫ x, ‖x i‖^2 ∂P) = n i := by
    have hi := single_moment hn i 1
    have H := h.transfer {i} (by simpa) (f := fun x => ‖x i‖^2) (by fun_prop)
      (fun x y e => by rw [e i (by simp)]) hi.1
    exact ⟨H.1, H.2.trans (by simpa using hi.2)⟩
  refine ⟨integrable_finsetSum _ (fun i _ => (he i).1), ?_⟩
  unfold mass varianceSum
  rw [integral_finsetSum _ (fun i _ => (he i).1)]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => (he i).2)

lemma freq_nn (L : ℝ) (v : Vec) : 0 ≤ freqSq L v := by unfold freqSq; positivity
lemma chi_norm (v : Vec) (x : Point) : ‖chi v x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma free_norm (k : Fin d → Vec) (L t : ℝ) (x : Fin d → ℂ) (i : Fin d) :
    ‖freeWave k L t x i‖ = ‖x i‖ := by
  simp [freeWave, Complex.norm_exp]

def wt (k : Fin d → Vec) (L : ℝ) (i : Fin d) := (1 + freqSq L (k i)) / 2

def force (k : Fin d → Vec) (L : ℝ) (q : α → Point) (w : Fin d → ℝ) (m : ℕ)
    (t : ℝ) (x : Fin d → ℂ) := 𝔼 u, ‖wave k (fun i => w i * freeWave k L t x i) (q u)‖ ^ (2*m)

omit [Nonempty α] in
lemma force_nn (k : Fin d → Vec) (L : ℝ) (q : α → Point) (w : Fin d → ℝ) (m : ℕ)
    (t : ℝ) (x : Fin d → ℂ) : 0 ≤ force k L q w m t x :=
  Finset.expect_nonneg fun _ _ => by positivity

omit [Nonempty α] in
lemma force_cont (k : Fin d → Vec) (L : ℝ) (q : α → Point) (w : Fin d → ℝ) (m : ℕ) :
    Continuous (Function.uncurry (force k L q w m)) := by
  unfold Function.uncurry force
  simp only [ Finset.expect_eq_sum_div_card, wave, freeWave]
  fun_prop

lemma Matches.force_bnd [Nonempty (Fin d)] (h : Matches K n P) (hn : ∀ i, 0 ≤ n i)
    (k : Fin d → Vec) (L : ℝ) (q : α → Point) {w : Fin d → ℝ} (hw : ∀ i, |w i| ≤ 1)
    (hm : 2*m ≤ K) (t : ℝ) :
    Bnd P (force k L q w m t) (m.factorial * varianceSum n ^ m) := by
  apply Bnd.avg
  intro u
  let c := fun i => (w i : ℂ) * freeWave k L t (fun _ => 1) i * chi (k i) (q u)
  have e (x : Fin d → ℂ) : wave k (fun i => w i * freeWave k L t x i) (q u) = form c x := by
    apply Finset.sum_congr rfl
    intro i _
    simp [c, freeWave]
    ring
  simp_rw [e]
  have hv : total n c ≤ varianceSum n := by
    apply Finset.sum_le_sum
    intro i _
    simp only [c, norm_mul, free_norm, chi_norm, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (hn i) (pow_le_one₀ (abs_nonneg _) (hw i))
  have ht : 0 ≤ total n c := Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hn i)
  obtain ⟨hi,he⟩ := h.moment hn c hm
  exact ⟨hi, he.le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hv _) (by positivity))⟩

end

/-! ## Comparison energy and its derivative -/

section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology
variable {d : ℕ} {k : Fin d → Vec} {L lam T : ℝ}
  {U : (Fin d → ℂ) → ℝ → Fin d → ℂ} {α : Type} [Fintype α] {q : α → Point}

lemma free_der (k : Fin d → Vec) (L t : ℝ) (x : Fin d → ℂ) (i : Fin d) :
    HasDerivAt (fun s => freeWave k L s x i)
      (-Complex.I * (freqSq L (k i) : ℂ) * freeWave k L t x i) t := by
  convert (((((hasDerivAt_id' t).const_mul (freqSq L (k i))).ofReal_comp).const_mul
    (-Complex.I)).cexp.mul_const (x i)) using 1
  · rfl
  simp [freeWave]
  ring

def zfree (k : Fin d → Vec) (L t : ℝ) (x : Fin d → ℂ) (i : Fin d) :=
  (wt k L i : ℂ) * freeWave k L t x i

def slope (k : Fin d → Vec) (L lam t : ℝ) (x a : Fin d → ℂ) :=
  -4 * coupling L lam * (∑ i, star (zfree k L t x i) * cubic k a i).im

lemma err_der (x : Fin d → ℂ) (h : Solves k L lam x (U x)) (t : ℝ) :
    HasDerivAt (fun s => errorEnergy k L lam U s x) (slope k L lam t x (U x t)) t := by
  obtain ⟨α,i,ne,q,H⟩ := grid_exists k
  have he := congrArg Complex.im (H.fourth (U x t))
  simp only [Complex.im_sum, Complex.ofReal_im] at he
  convert (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (der_sq ((h.2 t i).sub (free_der k L t x i))).const_mul (1 + freqSq L (k i))).add
    ((der_quart k (h.der t)).const_mul (coupling L lam / 2)) using 1
  · rfl
  unfold slope
  rw [← add_zero (-4 * _ * _), ← mul_zero (2 * coupling L lam), ← he, Complex.im_sum]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [zfree, wt, rhs]
  ring

lemma Grid.slope_le (H : Grid k q) (hg : 0 ≤ coupling L lam) (t : ℝ) (x a : Fin d → ℂ) :
    slope k L lam t x a ≤
      𝔼 u, 4 * coupling L lam * ‖wave k a (q u)‖^3 * ‖wave k (zfree k L t x) (q u)‖ := by
  rw [slope, ← H.proj, Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card]
  have e (z : ℂ) (n : ℕ) : (z / n).im = z.im / n := by
    by_cases hn : n = 0
    · simp [hn]
    simp [Complex.div_im]
    field_simp
  rw [e, Complex.im_sum, ← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro u _
  generalize wave k (zfree k L t x) (q u) = b
  generalize wave k a (q u) = w
  have h := neg_le_abs (star b * (w * star w * w)).im
  have h' := mul_le_mul_of_nonneg_left (h.trans (Complex.abs_im_le_norm _)) (show 0 ≤ 4*coupling L lam by positivity)
  simp only [norm_mul, norm_star] at h'
  linarith

lemma err_zero (x : Fin d → ℂ) (h : Solves k L lam x (U x)) :
    errorEnergy k L lam U 0 x = coupling L lam / 2 * quartic k x := by
  simp [errorEnergy, h.1, freeWave]

lemma Grid.err_low (H : Grid k q) (hk : Function.Injective k)
    (U : (Fin d → ℂ) → ℝ → Fin d → ℂ) (L lam t : ℝ) (x : Fin d → ℂ) :
    (𝔼 u, (‖wave k (U x t - freeWave k L t x) (q u)‖^2 +
      coupling L lam / 2 * ‖wave k (U x t) (q u)‖^4)) ≤ errorEnergy k L lam U t x := by
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, H.parseval hk, ← H.quart]
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro i _
  simp only [Pi.sub_apply]
  exact le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (freq_nn _ _))

lemma err_nn (k : Fin d → Vec) (hg : 0 ≤ coupling L lam)
    (U : (Fin d → ℂ) → ℝ → Fin d → ℂ) (t : ℝ) (x : Fin d → ℂ) :
    0 ≤ errorEnergy k L lam U t x := by
  obtain ⟨α,i,ne,q,H⟩ := grid_exists k
  rw [errorEnergy, H.quart]
  exact add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (add_nonneg zero_le_one
    (freq_nn _ _)) (sq_nonneg _)) (mul_nonneg (by positivity) (Finset.expect_nonneg fun _ _ => by positivity))

lemma err_cont (k : Fin d → Vec) (L lam : ℝ) (hc : Continuous (Function.uncurry U)) :
    Continuous (fun z : (Fin d → ℂ) × ℝ => errorEnergy k L lam U z.2 z.1) := by
  obtain ⟨α,i,ne,q,H⟩ := grid_exists k
  simp only [errorEnergy, H.quart, Finset.expect_eq_sum_div_card, wave, freeWave]
  unfold Function.uncurry at hc
  have c (i) : Continuous (fun z : (Fin d → ℂ) × ℝ => U z.1 z.2 i) := (continuous_apply i).comp hc
  fun_prop

lemma peak_cont (k : Fin d → Vec) (L lam T : ℝ) (hc : Continuous (Function.uncurry U)) :
    Continuous (peakError k L lam U T) :=
  isCompact_Icc.continuous_sSup (f := fun x t => errorEnergy k L lam U t x) (err_cont k L lam hc)

lemma peak_ge (k : Fin d → Vec) (L lam : ℝ) (hc : Continuous (Function.uncurry U))
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : Fin d → ℂ) :
    errorEnergy k L lam U t x ≤ peakError k L lam U T x := by
  have h := (err_cont k L lam hc).comp (show Continuous (fun s : ℝ => (x,s)) by fun_prop)
  change Continuous (fun s => errorEnergy k L lam U s x) at h
  exact le_csSup (isCompact_Icc.image h).bddAbove (mem_image_of_mem _ ht)

lemma integrate_le {f g : ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc 0 T) (hg : Continuous g)
    (hn : ∀ s, 0 ≤ g s) (h : ∀ s ∈ Icc 0 T, ∃ d, HasDerivAt f d s ∧ d ≤ g s) :
    f t ≤ f 0 + ∫ s in (0:ℝ)..T, g s := by
  let F := fun u => ∫ s in (0:ℝ)..u, g s
  have D (u) : HasDerivAt F (g u) u :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have aux (s) (hs : s ∈ Icc 0 T) : ∃ d, HasDerivAt (f - F) d s ∧ d ≤ 0 := by
    obtain ⟨d,hd,hg'⟩ := h s hs
    exact ⟨_,hd.sub (D s), sub_nonpos.mpr hg'⟩
  have H := antitoneOn_of_deriv_nonpos (f := f - F) (convex_Icc 0 T)
    (fun s hs => (aux s hs).choose_spec.1.continuousAt.continuousWithinAt)
    (fun s hs => (aux s (interior_subset hs)).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun s hs => by obtain ⟨_,d,e⟩ := aux s (interior_subset hs); rw [d.deriv]; exact e)
  have h1 := H (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  have h2 := monotone_of_deriv_nonneg (f := F) (fun s => (D s).differentiableAt)
    (fun s => by rw [(D s).deriv]; exact hn s) ht.2
  have h0 : F 0 = 0 := intervalIntegral.integral_same
  change f t ≤ f 0 + F T
  simp only [Pi.sub_apply, h0] at h1
  linarith

end

/-! ## The fourth moment and the integrating factor -/

section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
variable {d K : ℕ} {k : Fin d → Vec} {L lam T : ℝ}
  {U : (Fin d → ℂ) → ℝ → Fin d → ℂ} {α : Type} [Fintype α] {q : α → Point}
  {n : Fin d → ℝ} {P : Measure (Fin d → ℂ)}

lemma young4 (u b : ℝ) : 4*u^3*b ≤ 3*u^4+b^4 := by
  nlinarith only [mul_nonneg (sq_nonneg (b-u)) (add_nonneg (sq_nonneg (b+u))
    (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (sq_nonneg u)))]

lemma Grid.slope4 (H : Grid k q) (hg : 0 ≤ coupling L lam) (t : ℝ) (x : Fin d → ℂ)
    (U : (Fin d → ℂ) → ℝ → Fin d → ℂ) {h : ℝ} (hh : 0 < h) :
    h * slope k L lam t x (U x t) ≤ 6 * errorEnergy k L lam U t x +
      coupling L lam * h^4 * force k L q (wt k L) 2 t x := by
  have eq := mul_le_mul_of_nonneg_left (H.slope_le hg t x (U x t)) hh.le
  have h0 : 0 ≤ ∑ i, (1 + freqSq L (k i)) * ‖U x t i - freeWave k L t x i‖^2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (add_nonneg zero_le_one (freq_nn _ _)) (sq_nonneg _)
  refine eq.trans ?_
  rw [errorEnergy, H.quart, mul_add, add_assoc]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [force, Finset.mul_expect, Finset.mul_expect, Finset.mul_expect, Finset.mul_expect,
    ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro u _
  have e := mul_le_mul_of_nonneg_left (young4 (‖wave k (U x t) (q u)‖)
    (h * ‖wave k (zfree k L t x) (q u)‖)) hg
  norm_num [zfree] at e ⊢
  linarith! only [e]

lemma force_ct (k : Fin d → Vec) (L : ℝ) (q : α → Point) (w : Fin d → ℝ)
    (m : ℕ) (x : Fin d → ℂ) : Continuous (fun s => force k L q w m s x) := by
  have h := (force_cont k L q w m).comp (show Continuous (fun s : ℝ => (s,x)) by fun_prop)
  exact h

lemma Grid.four_point (H : Grid k q) (hg : 0 ≤ coupling L lam)
    (x : Fin d → ℂ) (h : Solves k L lam x (U x)) (hT : 0 ≤ T) :
    peakError k L lam U T x ≤ (1+2*T)^3 * (coupling L lam / 2 * quartic k x +
      coupling L lam * ∫ t in (0:ℝ)..T, force k L q (wt k L) 2 t x) := by
  let E := fun t => errorEnergy k L lam U t x
  let b := fun t => force k L q (wt k L) 2 t x
  apply csSup_le (Set.Nonempty.image _ (nonempty_Icc.mpr hT))
  rintro _ ⟨t,ht,rfl⟩
  have D (s) (hs : s ∈ Icc 0 T) : ∃ d, HasDerivAt (fun r => E r / (1+2*r)^3) d s ∧
      d ≤ coupling L lam * b s := by
    have hs' : 0 < 1+2*s := by linarith [hs.1]
    refine ⟨_,(err_der x h s).fun_div ((((hasDerivAt_id' s).const_mul 2).const_add 1).fun_pow 3)
      (by positivity), ?_⟩
    have hh := H.slope4 hg s x U hs'
    apply (div_le_iff₀ (by positivity)).mpr
    unfold b
    norm_num
    linear_combination (1+2*s)^2 * hh
  have he := integrate_le (g := fun s => coupling L lam * b s) ht (continuous_const.mul (force_ct k L q (wt k L) 2 x))
    (fun s => mul_nonneg hg (force_nn _ _ _ _ _ _ _)) D
  simp only [E, b, err_zero x h, mul_zero, add_zero, one_pow, div_one,
    intervalIntegral.integral_const_mul] at he
  have ht' : 0 < 1+2*t := by linarith [ht.1]
  have hpos := (div_nonneg (err_nn k hg U t x) (pow_nonneg ht'.le 3)).trans he
  rw [mul_comm ((1+2*T)^3)]
  exact ((div_le_iff₀ (by positivity)).mp he).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht'.le (show 1 + 2*t ≤ 1 + 2*T by linarith [ht.2]) 3) hpos)

lemma wt_le (hw : ∀ i, freqSq L (k i) ≤ 1) (i : Fin d) : |wt k L i| ≤ 1 := by
  rw [wt, abs_le]
  constructor <;> linarith [hw i, freq_nn L (k i)]

variable [Nonempty α] [Nonempty (Fin d)] [IsProbabilityMeasure P]
omit [IsProbabilityMeasure P] in
lemma Grid.initial (H : Grid k q) (hg : 0 ≤ coupling L lam) (hm : Matches K n P)
    (hn : ∀ i, 0 ≤ n i) (hk : 4 ≤ K) :
    Bnd P (fun x => coupling L lam / 2 * quartic k x) (coupling L lam * varianceSum n ^ 2) := by
  have a := hm.force_bnd hn k L q (w := fun _ => 1) (by simp) (m := 2) hk 0
  have e : force k L q (fun _ => 1) 2 0 = quartic k := by
    ext x
    simp [force, freeWave, H.quart]
  rw [e] at a
  convert a.scale (show 0 ≤ coupling L lam/2 by positivity) using 1
  norm_num [Nat.factorial]
  ring

lemma four_est (hg : 0 ≤ coupling L lam) (hw : ∀ i, freqSq L (k i) ≤ 1)
    (hu : ∀ x, Solves k L lam x (U x)) (hc : Continuous (Function.uncurry U))
    (hm : Matches 4 n P) (hn : ∀ i, 0 ≤ n i) (hT : 0 ≤ T) :
    Bnd P (peakError k L lam U T) (varianceSum n * rate L lam n * (1+2*T)^4) := by
  obtain ⟨β,i,ne,q,H⟩ := grid_exists k
  have a := H.initial hg hm hn le_rfl
  have b := Bnd.time hT (force_cont k L q (wt k L) 2) (force_nn _ _ _ _ _)
    (hm.force_bnd hn k L q (wt_le hw) le_rfl)
  have h := ((a.plus (b.scale hg)).scale (show 0 ≤ (1+2*T)^3 by positivity)).dom
    (peak_cont k L lam T hc).aestronglyMeasurable
    (fun x => (err_nn k hg U 0 x).trans (peak_ge k L lam hc (left_mem_Icc.mpr hT) x))
    (fun x => H.four_point hg x (hu x) hT)
  convert h using 1
  norm_num [rate, Nat.factorial]
  ring

end

/-! ## From comparison energy to total intensity change -/

section

open MeasureTheory ProbabilityTheory Set
variable {d K : ℕ} {k : Fin d → Vec} {L lam T r : ℝ}
  {U : (Fin d → ℂ) → ℝ → Fin d → ℂ} {n : Fin d → ℝ} {P : Measure (Fin d → ℂ)}

/-- A weighted square bound lets us take maxima before integrating in the initial data. -/
lemma change_scalar (a b : ℂ) (_hr : 0 < r) :
    r * |‖a‖^2 - ‖b‖^2| ≤ ‖a-b‖^2 + r^2/2 * (‖a‖^2 + ‖b‖^2) := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have h := abs_norm_sub_norm_le a b
  nlinarith only [sq_nonneg (2 * |‖a‖ - ‖b‖| - r * (‖a‖ + ‖b‖)),
    sq_nonneg (r * (‖a‖ - ‖b‖)), pow_le_pow_left₀ (abs_nonneg _) h 2]

lemma change_pt (h : ∀ x, Solves k L lam x (U x)) (hg : 0 ≤ coupling L lam)
    (hr : 0 < r) (x : Fin d → ℂ) (t : ℝ) :
    r * (∑ i, |change U t i x|) ≤ errorEnergy k L lam U t x + r^2 * mass x := by
  obtain ⟨α,i,ne,q,H⟩ := grid_exists k
  have hq : 0 ≤ coupling L lam / 2 * quartic k (U x t) := by
    rw [H.quart]; exact mul_nonneg (by positivity) (Finset.expect_nonneg fun _ _ => by positivity)
  rw [errorEnergy]
  refine le_trans ?_ (add_le_add_left (le_add_of_nonneg_right hq) _)
  rw [show r^2 * mass x = r^2/2 * (mass (U x t) + mass x) by rw [((h x).cons t).1]; ring]
  unfold mass
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have e := change_scalar (U x t j) (freeWave k L t x j) hr
  rw [free_norm] at e
  exact e.trans (add_le_add_left (le_mul_of_one_le_left (sq_nonneg _)
    (le_add_of_nonneg_right (freq_nn _ _))) _)

lemma change_est (hu : ∀ x, Solves k L lam x (U x)) (hc : Continuous (Function.uncurry U))
    (hg : 0 ≤ coupling L lam) (hm : Matches K n P) (hn : ∀ i, 0 ≤ n i) (hk : 1 ≤ K)
    (hT : 0 ≤ T) (hr : 0 < r) (hb : Bnd P (peakError k L lam U T) (varianceSum n * r^2)) :
    Integrable (peakChange U T) P ∧ (∫ x, peakChange U T x ∂P) / (activeCount n : ℝ) ≤
      2 * (varianceSum n / (activeCount n : ℝ)) * r := by
  have hc' : Continuous (fun z : (Fin d → ℂ) × ℝ => ∑ i, |change U z.2 i z.1|) := by
    have c (i) : Continuous (fun z : (Fin d → ℂ) × ℝ => U z.1 z.2 i) := (continuous_apply i).comp hc
    unfold change
    fun_prop
  have hp : Continuous (peakChange U T) :=
    isCompact_Icc.continuous_sSup (f := fun x t => ∑ i, |change U t i x|) hc'
  have hn' (x) : 0 ≤ peakChange U T x := by
    have h := hc'.comp (show Continuous (fun s : ℝ => (x,s)) by fun_prop)
    change Continuous (fun s => ∑ i, |change U s i x|) at h
    exact (Finset.sum_nonneg (s := Finset.univ) (fun i _ => abs_nonneg (change U 0 i x))).trans
      (le_csSup (isCompact_Icc.image h).bddAbove (mem_image_of_mem _ (left_mem_Icc.mpr hT)))
  have a := (hb.plus ((hm.mass_int hn hk).scale (sq_nonneg r))).scale (inv_nonneg.mpr hr.le)
  have hle (x) : peakChange U T x ≤ r⁻¹ * (peakError k L lam U T x + r^2 * mass x) := by
    apply csSup_le (Set.Nonempty.image _ (nonempty_Icc.mpr hT))
    rintro _ ⟨t,ht,rfl⟩
    rw [le_inv_mul_iff₀ hr]
    exact (change_pt hu hg hr x t).trans (add_le_add_left (peak_ge k L lam hc ht x) _)
  have A := a.dom hp.aestronglyMeasurable hn' hle
  refine ⟨A.1, (div_le_div_of_nonneg_right A.2 (Nat.cast_nonneg _)).trans ?_⟩
  rw [show r⁻¹ * (varianceSum n * r^2 + r^2 * varianceSum n) = 2*varianceSum n*r by field_simp; ring]
  exact le_of_eq (by ring)

lemma flow_cont (hc : Continuous (Function.uncurry U)) (t : ℝ) :
    Continuous (fun x => U x t) := hc.comp (show Continuous (fun x : Fin d → ℂ => (x,t)) by fun_prop)
end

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
  -- The fourth moment estimate only uses the cubic identity, which allows repeated modes.
  clear hk
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨U, hu, huniq, hc⟩ := dynamics k L lam
  refine ⟨U,hu,huniq,flow_cont hc,fun x => (hu x).cons,?_⟩
  intro n P hn hs hP hm T hT
  have hg : 0 < coupling L lam := by unfold coupling; positivity
  have he := four_est hg.le hw hu hc hm hn hT
  have hμ : 0 < rate L lam n := mul_pos hg hs
  have h := change_est hu hc hg.le hm hn (by decide) hT
    (show 0 < Real.sqrt (rate L lam n) * (1+2*T)^2 by positivity)
    (by rw [mul_pow, Real.sq_sqrt hμ.le, ← pow_mul]; convert he using 1; ring)
  exact ⟨he.1,h.1,he.2,by rw [mul_assoc _ (Real.sqrt _)]; exact h.2⟩

/-! ## The higher moment estimate -/

section
open Set
def coef (g R : ℝ) (p : ℕ) := 4*g*R^3*(g*R^2)^(p-2)

lemma scalar_even {g R u v b r : ℝ} (hg : 0 ≤ g) (hR : 0 < R) (hu : 0 ≤ u)
    (_hv : 0 ≤ v) (hb : 0 ≤ b) (hr : u ≤ v+r) {p : ℕ} (hp : 2 ≤ p) :
    4*g*u^3*b ≤ 8/R*(r^2 + g/2*u^4) + (8*g*(3*v^4+b^4) + coef g R p * b^(2*p)) := by
  have hc : 0 ≤ coef g R p := by unfold coef; positivity
  by_cases h : u ≤ 2*v
  · refine le_add_of_nonneg_of_le (by positivity) (le_add_of_le_of_nonneg ?_ (by positivity))
    have e := mul_le_mul_of_nonneg_left (young4 v b) hg
    have e' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu h 3) (mul_nonneg hg hb)
    linarith
  by_cases hs : g*R^2*b^2 ≤ 1
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have e : u^2 ≤ (2*r)^2 := pow_le_pow_left₀ hu (by linarith) _
    have a := mul_le_mul_of_nonneg_right hs (sq_nonneg u)
    have c := mul_nonneg hg (sq_nonneg (u^2 - R*b*u))
    field_simp
    linarith [show 0 ≤ g*u^4 by positivity]
  by_cases hm : R*b ≤ u
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have a := mul_le_mul_of_nonneg_left hm (show 0 ≤ g*u^3 by positivity)
    field_simp
    linarith [sq_nonneg r]
  refine le_add_of_nonneg_of_le (by positivity) (le_add_of_nonneg_of_le (by positivity) ?_)
  have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu (le_of_not_ge hm) 3)
    (show 0 ≤ 4*g*b by positivity)
  have a := mul_le_mul_of_nonneg_left (one_le_pow₀ (le_of_not_ge hs) (n := p-2))
    (show 0 ≤ 4*g*R^3*b^4 by positivity)
  rw [show 2*p = 4 + 2*(p-2) by omega, pow_add, pow_mul]
  rw [mul_pow] at a
  unfold coef
  linarith

variable {d p : ℕ} {k : Fin d → Vec} {L lam R T : ℝ} {U : (Fin d → ℂ) → ℝ → Fin d → ℂ}
  {α : Type} [Fintype α] {q : α → Point} {n : Fin d → ℝ} {P : Measure (Fin d → ℂ)}

def forcing (k : Fin d → Vec) (L lam R : ℝ) (p : ℕ) (q : α → Point) (s : ℝ) (x : Fin d → ℂ) :=
  8 * coupling L lam * (3 * force k L q (fun _ => 1) 2 s x + force k L q (wt k L) 2 s x) +
  coef (coupling L lam) R p * force k L q (wt k L) p s x

lemma Grid.slope_even (H : Grid k q) (hk : Function.Injective k) (hg : 0 ≤ coupling L lam)
    (hR : 0 < R) (hp : 2 ≤ p) (t : ℝ) (x : Fin d → ℂ) (U : (Fin d → ℂ) → ℝ → Fin d → ℂ) :
    slope k L lam t x (U x t) ≤ 8/R * errorEnergy k L lam U t x + forcing k L lam R p q t x := by
  refine (H.slope_le hg t x (U x t)).trans (le_trans ?_
    (add_le_add_left (mul_le_mul_of_nonneg_left (H.err_low hk U L lam t x) (by positivity : 0 ≤ 8/R)) _))
  unfold forcing force
  simp only [Complex.ofReal_one, one_mul, ← Finset.expect_add_distrib, Finset.mul_expect]
  apply Finset.expect_le_expect
  intro u _
  have h : wave k (U x t - freeWave k L t x) (q u) =
      wave k (U x t) (q u) - wave k (freeWave k L t x) (q u) := by
    simp [wave, sub_mul, Finset.sum_sub_distrib]
  apply scalar_even hg hR (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) _ hp
  rw [h]
  exact le_add_of_sub_left_le (norm_sub_norm_le _ _)

lemma forcing_nn (k : Fin d → Vec) (hg : 0 ≤ coupling L lam) (hR : 0 ≤ R)
    (p : ℕ) (q : α → Point) (t : ℝ) (x : Fin d → ℂ) : 0 ≤ forcing k L lam R p q t x := by
  unfold forcing coef
  exact add_nonneg (mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by norm_num)
    (force_nn _ _ _ _ _ _ _)) (force_nn _ _ _ _ _ _ _))) (mul_nonneg (by positivity)
      (force_nn _ _ _ _ _ _ _))

lemma forcing_ct (k : Fin d → Vec) (L lam R : ℝ) (p : ℕ) (q : α → Point) :
    Continuous (Function.uncurry (forcing k L lam R p q)) := by
  exact (continuous_const.mul ((continuous_const.mul (force_cont k L q (fun _ => 1) 2)).add
    (force_cont k L q (wt k L) 2))).add (continuous_const.mul (force_cont k L q (wt k L) p))

lemma Grid.even_point (H : Grid k q) (hk : Function.Injective k) (hg : 0 ≤ coupling L lam)
    (hp : 2 ≤ p) (x : Fin d → ℂ) (hu : Solves k L lam x (U x))
    (hc : Continuous (Function.uncurry U)) (hT : 0 ≤ T) :
    peakError k L lam U T x ≤ 2 * (coupling L lam / 2 * quartic k x +
      ∫ s in (0:ℝ)..T, forcing k L lam (16*T) p q s x) := by
  let A := peakError k L lam U T x
  have ha : 0 ≤ A := (err_nn k hg U 0 x).trans (peak_ge k L lam hc (left_mem_Icc.mpr hT) x)
  suffices A ≤ A/2 + (coupling L lam / 2 * quartic k x +
      ∫ s in (0:ℝ)..T, forcing k L lam (16*T) p q s x) by unfold A at *; linarith
  apply csSup_le (Set.Nonempty.image _ (nonempty_Icc.mpr hT))
  rintro _ ⟨t,ht,rfl⟩
  rcases hT.eq_or_lt with h0 | h0
  · subst T
    have e : t = 0 := le_antisymm ht.2 ht.1
    simp only [e, err_zero x hu, intervalIntegral.integral_same, add_zero]
    exact le_add_of_nonneg_left (by positivity)
  let f := fun s => forcing k L lam (16*T) p q s x
  have hf := (forcing_ct k L lam (16*T) p q).comp (show Continuous (fun s : ℝ => (s,x)) by fun_prop)
  change Continuous f at hf
  have D (s) (hs : s ∈ Icc 0 T) : ∃ y, HasDerivAt (fun u => errorEnergy k L lam U u x) y s ∧
      y ≤ 8/(16*T)*A + f s := by
    exact ⟨_, err_der x hu s, (H.slope_even hk hg (by positivity : 0 < 16*T) hp s x U).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (peak_ge k L lam hc hs x) (by positivity)) _)⟩
  have a := integrate_le (g := fun s => 8/(16*T)*A + f s) ht (continuous_const.add hf)
    (fun s => add_nonneg (by positivity) (forcing_nn k hg (by positivity) p q s x)) D
  rw [err_zero x hu, intervalIntegral.integral_add intervalIntegrable_const (hf.intervalIntegrable _ _),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    show T * (8/(16*T)*A) = A/2 by field_simp; ring] at a
  unfold f at a
  linarith

lemma coef_eq (g T S : ℝ) (hp : 2 ≤ p) :
    2 * T * coef g (16*T) p * (p.factorial * S^p) =
      S * (256^p * (p.factorial : ℝ) / 2 * (g*S)^(p-1) * T^(2*p)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hp
  unfold coef
  rw [show 2+m-2 = m by omega, show 2+m-1 = 1+m by omega]
  simp only [pow_add, mul_pow, pow_mul]
  ring

lemma even_est [Nonempty (Fin d)] [IsProbabilityMeasure P] (hk : Function.Injective k)
    (hg : 0 ≤ coupling L lam) (hw : ∀ i, freqSq L (k i) ≤ 1) (hp : 2 ≤ p)
    (hu : ∀ x, Solves k L lam x (U x)) (hc : Continuous (Function.uncurry U))
    (hm : Matches (2*p) n P) (hn : ∀ i, 0 ≤ n i) (hT : 0 ≤ T) :
    Bnd P (peakError k L lam U T) (varianceSum n * evenBound p (rate L lam n) T) := by
  obtain ⟨β,i,ne,q,H⟩ := grid_exists k
  have a := H.initial hg hm hn (by omega)
  have b := Bnd.time hT (forcing_ct k L lam (16*T) p q) (forcing_nn k hg (by positivity) p q)
    (fun t => ((((hm.force_bnd hn k L q (w := fun _ => 1) (by simp) (m := 2)
      (by omega) t).scale (show (0:ℝ) ≤ 3 by norm_num)).plus
        (hm.force_bnd hn k L q (wt_le hw) (m := 2) (by omega) t)).scale
          (show 0 ≤ 8*coupling L lam by positivity)).plus
        ((hm.force_bnd hn k L q (wt_le hw) le_rfl t).scale
          (show 0 ≤ coef (coupling L lam) (16*T) p by unfold coef; positivity)))
  have h := ((a.plus b).scale (show (0:ℝ) ≤ 2 by norm_num)).dom
    (peak_cont k L lam T hc).aestronglyMeasurable
    (fun x => (err_nn k hg U 0 x).trans (peak_ge k L lam hc (left_mem_Icc.mpr hT) x))
    (fun x => H.even_point hk hg hp x (hu x) hc hT)
  convert h using 1
  unfold evenBound rate
  rw [mul_add (varianceSum n), ← coef_eq _ _ _ hp]
  norm_num [show Nat.factorial 2 = 2 by decide]
  ring
end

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
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨U, hu, _, hc⟩ := dynamics k L lam
  refine ⟨U,hu,flow_cont hc,?_⟩
  intro n P hn hs hP hm T hT
  have hg : 0 < coupling L lam := by unfold coupling; positivity
  have he := even_est hk hg.le hw hp hu hc hm hn hT
  have hμ : 0 < rate L lam n := mul_pos hg hs
  have hb : 0 < evenBound p (rate L lam n) T := by unfold evenBound; positivity
  have h := change_est hu hc hg.le hm hn (by omega) hT (Real.sqrt_pos.mpr hb)
    (by rw [Real.sq_sqrt hb.le]; exact he)
  exact ⟨he.1,h.1,he.2,h.2⟩

/-! ## Symmetries and moments of the square with independent amplitudes -/

section
abbrev Box4 := Fin 4 → ℂ
abbrev Q4 := gaussianLaw unitSpectrum
abbrev circ := (pairLaw 1).map pack
def diag (x : Box4) := x 1 * x 2 * star (x 0) * star (x 3)

lemma law_pi : Q4 = Measure.pi (fun _ : Fin 4 => circ) :=
  Measure.pi_map_pi (μ := fun _ : Fin 4 => pairLaw 1) (f := fun _ => pack)
    (fun _ => by unfold pack; fun_prop)

lemma circ_inv {c : ℂ} (hc : ‖c‖ = 1) : circ.map (fun x => c*x) = circ := by
  apply Measure.ext_of_charFun
  ext1 t
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_apply]
  unfold circ
  rw [integral_map (by unfold pack; fun_prop) (by fun_prop),
    integral_map (by unfold pack; fun_prop) (by fun_prop), char_pair zero_le_one c t]
  simpa only [hc, norm_one, one_mul, one_pow] using (char_pair zero_le_one 1 t).symm

def turn (j : Fin 4) (c : ℂ) (x : Box4) (i : Fin 4) := (if i = j then c else 1) * x i

lemma turn_int (j : Fin 4) {c : ℂ} (hc : ‖c‖ = 1) {f : Box4 → ℝ} (hf : Measurable f) :
    (∫ x, f (turn j c x) ∂Q4) = ∫ x, f x ∂Q4 := by
  have h (i : Fin 4) : ‖if i = j then c else (1:ℂ)‖ = 1 := by split <;> simp [hc]
  have hm : Measurable (turn j c) := by unfold turn; fun_prop
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable, law_pi]
  unfold turn
  rw [Measure.pi_map_pi (f := fun i z => (if i = j then c else 1)*z) (by intro i; fun_prop)]
  simp_rw [fun i => circ_inv (h i)]

lemma neg_current (j : Fin 4) (x : Box4) : current (turn j (-1) x) = -current x := by
  fin_cases j <;> norm_num [turn,current]

lemma current_meas : Continuous current := by unfold current; fun_prop
lemma bias_cont : Continuous bias :=
  (continuous_const.mul current_meas).div (continuous_const.add (current_meas.pow 2))
    (fun x => ne_of_gt (by positivity))

lemma neg_bias (j : Fin 4) (x : Box4) : bias (turn j (-1) x) = -bias x := by
  simp [bias,neg_current,neg_div]

lemma odd_int (j : Fin 4) {f : Box4 → ℝ} (hf : Measurable f)
    (h : ∀ x, f (turn j (-1) x) = -f x) : (∫ x, f x ∂Q4) = 0 := by
  have e := turn_int j (by simp : ‖(-1:ℂ)‖ = 1) hf
  simp_rw [h,integral_neg] at e
  linarith

lemma mean_J : (∫ x, current x ∂Q4) = 0 := odd_int 0 current_meas.measurable (neg_current 0)
lemma mean_h : (∫ x, bias x ∂Q4) = 0 := odd_int 0 bias_cont.measurable (neg_bias 0)

lemma diag_pow (m : ℕ) : (∫ x, ‖diag x‖^(2*m) ∂Q4) = (m.factorial : ℝ)^4 := by
  have e (x : Box4) : ‖diag x‖^(2*m) = ∏ i, ‖x i‖^(2*m) := by
    simp [diag,Fin.prod_univ_succ,mul_pow]
    ring
  simp_rw [e]
  rw [law_pi, integral_fintype_prod_eq_prod (fun (_ : Fin 4) (z : ℂ) => ‖z‖^(2*m))]
  have h : (∫ z, ‖z‖^(2*m) ∂circ) = (m.factorial : ℝ) := by
    rw [integral_map (by unfold pack; fun_prop) (by fun_prop)]
    have a := radial_moment (P := pairLaw 1) (fun z => ‖pack z‖^2) 1
      (fun t ht => mg_pair zero_le_one ht) m
    simpa only [pow_mul,one_pow,mul_one] using a.2
  simp [h]

lemma diag_two : Integrable (fun x => ‖diag x‖^2) Q4 ∧ (∫ x, ‖diag x‖^2 ∂Q4) = 1 := by
  have h : (∫ x, ‖diag x‖^2 ∂Q4) = 1 := by simpa using diag_pow 1
  exact ⟨by by_contra hi; rw [integral_undef hi] at h; norm_num at h,h⟩

lemma diag_four : Integrable (fun x => ‖diag x‖^4) Q4 ∧ (∫ x, ‖diag x‖^4 ∂Q4) = 16 := by
  have h : (∫ x, ‖diag x‖^4 ∂Q4) = 16 := by convert diag_pow 2; norm_num [Nat.factorial]
  exact ⟨by by_contra hi; rw [integral_undef hi] at h; norm_num at h,h⟩

lemma J_le (x : Box4) : |current x| ≤ ‖diag x‖ := Complex.abs_im_le_norm _

lemma J_two : Integrable (fun x => current x ^ 2) Q4 ∧ (∫ x, current x^2 ∂Q4) = 1/2 := by
  have hi : Integrable (fun x => current x ^ 2) Q4 := by
    refine diag_two.1.mono' (current_meas.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    simpa using pow_le_pow_left₀ (abs_nonneg _) (J_le x) 2
  have e (x : Box4) : current (turn 1 Complex.I x)^2 = ‖diag x‖^2 - current x^2 := by
    have h : diag (turn 1 Complex.I x) = Complex.I * diag x := by
      norm_num [diag,turn]; ring
    change (diag _).im ^ 2 = _ - (diag x).im ^ 2
    rw [h, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  have h := turn_int 1 Complex.norm_I (current_meas.pow 2).measurable
  change (∫ x, current (turn 1 Complex.I x)^2 ∂Q4) = ∫ x, current x^2 ∂Q4 at h
  simp_rw [e, integral_sub diag_two.1 hi, diag_two.2] at h
  exact ⟨hi,by linarith⟩

lemma J_int : Integrable current Q4 := by
  refine (J_two.1.add (integrable_const 1)).mono' current_meas.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  nlinarith [sq_nonneg (|current x| - 1), sq_abs (current x)]

lemma mass_three : Integrable (fun x => mass x ^ 3) Q4 ∧ (∫ x, mass x^3 ∂Q4) = 120 := by
  have mg (t : ℝ) (ht : 0 < 1-t) : mgf mass Q4 t = 1 / (1-t)^4 := by
    unfold mgf mass Q4 gaussianLaw
    rw [integral_map (by fun_prop) (by apply Continuous.aestronglyMeasurable; fun_prop)]
    simp_rw [Finset.mul_sum,Real.exp_sum]
    change (∫ x, ∏ i : Fin 4, Real.exp (t * ‖pack (x i)‖^2) ∂Measure.pi fun _ => pairLaw 1) = _
    rw [integral_fintype_prod_eq_prod (fun (_ : Fin 4) (z : ℝ × ℝ) => Real.exp (t * ‖pack z‖^2))]
    have a := mg_pair (v := 1) zero_le_one (t := t) (by simpa only [one_mul] using ht)
    change (∏ _ : Fin 4, ∫ z, Real.exp (t * ‖pack z‖^2) ∂pairLaw 1) = _
    simp [a]
  have ho : IsOpen {t : ℝ | 0 < 1-t} := isOpen_lt continuous_const (by fun_prop)
  have hi : 0 ∈ interior (integrableExpSet mass Q4) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [ho.mem_nhds (show (0:ℝ) ∈ {t | 0 < 1-t} by simp)] with t ht
    exact mgf_pos_iff.mp (by rw [mg t ht]; exact one_div_pos.mpr (pow_pos ht _))
  have D (j : ℕ) (t : ℝ) (ht : 0 < 1-t) :
      iteratedDeriv j (mgf mass Q4) t = ((3+j).factorial : ℝ) / 6 / (1-t)^(4+j) := by
    induction j generalizing t with
    | zero => norm_num [mg t ht, Nat.factorial]
    | succ j ih =>
      have he : iteratedDeriv j (mgf mass Q4) =ᶠ[nhds t]
          fun s => ((3+j).factorial : ℝ) / 6 / (1-s)^(4+j) :=
        Filter.eventually_of_mem (ho.mem_nhds ht) fun s hs => ih s hs
      rw [iteratedDeriv_succ, he.deriv_eq, ((hasDerivAt_const t (((3+j).factorial : ℝ)/6)).fun_div
        (((hasDerivAt_id' t).const_sub 1).fun_pow (4+j)) (by positivity)).deriv,
        show 4+j-1 = 3+j by omega,
        show 3+j.succ = (3+j)+1 by omega, Nat.factorial_succ]
      push_cast
      field_simp
      ring
  refine ⟨integrable_pow_of_mem_interior_integrableExpSet hi 3, ?_⟩
  have h := D 3 0 (by norm_num)
  rw [iteratedDeriv_mgf_zero hi] at h
  norm_num [Nat.factorial] at h
  exact h

end

/-! ## The coordinated law and its marginals -/

section
open MeasureTheory ProbabilityTheory Set

lemma bias_bd (x : Box4) : |bias x| ≤ 1 := by
  rw [bias,abs_div,abs_of_pos (show 0 < 16 + current x^2 by positivity),div_le_iff₀ (by positivity),abs_mul]
  norm_num
  nlinarith [sq_nonneg (|current x|-4), sq_abs (current x)]

lemma bias_int : Integrable bias Q4 :=
  (integrable_const (1:ℝ)).mono' bias_cont.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa using bias_bd x)

lemma bias_mul {f : Box4 → ℝ} (hf : Integrable f Q4) :
    Integrable (fun x => bias x * f x) Q4 :=
  hf.bdd_mul bias_cont.aestronglyMeasurable (c := 1) (ae_of_all _ fun x => by simpa using bias_bd x)

variable {δ : ℝ}

lemma ratio_bd (hd : 0 < δ) (x : Box4) : 1-δ ≤ densityRatio δ x ∧ densityRatio δ x ≤ 1+δ := by
  have a := abs_le.mp (bias_bd x)
  unfold densityRatio
  constructor <;> nlinarith [a.1,a.2]

lemma ratio_pos (hd : 0 < δ) (hd' : δ < 1) (x : Box4) : 0 < densityRatio δ x :=
  (sub_pos.mpr hd').trans_le (ratio_bd hd x).1

lemma ratio_ct (δ : ℝ) : Continuous (densityRatio δ) :=
  continuous_const.add (continuous_const.mul bias_cont)

lemma coord_eq (hd : 0 < δ) (hd' : δ < 1) (f : Box4 → ℝ) :
    (∫ x, f x ∂coordinated δ) = ∫ x, densityRatio δ x * f x ∂Q4 := by
  rw [coordinated,integral_withDensity_eq_integral_toReal_smul
    (ratio_ct δ).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [fun x => ENNReal.toReal_ofReal (ratio_pos hd hd' x).le,smul_eq_mul,Q4]

lemma coord_int (hd : 0 < δ) (hd' : δ < 1) {f : Box4 → ℝ} (hf : Integrable f Q4) :
    Integrable f (coordinated δ) := by
  rw [coordinated,integrable_withDensity_iff (ratio_ct δ).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [fun x => ENNReal.toReal_ofReal (ratio_pos hd hd' x).le]
  apply hf.mul_bdd (ratio_ct δ).aestronglyMeasurable (c := 1+δ)
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_pos (ratio_pos hd hd' x)]
    exact (ratio_bd hd x).2

lemma coord_mean (hd : 0 < δ) (hd' : δ < 1) {f : Box4 → ℝ} (hf : Integrable f Q4) :
    (∫ x, f x ∂coordinated δ) = (∫ x, f x ∂Q4) + δ * ∫ x, bias x * f x ∂Q4 := by
  rw [coord_eq hd hd']
  simp only [densityRatio,add_mul,one_mul,mul_assoc]
  rw [integral_add hf ((bias_mul hf).const_mul δ), integral_const_mul]

lemma coord_prob (hd : 0 < δ) (hd' : δ < 1) : IsProbabilityMeasure (coordinated δ) := by
  have : IsFiniteMeasure (coordinated δ) := (integrable_const_iff_isFiniteMeasure
    (one_ne_zero : (1:ℝ) ≠ 0)).mp (coord_int hd hd' (integrable_const _))
  have h := coord_mean hd hd' (f := fun _ => 1) (integrable_const _)
  simp only [integral_const,smul_eq_mul,mul_one,mean_h,mul_zero,add_zero] at h
  exact ⟨by rw [← ENNReal.ofReal_toReal (measure_ne_top (coordinated δ) univ),
    ← Measure.real, h]; simp [Measure.real]⟩

lemma coord_three (hd : 0 < δ) (hd' : δ < 1) : Matches 3 unitSpectrum (coordinated δ) := by
  have := coord_prob hd hd'
  intro s hs
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show s.card < (Finset.univ : Finset (Fin 4)).card by simp; omega)
  let r := fun (x : Box4) (i : ↥s) => x i.val
  have hr : Measurable r := by unfold r; fun_prop
  ext B hB
  rw [Measure.map_apply hr hB, Measure.map_apply hr hB]
  let A := r ⁻¹' B
  have hA := hr hB
  let f := A.indicator (fun _ => (1:ℝ))
  have hf : Integrable f Q4 := (integrable_const _).indicator hA
  have hf' (x) : f (turn j (-1) x) = f x := by
    have he : r (turn j (-1) x) = r x := by
      ext i
      have hne : i.val ≠ j := by intro e; exact hj (e ▸ i.property)
      simp [r,turn,hne]
    have hh : turn j (-1) x ∈ A ↔ x ∈ A := by change r (turn j (-1) x) ∈ B ↔ r x ∈ B; rw [he]
    by_cases hx : x ∈ A
    · rw [show f = A.indicator (fun _ => (1:ℝ)) from rfl, indicator_of_mem (hh.mpr hx),indicator_of_mem hx]
    · simp only [f,indicator_of_notMem hx, indicator_of_notMem (mt hh.mp hx)]
  have h := odd_int j (f := fun x => bias x * f x)
    (bias_cont.measurable.mul (measurable_const.indicator hA))
    (fun x => by rw [neg_bias,hf',neg_mul])
  have a := coord_mean hd hd' hf
  rw [h,mul_zero,add_zero] at a
  apply (measureReal_eq_measureReal_iff).mp
  change (∫ x, (r ⁻¹' B).indicator (1 : Box4 → ℝ) x ∂coordinated δ) = ∫ x, (r ⁻¹' B).indicator (1 : Box4 → ℝ) x ∂Q4 at a
  simpa only [integral_indicator_one hA] using a

lemma bias_J_lower : 1/12 ≤ ∫ x, bias x * current x ∂Q4 := by
  have a := J_two.1
  have b := diag_four.1
  have e : ∀ x, current x^2/3 - (16*current x^2 + ‖diag x‖^4)/288 ≤ bias x * current x := by
    intro x
    have h : current x^4 ≤ ‖diag x‖^4 := by simpa [show ∀ y : ℝ, |y|^4 = y^4 from fun y => (by rw [show 4 = 2*2 by decide,pow_mul,sq_abs,pow_mul])] using pow_le_pow_left₀ (abs_nonneg _) (J_le x) 4
    refine le_trans (b := current x^2/3 - (16*current x^2 + current x^4)/288) (by linarith) ?_
    unfold bias
    field_simp
    nlinarith only [mul_nonneg (sq_nonneg (current x)) (sq_nonneg (current x^2-32))]
  refine le_trans ?_ (integral_mono ((a.div_const 3).sub (((a.const_mul 16).add b).div_const 288))
    (bias_mul J_int) e)
  simp only [Pi.sub_apply,Pi.add_apply]
  erw [integral_sub (a.div_const 3) (((a.const_mul 16).add b).div_const 288),
    integral_div,integral_div,integral_add (a.const_mul 16) b, integral_const_mul,
    J_two.2,diag_four.2]
  norm_num

lemma coord_J (hd : 0 < δ) (hd' : δ < 1) :
    δ/12 ≤ ∫ x, current x ∂coordinated δ := by
  rw [coord_mean hd hd' J_int, mean_J, zero_add]
  linarith [mul_le_mul_of_nonneg_left bias_J_lower hd.le]

lemma coord_not_four (hd : 0 < δ) (hd' : δ < 1) : ¬ Matches 4 unitSpectrum (coordinated δ) := by
  intro h
  have e := h.transfer Finset.univ (by simp) current_meas
    (fun x y he => congrArg current (funext fun i => he i (by simp))) J_int
  linarith [e.2,mean_J,coord_J hd hd']

lemma bias_two : Integrable (fun x => bias x^2) Q4 ∧
    1/72 ≤ (∫ x, bias x^2 ∂Q4) ∧ (∫ x, bias x^2 ∂Q4) ≤ 1/8 := by
  have hi : Integrable (fun x => bias x^2) Q4 := by simpa [sq] using bias_mul bias_int
  have a := J_two.1
  have b := bias_mul J_int
  have l := integral_mono (b.const_mul 12) ((hi.const_mul 36).add a)
    (show (fun x => 12*(bias x*current x)) ≤ _ from fun x => by
      simp only [Pi.add_apply]; nlinarith [sq_nonneg (6*bias x - current x)])
  simp only [Pi.add_apply] at l
  rw [integral_const_mul,integral_add (hi.const_mul 36) a,integral_const_mul,J_two.2] at l
  refine ⟨hi, by linarith [bias_J_lower], ?_⟩
  have h (x) : bias x^2 ≤ current x^2/4 := by
    have e : |bias x| ≤ |current x|/2 := by
      rw [bias, abs_div, abs_of_pos (show 0 < 16 + current x^2 by positivity), abs_mul]
      norm_num
      field_simp
      nlinarith [mul_nonneg (abs_nonneg (current x)) (sq_nonneg (current x))]
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) e 2, sq_abs (bias x),sq_abs (current x)]
  refine (integral_mono hi (a.div_const 4) h).trans ?_
  rw [integral_div,J_two.2]
  norm_num

end

/-! ## Entropy bounds -/

section
open MeasureTheory ProbabilityTheory Set

lemma log_lower {y : ℝ} (hy : 0 < y) (hy' : y ≤ 2) :
    (y-1)^2/4 ≤ y*Real.log y - (y-1) := by
  let f := fun x => x*Real.log x - (x-1) - (x-1)^2/4
  let g := fun x => Real.log x - (x-1)/2
  have D (x : ℝ) (hx : 0 < x) : HasDerivAt f (g x) x := by
    convert (((hasDerivAt_id' x).fun_mul (Real.hasDerivAt_log hx.ne')).sub
      ((hasDerivAt_id' x).sub_const 1)).sub ((((hasDerivAt_id' x).sub_const 1).fun_pow 2).div_const 4) using 1
    unfold g
    field_simp
    ring
  have h1 : f 1 = 0 := by simp [f]
  apply sub_nonneg.mp
  change 0 ≤ f y
  rcases lt_trichotomy y 1 with h | h | h
  · obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope f g h
      (fun x hx => (D x (hy.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => D x (hy.trans hx.1))
    have a : g c ≤ 0 := by
      unfold g
      linarith [Real.log_le_sub_one_of_pos (hy.trans hc.1), hc.2]
    rw [e,h1,div_le_iff₀ (by linarith)] at a
    linarith
  · exact h ▸ h1.ge
  obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope f g h
    (fun x hx => (D x (zero_lt_one.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => D x (zero_lt_one.trans hx.1))
  have a : 0 ≤ g c := by
    unfold g
    have cp := zero_lt_one.trans hc.1
    have b : (c-1)/2 ≤ 1-c⁻¹ := by
      field_simp
      nlinarith [hc.1, hc.2]
    linarith [Real.one_sub_inv_le_log_of_pos cp]
  rw [e,h1] at a
  have b := mul_nonneg a (sub_nonneg.mpr h.le)
  rw [div_mul_cancel₀ _ (by linarith)] at b
  linarith

variable {δ : ℝ}
lemma entropy (hd : 0 < δ) (hd' : δ < 1) :
    Integrable (fun x => Real.log (densityRatio δ x)) (coordinated δ) ∧
    δ ^ 2 / 1152 ≤ informationPerMode δ ∧ informationPerMode δ ≤ δ ^ 2 / 32 := by
  let l := fun x => Real.log (densityRatio δ x)
  have hi : Integrable l Q4 := by
    refine (integrable_const (|Real.log (1-δ)|+|Real.log (1+δ)|)).mono'
      ((ratio_ct δ).log (fun x => (ratio_pos hd hd' x).ne')).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_le]
    unfold l
    constructor
    · linarith [Real.log_le_log (sub_pos.mpr hd') (ratio_bd hd x).1, neg_le_abs (Real.log (1-δ)),
        abs_nonneg (Real.log (1+δ))]
    · linarith [Real.log_le_log (ratio_pos hd hd' x) (ratio_bd hd x).2, le_abs_self (Real.log (1+δ)),
        abs_nonneg (Real.log (1-δ))]
  refine ⟨coord_int hd hd' hi,?_⟩
  let F := fun x => densityRatio δ x * l x - δ*bias x
  have hf : Integrable F Q4 := by
    have e : Integrable (fun x => densityRatio δ x * l x) Q4 :=
      hi.bdd_mul (ratio_ct δ).aestronglyMeasurable (c := 1+δ) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs,abs_of_pos (ratio_pos hd hd' x)]; exact (ratio_bd hd x).2)
    exact e.sub (bias_int.const_mul δ)
  have he : informationPerMode δ = (∫ x, F x ∂Q4)/4 := by
    have j : Integrable (fun x => densityRatio δ x * l x) Q4 := by
      convert hf.add (bias_int.const_mul δ) using 1
      ext x
      simp [F]
    unfold informationPerMode F
    rw [integral_sub j (bias_int.const_mul δ), integral_const_mul,mean_h, mul_zero,sub_zero,coord_eq hd hd']
  have h (x) : δ^2/4*bias x^2 ≤ F x ∧ F x ≤ δ^2*bias x^2 := by
    have hp := ratio_pos hd hd' x
    have a := log_lower hp (show densityRatio δ x ≤ 2 by linarith [(ratio_bd hd x).2])
    have b := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) hp.le
    unfold F l densityRatio
    unfold densityRatio at a b
    constructor <;> linarith
  have a := integral_mono (bias_two.1.const_mul (δ^2/4)) hf (fun x => (h x).1)
  have b := integral_mono hf (bias_two.1.const_mul (δ^2)) (fun x => (h x).2)
  rw [integral_const_mul] at a b
  rw [he]
  constructor
  · linarith [mul_le_mul_of_nonneg_left bias_two.2.1 (sq_nonneg δ)]
  · linarith [mul_le_mul_of_nonneg_left bias_two.2.2 (sq_nonneg δ)]

end

/-! ## Exact evolution of the resonant square -/

section
open MeasureTheory ProbabilityTheory Set
def side := 4 * Real.pi
def X (x : Box4) (i : Fin 4) := ‖x i‖^2
lemma mass4 (x : Box4) : mass x = X x 0 + X x 1 + X x 2 + X x 3 := by
  simp [mass,X,Fin.sum_univ_succ]
  ring
lemma castX (x : Box4) (i : Fin 4) : (X x i : ℂ) = star (x i)*x i := by
  rw [X,Complex.ofReal_pow,Complex.star_def,Complex.conj_mul']

def cross4 (x : Box4) : Box4 :=
  ![x 1*x 2*star (x 3),x 0*x 3*star (x 2),x 0*x 3*star (x 1),x 1*x 2*star (x 0)]

set_option maxHeartbeats 2000000 in
lemma cube4 (x : Box4) (i : Fin 4) :
    cubic rectangle x i = ((2*mass x-X x i : ℝ) : ℂ) * x i + 2*cross4 x i := by
  rw [mass4,Complex.ofReal_sub,Complex.ofReal_mul]
  simp only [Complex.ofReal_add,castX,Complex.ofReal_ofNat]
  fin_cases i <;> norm_num [cubic,Fin.sum_univ_succ,rectangle,cross4,Prod.ext_iff] <;> ring

def omega4 : Fin 4 → ℝ := ![1/4,1/2,1/2,3/4]
lemma freq4 (i : Fin 4) : freqSq side (rectangle i) = omega4 i := by
  have e : 2*Real.pi/side = 1/2 := by unfold side; field_simp; norm_num
  rw [freqSq,e]
  fin_cases i <;> norm_num [rectangle,omega4]

lemma rhs4 (lam : ℝ) (x : Box4) (i : Fin 4) :
    rhs rectangle side lam x i =
      -Complex.I * ((omega4 i : ℂ)*x i + (coupling side lam : ℂ) *
        (((2*mass x-X x i : ℝ) : ℂ)*x i + 2*cross4 x i)) := by
  rw [rhs,freq4,cube4]

lemma cross_im (x : Box4) (i : Fin 4) : (star (x i)*cross4 x i).im = direction i * current x := by
  fin_cases i <;> norm_num [cross4,direction,current] <;> ring

variable {a : ℝ → Box4} {x : Box4} {lam : ℝ}
lemma intensity_der (h : Solves rectangle side lam x a) (i : Fin 4) (t : ℝ) :
    HasDerivAt (fun s => X (a s) i) (4*coupling side lam * (direction i * current (a t))) t := by
  convert der_sq (hasDerivAt_pi.mp (h.der t) i) using 1
  · rfl
  rw [rhs4,← cross_im]
  simp
  ring

def spin (x : Box4) := X x 1 + X x 2 - X x 0 - X x 3
def triple (x : Box4) := (X x 0 + X x 3)*X x 1*X x 2 - (X x 1 + X x 2)*X x 0*X x 3
def speed (g : ℝ) (x : Box4) :=
  Complex.I * (g : ℂ) * ((spin x : ℂ) * diag x + 2 * (triple x : ℂ))

set_option maxHeartbeats 1200000 in
lemma diag_poly (lam : ℝ) (x : Box4) :
    let v := rhs rectangle side lam x
    ((v 1*x 2 + x 1*v 2)*star (x 0) + x 1*x 2*star (v 0))*star (x 3) +
      x 1*x 2*star (x 0)*star (v 3) = speed (coupling side lam) x := by
  dsimp only
  simp only [rhs4,speed,spin,triple,diag,Complex.ofReal_add,Complex.ofReal_sub,
    Complex.ofReal_mul,Complex.ofReal_ofNat,castX,star_mul,star_neg,star_add,star_sub,star_star]
  norm_num [omega4,cross4,Complex.star_def]
  ring

lemma diag_der (h : Solves rectangle side lam x a) (t : ℝ) :
    HasDerivAt (fun s => diag (a s)) (speed (coupling side lam) (a t)) t := by
  have d := hasDerivAt_pi.mp (h.der t)
  rw [← diag_poly]
  exact (((d 1).mul (d 2)).mul (d 0).star).mul (d 3).star

end

/-! ## Pointwise bound for the transfer remainder -/

section
open MeasureTheory ProbabilityTheory Set

lemma X_nn (x : Box4) (i : Fin 4) : 0 ≤ X x i := sq_nonneg _
lemma M_nn (x : Box4) : 0 ≤ mass x := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma pair_bd (a b : ℝ) : a*b ≤ (a^2+b^2)/2 := by nlinarith [sq_nonneg (a-b)]

lemma diag_bd (x : Box4) : ‖diag x‖ ≤ mass x ^ 2 / 16 := by
  rw [diag, norm_mul, norm_mul, norm_mul, norm_star, norm_star, mul_assoc (‖x 1‖ * ‖x 2‖)]
  have a := pair_bd ‖x 1‖ ‖x 2‖
  have b := pair_bd ‖x 0‖ ‖x 3‖
  refine (mul_le_mul a b (by positivity) (by positivity)).trans ?_
  rw [mass4]
  unfold X
  nlinarith only [sq_nonneg (‖x 1‖^2 + ‖x 2‖^2 - (‖x 0‖^2 + ‖x 3‖^2))]

/-- Grouping the intensities by diagonal yields a bound by the cube of the mass divided by 16. -/
lemma triple_bd (x : Box4) : |triple x| ≤ mass x ^ 3 / 16 := by
  let A := X x 0 + X x 3
  let B := X x 1 + X x 2
  have e : mass x = A+B := by rw [mass4]; unfold A B; ring
  have a : 0 ≤ A := add_nonneg (X_nn _ _) (X_nn _ _)
  have b : 0 ≤ B := add_nonneg (X_nn _ _) (X_nn _ _)
  have h1 : X x 1 * X x 2 ≤ B^2/4 := by unfold B; nlinarith [sq_nonneg (X x 1 - X x 2)]
  have h2 : X x 0 * X x 3 ≤ A^2/4 := by unfold A; nlinarith [sq_nonneg (X x 0 - X x 3)]
  have h3 := mul_nonneg (sq_nonneg (A-B)) (add_nonneg a b)
  change |A * X x 1 * X x 2 - B * X x 0 * X x 3| ≤ _
  rw [e, mul_assoc,mul_assoc B]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (mul_nonneg a (mul_nonneg (X_nn _ _) (X_nn _ _))),
    abs_of_nonneg (mul_nonneg b (mul_nonneg (X_nn _ _) (X_nn _ _)))]
  linarith only [h3, mul_le_mul_of_nonneg_left h1 a,mul_le_mul_of_nonneg_left h2 b]

lemma speed_bd {g : ℝ} (hg : 0 ≤ g) (x : Box4) :
    ‖speed g x‖ ≤ g * mass x ^ 3 / 5 := by
  have a : |spin x| ≤ mass x := by
    rw [abs_le,mass4,spin]
    constructor <;> linarith [X_nn x 0,X_nn x 1,X_nn x 2,X_nn x 3]
  rw [speed,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hg]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hg).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real, Real.norm_eq_abs,Real.norm_eq_abs,
    show ‖(2:ℂ)‖ = 2 by norm_num]
  have b := mul_le_mul a (diag_bd x) (norm_nonneg _) (M_nn x)
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hg
  linarith [triple_bd x, pow_nonneg (M_nn x) 3]

lemma rate4 (lam : ℝ) : rate side lam unitSpectrum = 4*coupling side lam := by
  simp [rate,varianceSum,unitSpectrum,mul_comm]

lemma direction_sq (i : Fin 4) : direction i ^ 2 = 1 := by unfold direction; split <;> norm_num

variable {a : ℝ → Box4} {x : Box4} {lam : ℝ} {U : Box4 → ℝ → Box4}
lemma common_der (h : Solves rectangle side lam x a) (i : Fin 4) (t : ℝ) :
    HasDerivAt (fun s => direction i*(X (a s) i - X x i))
      (4*coupling side lam * current (a t)) t := by
  convert ((intensity_der h i t).sub_const (X x i)).const_mul (direction i) using 1
  linear_combination -4*coupling side lam * current (a t) * direction_sq i

lemma common_eq (h : Solves rectangle side lam x (U x)) (i j : Fin 4) (t : ℝ) :
    direction i * change U t i x = direction j * change U t j x := by
  have e (s) := (common_der h i s).sub (common_der h j s)
  simp only [sub_self] at e
  have b := const_path e t
  simp only [Pi.sub_apply,h.1,sub_self,mul_zero] at b
  exact sub_eq_zero.mp b

lemma remainder_pt (h : Solves rectangle side lam x (U x)) (hg : 0 ≤ coupling side lam)
    (i : Fin 4) {t : ℝ} (ht : 0 ≤ t) :
    |direction i * change U t i x - rate side lam unitSpectrum*t * current x| ≤
      (rate side lam unitSpectrum*t)^2 / 20 * mass x ^ 3 := by
  let g := coupling side lam
  have hd (s) : ‖speed g (U x s)‖ ≤ g * mass x^3 / 5 := by
    simpa only [(h.cons s).1] using speed_bd hg (U x s)
  have hj (s) (hs : s ∈ Ico 0 t) : |current (U x s) - current x| ≤ g * mass x^3 / 5 * t := by
    have e := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s (_ : s ∈ Icc 0 t) => (diag_der h s).hasDerivWithinAt) (fun s _ => hd s) s ⟨hs.1,hs.2.le⟩
    rw [h.1, sub_zero] at e
    exact (Complex.abs_im_le_norm (diag (U x s) - diag x)).trans (e.trans
      (mul_le_mul_of_nonneg_left hs.2.le (by have := M_nn x; unfold g; positivity)))
  have der (s) := (common_der h i s).sub (((hasDerivAt_id' s).const_mul (4*g)).mul_const (current x))
  have hb (s) (hs : s ∈ Ico 0 t) :
      ‖4*coupling side lam * current (U x s) - 4*g*1*current x‖ ≤ 4*g*(g*mass x^3/5*t) := by
    rw [mul_one, ← mul_sub, Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ 4*g by unfold g; positivity)]
    exact mul_le_mul_of_nonneg_left (hj s hs) (by unfold g; positivity)
  have b := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s (_ : s ∈ Icc 0 t) => (der s).hasDerivWithinAt) hb t (right_mem_Icc.mpr ht)
  simp only [Pi.sub_apply,h.1,sub_self,mul_zero,zero_mul,sub_zero, Real.norm_eq_abs] at b
  rw [rate4]
  exact b.trans (le_of_eq (by unfold g; ring))

end

/-! ## Reflection symmetry with the free phases restored -/

section
open MeasureTheory ProbabilityTheory Set

def perm4 : Equiv.Perm (Fin 4) where
  toFun := ![1,0,3,2]
  invFun := ![1,0,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def flip4 (x : Box4) (i : Fin 4) := x (perm4 i)

lemma flip_int (f : Box4 → ℝ) : (∫ x, f (flip4 x) ∂Q4) = ∫ x, f x ∂Q4 := by
  rw [law_pi]
  exact (measurePreserving_piCongrLeft (fun _ : Fin 4 => circ) perm4).symm.integral_comp' f

def phase4 (t : ℝ) := Complex.exp (((t/4 : ℝ) : ℂ) * Complex.I)
def phaseAt (t : ℝ) (i : Fin 4) := if i = 0 ∨ i = 2 then phase4 t else star (phase4 t)
def shift4 (t : ℝ) (x : Box4) (i : Fin 4) := phaseAt t i * flip4 x i

lemma phase4_norm (t : ℝ) : ‖phase4 t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma phaseAt_norm (t : ℝ) (i : Fin 4) : ‖phaseAt t i‖ = 1 := by
  unfold phaseAt
  split <;> simp [phase4_norm]

lemma phaseAt_der (t : ℝ) (i : Fin 4) :
    HasDerivAt (fun s => phaseAt s i)
      (Complex.I * ((omega4 (perm4 i) - omega4 i : ℝ) : ℂ) * phaseAt t i) t := by
  have a : HasDerivAt phase4 (phase4 t * (1/4 * Complex.I)) t := by
    convert ((((hasDerivAt_id' t).div_const 4).ofReal_comp).mul_const Complex.I).cexp using 1
    · rfl
    simp [phase4]
  have b := a.star
  norm_num [Complex.star_def] at b
  fin_cases i <;> norm_num [phaseAt,omega4,perm4,Complex.star_def]
  all_goals first | (convert a using 1; ring) | (convert b using 1; ring)

lemma shift_X (t : ℝ) (x : Box4) (i : Fin 4) : X (shift4 t x) i = X x (perm4 i) := by
  simp [X,shift4,phaseAt_norm,flip4]

lemma shift_M (t : ℝ) (x : Box4) : mass (shift4 t x) = mass x := by
  simp only [mass4,shift_X]
  norm_num [perm4]
  ring

lemma shift_cross (t : ℝ) (x : Box4) (i : Fin 4) :
    cross4 (shift4 t x) i = phaseAt t i * cross4 x (perm4 i) := by
  have e : star (phase4 t) * phase4 t = 1 := by
    rw [Complex.star_def,Complex.conj_mul',phase4_norm]; norm_num
  fin_cases i <;> norm_num [cross4,shift4,phaseAt,flip4,perm4,star_mul] at *
  · linear_combination (phase4 t * x 0 * x 3 * starRingEnd ℂ (x 2)) * e
  · linear_combination (starRingEnd ℂ (phase4 t) * x 1 * x 2 * starRingEnd ℂ (x 3)) * e
  · linear_combination (phase4 t * x 1 * x 2 * starRingEnd ℂ (x 0)) * e
  · linear_combination (starRingEnd ℂ (phase4 t) * x 0 * x 3 * starRingEnd ℂ (x 1)) * e

lemma shift_cube (t : ℝ) (x : Box4) (i : Fin 4) :
    cubic rectangle (shift4 t x) i = phaseAt t i * cubic rectangle x (perm4 i) := by
  rw [cube4,cube4,shift_X,shift_M,shift_cross,shift4,flip4]; ring

variable {a : ℝ → Box4} {x : Box4} {lam : ℝ} {U : Box4 → ℝ → Box4}
lemma shift_sol (h : Solves rectangle side lam x a) :
    Solves rectangle side lam (flip4 x) (fun t => shift4 t (a t)) := by
  constructor
  · ext i
    simp [h.1,shift4,phaseAt,phase4]
  intro t i
  convert (phaseAt_der t i).fun_mul (h.2 t (perm4 i)) using 1
  · rfl
  rw [shift_cube,freq4,freq4,Complex.ofReal_sub]
  simp only [shift4,flip4]
  ring

lemma base_zero (hu : ∀ x, Solves rectangle side lam x (U x))
    (he : ∀ x a, Solves rectangle side lam x a → a = U x)
    (i : Fin 4) (t : ℝ) : (∫ x, change U t i x ∂Q4) = 0 := by
  have e (x : Box4) : change U t i (flip4 x) = -change U t i x := by
    have a := congrFun (he _ _ (shift_sol (hu x))) t
    change X (U (flip4 x) t) i - X (flip4 x) i = _
    rw [← a, shift_X]
    change change U t (perm4 i) x = _
    have b := common_eq (hu x) (perm4 i) i t
    have h : direction (perm4 i) = -direction i := by fin_cases i <;> norm_num [perm4,direction]
    rw [h] at b
    have hi : direction i ≠ 0 := by unfold direction; split <;> norm_num
    apply mul_left_cancel₀ hi
    linarith
  have h := flip_int (change U t i)
  simp_rw [e,integral_neg] at h
  linarith

end

/-! ## Averaging the remainder under the coordinated law -/

section

open MeasureTheory ProbabilityTheory Set
variable {δ lam : ℝ} {U : Box4 → ℝ → Box4}

lemma base_change_int (hu : ∀ x, Solves rectangle side lam x (U x))
    (hc : Continuous (Function.uncurry U)) (i : Fin 4) (t : ℝ) :
    Integrable (change U t i) Q4 := by
  have h : Matches 1 unitSpectrum Q4 := fun _ _ => rfl
  have a := (h.mass_int (by intro; exact zero_le_one) le_rfl).1
  have c : Continuous (change U t i) := by
    have H := flow_cont hc t
    unfold change
    fun_prop
  apply (a.const_mul (2:ℝ)).mono' c.aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  have b (z : Box4) : ‖z i‖^2 ≤ mass z := Finset.single_le_sum
    (f := fun j => ‖z j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  rw [Real.norm_eq_abs,change,abs_le]
  constructor <;> linarith [b (U x t),b x,((hu x).cons t).1,sq_nonneg ‖x i‖,sq_nonneg ‖U x t i‖]

/-- The unweighted means cancel, leaving the factor δ in the error estimate. -/
lemma average_remainder (hd : 0 < δ) (hd' : δ < 1)
    (hu : ∀ x, Solves rectangle side lam x (U x))
    (hg : 0 ≤ coupling side lam) (i : Fin 4) {t : ℝ} (ht : 0 ≤ t)
    (hi : Integrable (change U t i) Q4) (h0 : (∫ x, change U t i x ∂Q4) = 0) :
    let τ := rate side lam unitSpectrum * t
    |direction i * (∫ x, change U t i x ∂coordinated δ) -
      τ * (∫ x, current x ∂coordinated δ)| ≤ 6 * δ * τ^2 := by
  intro τ
  let F := fun x => direction i * (bias x * change U t i x) - τ * (bias x * current x)
  have bd (x : Box4) : ‖F x‖ ≤ τ^2/20 * mass x ^ 3 := by
    rw [Real.norm_eq_abs, show F x = bias x * (direction i * change U t i x - τ * current x)
      from by unfold F; ring,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (bias_bd x)).trans (remainder_pt (hu x) hg i ht)
  have b := norm_integral_le_of_norm_le (f := F) (mass_three.1.const_mul (τ^2/20)) (ae_of_all _ bd)
  rw [Real.norm_eq_abs,integral_const_mul,mass_three.2] at b
  unfold F at b
  rw [integral_sub ((bias_mul hi).const_mul (direction i)) ((bias_mul J_int).const_mul τ),
    integral_const_mul,integral_const_mul] at b
  rw [coord_mean hd hd' hi,coord_mean hd hd' J_int,h0,mean_J,zero_add,zero_add,
    show direction i * (δ * ∫ x, bias x * change U t i x ∂Q4) -
      τ * (δ * ∫ x, bias x * current x ∂Q4) =
      δ * (direction i * (∫ x, bias x * change U t i x ∂Q4) -
        τ * (∫ x, bias x * current x ∂Q4)) by ring,
    abs_mul,abs_of_pos hd]
  linarith only [mul_le_mul_of_nonneg_left b hd.le]

lemma short_time {d τ J s : ℝ} (hd : 0 < d) (ht : 0 ≤ τ) (hJ : d/12 ≤ J)
    (he : |s-τ*J| ≤ 6*d*τ^2) (hs : τ ≤ 1/144) : d*τ/24 ≤ s := by
  linarith [(abs_le.mp he).1,mul_le_mul_of_nonneg_left hJ ht,
    mul_le_mul_of_nonneg_left hs (mul_nonneg hd.le ht)]
end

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
  obtain ⟨hl,ha,hb⟩ := entropy hδ hδ'
  refine ⟨ratio_pos hδ hδ', coord_prob hδ hδ', coord_three hδ hδ', coord_not_four hδ hδ',
    hl,ha,hb,coord_int hδ hδ' J_int,coord_J hδ hδ',?_⟩
  intro lam hlam
  have hg : 0 < coupling side lam := by unfold coupling side; positivity
  obtain ⟨U,hu,he,hc⟩ := dynamics rectangle side lam
  refine ⟨U,hu,flow_cont hc,?_⟩
  intro i t ht τ
  have hi := base_change_int hu hc i t
  have h0 := base_zero hu he i t
  have h := average_remainder hδ hδ' hu hg.le i ht hi h0
  have hr : 0 ≤ rate side lam unitSpectrum * t := by rw [rate4]; positivity
  exact ⟨hi,coord_int hδ hδ' hi,h0,h,short_time hδ hr (coord_J hδ hδ') h⟩

end WaveGroups
