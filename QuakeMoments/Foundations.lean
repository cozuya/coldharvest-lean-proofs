module
public import Mathlib
public import QuakeTiming
@[expose] public section
noncomputable section

namespace QuakeMoments

open QuakeTiming MeasureTheory

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {P : Measure Ω} {P' : Measure Ω'}
variable {B : Ω → ℝ → ℝ} {B' : Ω' → ℝ → ℝ}
variable {h g : ℝ → ℝ}

open Filter Topology


namespace Certificate

/-- The left sides of the residual equations, with the arguments already divided by a common scale. -/
def residual (p t d : ℝ) (v u : ℕ → ℝ) : ℕ → ℝ
  | 2 => (-1 + 1 * p^2) * t + (2 - 2 * p) * d + (1) * v 2 + (-1) * u 2
  | 3 => (2 - 2 * p^3) * t + (-3 + 3 * p^2) * d + (-3) * v 2 + (3 * p) * u 2
  | 4 => (-6 + 6 * p^4) * t + (8 - 8 * p^3) * d + (11) * v 2 + (-11 * p^2) * u 2 + (1) * v 4 + (-1) * u 4
  | 5 => (24 - 24 * p^5) * t + (-30 + 30 * p^4) * d + (-50) * v 2 + (50 * p^3) * u 2 + (-10) * v 4 + (10 * p) * u 4
  | 6 => (-120 + 120 * p^6) * t + (144 - 144 * p^5) * d + (274) * v 2 + (-274 * p^4) * u 2 + (85) * v 4 + (-85 * p^2) * u 4 + (1) * v 6 + (-1) * u 6
  | 7 => (720 - 720 * p^7) * t + (-840 + 840 * p^6) * d + (-1764) * v 2 + (1764 * p^5) * u 2 + (-735) * v 4 + (735 * p^3) * u 4 + (-21) * v 6 + (21 * p) * u 6
  | 8 => (-5040 + 5040 * p^8) * t + (5760 - 5760 * p^7) * d + (13068) * v 2 + (-13068 * p^6) * u 2 + (6769) * v 4 + (-6769 * p^4) * u 4 + (322) * v 6 + (-322 * p^2) * u 6 + (1) * v 8 + (-1) * u 8
  | 9 => (40320 - 40320 * p^9) * t + (-45360 + 45360 * p^8) * d + (-109584) * v 2 + (109584 * p^7) * u 2 + (-67284) * v 4 + (67284 * p^5) * u 4 + (-4536) * v 6 + (4536 * p^3) * u 6 + (-36) * v 8 + (36 * p) * u 8
  | 10 => (-362880 + 362880 * p^10) * t + (403200 - 403200 * p^9) * d + (1026576) * v 2 + (-1026576 * p^8) * u 2 + (723680) * v 4 + (-723680 * p^6) * u 4 + (63273) * v 6 + (-63273 * p^4) * u 6 + (870) * v 8 + (-870 * p^2) * u 8 + (1) * v 10 + (-1) * u 10
  | 11 => (3628800 - 3628800 * p^11) * t + (-3991680 + 3991680 * p^10) * d + (-10628640) * v 2 + (10628640 * p^9) * u 2 + (-8409500) * v 4 + (8409500 * p^7) * u 4 + (-902055) * v 6 + (902055 * p^5) * u 6 + (-18150) * v 8 + (18150 * p^3) * u 8 + (-55) * v 10 + (55 * p) * u 10
  | _ => 0

/-- Only these positivity conditions on the larger model are needed. -/
structure Positive (v : ℕ → ℝ) : Prop where
  fourth : 0 ≤ v 4
  sixth : 0 ≤ v 6
  eighth : 0 ≤ v 8
  firstSquare : 0 ≤ v 6 - 2 * v 4 + v 2
  secondSquare : 0 ≤ v 10 - 10 * v 8 + 33 * v 6 - 40 * v 4 + 16 * v 2

variable {p : ℝ}


def weightA1 (p : ℝ) := 30 + 2724 * p - 6924 * p^2 + 2280 * p^3

lemma posA1 (hl : 0 ≤ 4*p) (hr : 4*p ≤ 1) : 0 < weightA1 p := by
  let x := 1 - 4*p
  let y := 4*p - 0
  have hx : 0 ≤ x := sub_nonneg.mpr hr
  have hy : 0 ≤ y := sub_nonneg.mpr hl
  have he : 64 * weightA1 p =
      1920 * x^3 * y^0 + 49344 * x^2 * y^1 + 65232 * x^1 * y^2 + 20088 * x^0 * y^3 := by
    unfold weightA1 x y
    ring
  have hp : 0 < 64 * weightA1 p := by
    rw [he]
    rcases hx.eq_or_lt with h|h
    · have h' : 0 < y := by unfold x at h; unfold y; linarith
      simp only [pow_zero, mul_one]
      positivity
    · simp only [pow_zero, mul_one]
      positivity
  linarith only [hp]

def weightB1 (p : ℝ) := 1500 - 6306 * p + 4836 * p^2 - 660 * p^3

lemma posB1 (hl : 0 ≤ 4*p) (hr : 4*p ≤ 1) : 0 < weightB1 p := by
  let x := 1 - 4*p
  let y := 4*p - 0
  have hx : 0 ≤ x := sub_nonneg.mpr hr
  have hy : 0 ≤ y := sub_nonneg.mpr hl
  have he : 64 * weightB1 p =
      96000 * x^3 * y^0 + 187104 * x^2 * y^1 + 105552 * x^1 * y^2 + 13788 * x^0 * y^3 := by
    unfold weightB1 x y
    ring
  have hp : 0 < 64 * weightB1 p := by
    rw [he]
    rcases hx.eq_or_lt with h|h
    · have h' : 0 < y := by unfold x at h; unfold y; linarith
      simp only [pow_zero, mul_one]
      positivity
    · simp only [pow_zero, mul_one]
      positivity
  linarith only [hp]

def combine1 (p : ℝ) (E : ℕ → ℝ) : ℝ :=
  (-1500 - 1044 * p + 17664 * p^2 - 20136 * p^3 + 2736 * p^4 + 2280 * p^5) * E 2 +
  (-3450 + 12204 * p - 1758 * p^2 - 12996 * p^3 + 4740 * p^4) * E 3 +
  (5250 * p - 7980 * p^2) * E 4 +
  (525 - 798 * p - 1050 * p^2) * E 5 +
  (-210 * p) * E 6 +
  (-10) * E 7

set_option maxHeartbeats 4000000 in
lemma identity1 (p t d : ℝ) (v u : ℕ → ℝ) :
    combine1 p (residual p t d v u) =
    210 * (1-p) * (12 * (1-p) * v 4 + (v 6 - 2 * v 4 + v 2)) +
    (1-p)^2 * (weightA1 p * v 2 + weightB1 p * u 2) := by
  simp only [combine1, residual, weightA1, weightB1]
  ring

def weightA2 (p : ℝ) := -288 + 2034 * p - 3576 * p^2 + 2244 * p^3 - 456 * p^4

lemma posA2 (hl : 1 ≤ 4*p) (hr : 4*p ≤ 2) : 0 < weightA2 p := by
  let x := 2 - 4*p
  let y := 4*p - 1
  have hx : 0 ≤ x := sub_nonneg.mpr hr
  have hy : 0 ≤ y := sub_nonneg.mpr hl
  have he : 256 * weightA2 p =
      7752 * x^4 * y^0 + 71856 * x^3 * y^1 + 136032 * x^2 * y^2 + 94656 * x^1 * y^3 + 22272 * x^0 * y^4 := by
    unfold weightA2 x y
    ring
  have hp : 0 < 256 * weightA2 p := by
    rw [he]
    rcases hx.eq_or_lt with h|h
    · have h' : 0 < y := by unfold x at h; unfold y; linarith
      simp only [pow_zero, mul_one]
      positivity
    · simp only [pow_zero, mul_one]
      positivity
  linarith only [hp]

def weightB2 (p : ℝ) := 804 - 2754 * p + 3018 * p^2 - 1200 * p^3 + 132 * p^4

lemma posB2 (hl : 1 ≤ 4*p) (hr : 4*p ≤ 2) : 0 < weightB2 p := by
  let x := 2 - 4*p
  let y := 4*p - 1
  have hx : 0 ≤ x := sub_nonneg.mpr hr
  have hy : 0 ≤ y := sub_nonneg.mpr hl
  have he : 256 * weightB2 p =
      73188 * x^4 * y^0 + 199200 * x^3 * y^1 + 193152 * x^2 * y^2 + 77184 * x^1 * y^3 + 10176 * x^0 * y^4 := by
    unfold weightB2 x y
    ring
  have hp : 0 < 256 * weightB2 p := by
    rw [he]
    rcases hx.eq_or_lt with h|h
    · have h' : 0 < y := by unfold x at h; unfold y; linarith
      simp only [pow_zero, mul_one]
      positivity
    · simp only [pow_zero, mul_one]
      positivity
  linarith only [hp]

def combine2 (p : ℝ) (E : ℕ → ℝ) : ℝ :=
  (-804 - 780 * p + 6288 * p^2 - 5304 * p^3 + 144 * p^4 + 456 * p^5) * E 2 +
  (-1446 + 4020 * p - 234 * p^2 - 3708 * p^3 + 948 * p^4) * E 3 +
  (1470 * p - 2100 * p^2) * E 4 +
  (147 - 210 * p - 210 * p^2) * E 5 +
  (-42 * p) * E 6 +
  (-2) * E 7

set_option maxHeartbeats 4000000 in
lemma identity2 (p t d : ℝ) (v u : ℕ → ℝ) :
    combine2 p (residual p t d v u) =
    42 * (1-p) * (v 6) +
    (1-p)^1 * (weightA2 p * v 2 + weightB2 p * u 2) := by
  simp only [combine2, residual, weightA2, weightB2]
  ring

def weightA3 (p : ℝ) := 322632 - 3585420 * p + 12349728 * p^2 - 18933840 * p^3 + 14540400 * p^4 - 5468400 * p^5 + 796320 * p^6

lemma posA3 (hl : 2 ≤ 4*p) (hr : 4*p ≤ 3) : 0 < weightA3 p := by
  let x := 3 - 4*p
  let y := 4*p - 2
  have hx : 0 ≤ x := sub_nonneg.mpr hr
  have hy : 0 ≤ y := sub_nonneg.mpr hl
  have he : 4096 * weightA3 p =
      3907584 * x^6 * y^0 + 304598016 * x^5 * y^1 + 1380054528 * x^4 * y^2 + 2454262272 * x^3 * y^3 + 2131515648 * x^2 * y^4 + 908600256 * x^1 * y^5 + 152779104 * x^0 * y^6 := by
    unfold weightA3 x y
    ring
  have hp : 0 < 4096 * weightA3 p := by
    rw [he]
    rcases hx.eq_or_lt with h|h
    · have h' : 0 < y := by unfold x at h; unfold y; linarith
      simp only [pow_zero, mul_one]
      positivity
    · simp only [pow_zero, mul_one]
      positivity
  linarith only [hp]

def weightB3 (p : ℝ) := -1108728 + 7026300 * p - 16213212 * p^2 + 17858160 * p^3 - 9974160 * p^4 + 2625840 * p^5 - 236880 * p^6

lemma posB3 (hl : 2 ≤ 4*p) (hr : 4*p ≤ 3) : 0 < weightB3 p := by
  let x := 3 - 4*p
  let y := 4*p - 2
  have hx : 0 ≤ x := sub_nonneg.mpr hr
  have hy : 0 ≤ y := sub_nonneg.mpr hl
  have he : 4096 * weightB3 p =
      157123584 * x^6 * y^0 + 938428416 * x^5 * y^1 + 1995579648 * x^4 * y^2 + 1988969472 * x^3 * y^3 + 952095168 * x^2 * y^4 + 177860736 * x^1 * y^5 + 223344 * x^0 * y^6 := by
    unfold weightB3 x y
    ring
  have hp : 0 < 4096 * weightB3 p := by
    rw [he]
    rcases hx.eq_or_lt with h|h
    · have h' : 0 < y := by unfold x at h; unfold y; linarith
      simp only [pow_zero, mul_one]
      positivity
    · simp only [pow_zero, mul_one]
      positivity
  linarith only [hp]

def combine3 (p : ℝ) (E : ℕ → ℝ) : ℝ :=
  (1108728 - 2720880 * p - 10197576 * p^2 + 44652240 * p^3 - 62146512 * p^4 + 37539360 * p^5 - 6763680 * p^6 - 2268000 * p^7 + 796320 * p^8) * E 2 +
  (2174292 - 13857372 * p + 28143828 * p^2 - 14887548 * p^3 - 17605440 * p^4 + 25401600 * p^5 - 11012400 * p^6 + 1597680 * p^7) * E 3 +
  (-2921940 * p + 13231260 * p^2 - 20286000 * p^3 + 12348000 * p^4 - 2469600 * p^5) * E 4 +
  (-292194 + 1323126 * p - 1272600 * p^2 - 793800 * p^3 + 1234800 * p^4 - 246960 * p^5) * E 5 +
  (151200 * p - 405720 * p^2 + 246960 * p^3) * E 6 +
  (7200 - 19320 * p + 11760 * p^3) * E 7 +
  (-1260 * p + 1260 * p^2) * E 8 +
  (-35 + 35 * p) * E 9

set_option maxHeartbeats 4000000 in
lemma identity3 (p t d : ℝ) (v u : ℕ → ℝ) :
    combine3 p (residual p t d v u) =
    1260 * (1-p) * (6 * (v 6 - 2 * v 4 + v 2) + (1-p)*v 8) +
    (1-p)^2 * (weightA3 p * v 2 + weightB3 p * u 2) := by
  simp only [combine3, residual, weightA3, weightB3]
  ring

def weightA4 (p : ℝ) := 70073280 - 670935420 * p + 2095145280 * p^2 - 3063382560 * p^3 + 2302277040 * p^4 - 857354400 * p^5 + 124246080 * p^6

lemma posA4 (hl : 3 ≤ 4*p) (hr : 4*p ≤ 4) : 0 < weightA4 p := by
  let x := 4 - 4*p
  let y := 4*p - 3
  have hx : 0 ≤ x := sub_nonneg.mpr hr
  have hy : 0 ≤ y := sub_nonneg.mpr hl
  have he : 4096 * weightA4 p =
      574165440 * x^6 * y^0 + 11596590720 * x^5 * y^1 + 35402906880 * x^4 * y^2 + 41555036160 * x^3 * y^3 + 21769482240 * x^2 * y^4 + 4754534400 * x^1 * y^5 + 283852800 * x^0 * y^6 := by
    unfold weightA4 x y
    ring
  have hp : 0 < 4096 * weightA4 p := by
    rw [he]
    rcases hx.eq_or_lt with h|h
    · have h' : 0 < y := by unfold x at h; unfold y; linarith
      simp only [pow_zero, mul_one]
      positivity
    · simp only [pow_zero, mul_one]
      positivity
  linarith only [hp]

def weightB4 (p : ℝ) := -213031080 + 1182202020 * p - 2557310220 * p^2 + 2751441840 * p^3 - 1528904160 * p^4 + 402741360 * p^5 - 36308160 * p^6

lemma posB4 (hl : 3 ≤ 4*p) (hr : 4*p ≤ 4) : 0 < weightB4 p := by
  let x := 4 - 4*p
  let y := 4*p - 3
  have hx : 0 ≤ x := sub_nonneg.mpr hr
  have hy : 0 ≤ y := sub_nonneg.mpr hl
  have he : 4096 * weightB4 p =
      5134216320 * x^6 * y^0 + 25400485440 * x^5 * y^1 + 50021326080 * x^4 * y^2 + 56687938560 * x^3 * y^3 + 41727882240 * x^2 * y^4 + 18237542400 * x^1 * y^5 + 3406233600 * x^0 * y^6 := by
    unfold weightB4 x y
    ring
  have hp : 0 < 4096 * weightB4 p := by
    rw [he]
    rcases hx.eq_or_lt with h|h
    · have h' : 0 < y := by unfold x at h; unfold y; linarith
      simp only [pow_zero, mul_one]
      positivity
    · simp only [pow_zero, mul_one]
      positivity
  linarith only [hp]

def combine4 (p : ℝ) (E : ℕ → ℝ) : ℝ :=
  (213031080 - 645005160 * p - 1296299880 * p^2 + 8841367800 * p^3 - 16942392000 * p^4 + 15839256240 * p^5 - 7138091520 * p^6 + 785484000 * p^7 + 466895520 * p^8 - 124246080 * p^9) * E 2 +
  (392096700 - 2679769800 * p + 6877703880 * p^2 - 7405036920 * p^3 + 493430940 * p^4 + 6274074240 * p^5 - 5708954160 * p^6 + 2010854160 * p^7 - 254399040 * p^8) * E 3 +
  (-398544300 * p + 2227440600 * p^2 - 4983432300 * p^3 + 5384610000 * p^4 - 2677752000 * p^5 + 446292000 * p^6) * E 4 +
  (-39854430 + 222744060 * p - 476721630 * p^2 + 352182600 * p^3 + 158142600 * p^4 - 267775200 * p^5 + 44629200 * p^6) * E 5 +
  (4324320 * p - 37255680 * p^2 + 101482920 * p^3 - 76063680 * p^4) * E 6 +
  (205920 - 1774080 * p + 8713320 * p^2 - 6856080 * p^3 - 3622080 * p^4) * E 7 +
  (415800 * p - 346500 * p^2 - 762300 * p^3) * E 8 +
  (11550 - 9625 * p - 73150 * p^2) * E 9 +
  (-3465 * p) * E 10 +
  (-63) * E 11

set_option maxHeartbeats 4000000 in
lemma identity4 (p t d : ℝ) (v u : ℕ → ℝ) :
    combine4 p (residual p t d v u) =
    3465 * (1-p) * (220 * (1-p)^2 * v 8 + (v 10 - 10 * v 8 + 33 * v 6 - 40 * v 4 + 16 * v 2)) +
    (1-p)^3 * (weightA4 p * v 2 + weightB4 p * u 2) := by
  simp only [combine4, residual, weightA4, weightB4]
  ring

variable {ι : Type*} {l : Filter ι} {t d : ι → ℝ} {v u : ι → ℕ → ℝ}

def Vanishes (l : Filter ι) (f : ι → ℝ) := Tendsto f l (𝓝 0)

lemma Vanishes.add {f g : ι → ℝ} (hf : Vanishes l f) (hg : Vanishes l g) :
    Vanishes l (fun x => f x + g x) := by
  simpa only [Vanishes, zero_add] using Tendsto.add hf hg

lemma Vanishes.scale {f : ι → ℝ} (c : ℝ) (hf : Vanishes l f) :
    Vanishes l (fun x => c * f x) := by
  simpa only [Vanishes, mul_zero] using Tendsto.const_mul c hf

def Errors (l : Filter ι) (p : ℝ) (t d : ι → ℝ) (v u : ι → ℕ → ℝ) : Prop :=
  ∀ i, 2 ≤ i → i ≤ 11 → Vanishes l (fun x => residual p (t x) (d x) (v x) (u x) i)

lemma two_three (p t d : ℝ) (v u : ℕ → ℝ) :
    3*(1+p)*residual p t d v u 2 + 2*residual p t d v u 3 =
      (1-p)^3 * t - 3*(1-p)*(v 2 + u 2) := by
  simp only [residual]
  ring

structure Signs (t : ℝ) (v u : ℕ → ℝ) : Prop where
  sum : t + (v 2 + u 2) = 1
  left : 0 ≤ v 2
  right : 0 ≤ u 2
  pos : Positive v

lemma impossible [l.NeBot] (hp : p < 1) (hs : ∀ᶠ x in l, Signs (t x) (v x) (u x))
    (he : Errors l p t d v u) {A B C : ℝ} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (F : (ℕ → ℝ) → ℝ)
    (hF : Vanishes l (fun x => F (residual p (t x) (d x) (v x) (u x))))
    (hle : ∀ t d v u, Positive v →
        C * (A * v 2 + B * u 2) ≤ F (residual p t d v u)) : False := by
  let m := min A B
  have hm : 0 < m := lt_min ha hb
  have hq : 0 < 1-p := sub_pos.mpr hp
  let r := (1-p)^3 + 3*(1-p)
  have hr : 0 < r := by unfold r; positivity
  have h23 := ((he 2 (by decide) (by decide)).scale (3*(1+p))).add
    ((he 3 (by decide) (by decide)).scale 2)
  have hlim := (h23.scale (C*m)).add (hF.scale r)
  apply (show 0 < C*m*(1-p)^3 by positivity).not_ge
  unfold Vanishes at hlim
  apply ge_of_tendsto hlim
  filter_upwards [hs] with x hx
  rw [two_three]
  have h1 := mul_le_mul_of_nonneg_right (show m ≤ A from min_le_left _ _) hx.left
  have h2 := mul_le_mul_of_nonneg_right (show m ≤ B from min_le_right _ _) hx.right
  have h3 := (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hc.le).trans
    (hle (t x) (d x) _ _ hx.pos)
  have h4 := mul_le_mul_of_nonneg_left h3 hr.le
  unfold r at *
  linear_combination h4 - C*m*(1-p)^3 * hx.sum

set_option maxHeartbeats 1200000 in
lemma row1 [l.NeBot] (hp : p < 1) (hs : ∀ᶠ x in l, Signs (t x) (v x) (u x))
    (he : Errors l p t d v u) (hl : 0 ≤ 4*p) (hr : 4*p ≤ 1) : False := by
  have hq : 0 < 1-p := sub_pos.mpr hp
  apply impossible hp hs he (posA1 hl hr) (posB1 hl hr)
    (pow_pos hq 2) (combine1 p)
  · unfold combine1
    repeat' first | (apply he <;> decide) | apply Vanishes.add | apply Vanishes.scale
  intro t d v u h
  rw [identity1]
  apply le_add_of_nonneg_left
  obtain ⟨h4,h6,h8,hx,hy⟩ := h
  apply mul_nonneg (by positivity)
  exact add_nonneg (by positivity) hx

set_option maxHeartbeats 1200000 in
lemma row2 [l.NeBot] (hp : p < 1) (hs : ∀ᶠ x in l, Signs (t x) (v x) (u x))
    (he : Errors l p t d v u) (hl : 1 ≤ 4*p) (hr : 4*p ≤ 2) : False := by
  have hq : 0 < 1-p := sub_pos.mpr hp
  apply impossible hp hs he (posA2 hl hr) (posB2 hl hr)
    (pow_pos hq 1) (combine2 p)
  · unfold combine2
    repeat' first | (apply he <;> decide) | apply Vanishes.add | apply Vanishes.scale
  intro t d v u h
  rw [identity2]
  apply le_add_of_nonneg_left
  obtain ⟨h4,h6,h8,hx,hy⟩ := h
  apply mul_nonneg (by positivity)
  exact h6

set_option maxHeartbeats 1200000 in
lemma row3 [l.NeBot] (hp : p < 1) (hs : ∀ᶠ x in l, Signs (t x) (v x) (u x))
    (he : Errors l p t d v u) (hl : 2 ≤ 4*p) (hr : 4*p ≤ 3) : False := by
  have hq : 0 < 1-p := sub_pos.mpr hp
  apply impossible hp hs he (posA3 hl hr) (posB3 hl hr)
    (pow_pos hq 2) (combine3 p)
  · unfold combine3
    repeat' first | (apply he <;> decide) | apply Vanishes.add | apply Vanishes.scale
  intro t d v u h
  rw [identity3]
  apply le_add_of_nonneg_left
  obtain ⟨h4,h6,h8,hx,hy⟩ := h
  apply mul_nonneg (by positivity)
  exact add_nonneg (mul_nonneg (by norm_num) hx) (by positivity)

set_option maxHeartbeats 1200000 in
lemma row4 [l.NeBot] (hp : p < 1) (hs : ∀ᶠ x in l, Signs (t x) (v x) (u x))
    (he : Errors l p t d v u) (hl : 3 ≤ 4*p) (hr : 4*p ≤ 4) : False := by
  have hq : 0 < 1-p := sub_pos.mpr hp
  apply impossible hp hs he (posA4 hl hr) (posB4 hl hr)
    (pow_pos hq 3) (combine4 p)
  · unfold combine4
    repeat' first | (apply he <;> decide) | apply Vanishes.add | apply Vanishes.scale
  intro t d v u h
  rw [identity4]
  apply le_add_of_nonneg_left
  obtain ⟨h4,h6,h8,hx,hy⟩ := h
  apply mul_nonneg (by positivity)
  exact add_nonneg (by positivity) hy

/-- The normalized equations cannot all have vanishing errors. -/
theorem moment_obstruction [l.NeBot] (hp : 0 ≤ p) (hp' : p < 1)
    (hs : ∀ᶠ x in l, Signs (t x) (v x) (u x)) (he : Errors l p t d v u) : False := by
  rcases le_total (4*p) 1 with h1|h1
  · exact row1 hp' hs he (by linarith) h1
  rcases le_total (4*p) 2 with h2|h2
  · exact row2 hp' hs he h1 h2
  rcases le_total (4*p) 3 with h3|h3
  · exact row3 hp' hs he h2 h3
  exact row4 hp' hs he h3 (by linarith)

end Certificate

namespace Certificate

/-- The spatial increment term occurs only at degree two. -/
def moments (P : Measure Ω) (D : Ω → ℝ) (I b : ℝ) (j : ℕ) : ℝ :=
  (∫ ω, D ω ^ j ∂P) / b + if j = 2 then I else 0

lemma moments_two {I b : ℝ} (D : Ω → ℝ) (hi : 0 ≤ I) (hb : 0 < b) :
    0 ≤ moments P D I b 2 := by
  simp only [moments, ite_true]
  exact add_nonneg (div_nonneg (integral_nonneg fun _ => sq_nonneg _) hb.le) hi

lemma moments_positive {D : Ω → ℝ} {I b : ℝ} (hi : 0 ≤ I) (hb : 0 < b)
    (hint : ∀ j : ℕ, j ≤ 10 → Integrable (fun ω => D ω ^ j) P) :
    Positive (moments P D I b) := by
  have h2 := hint 2 (by decide)
  have h4 := hint 4 (by decide)
  have h6 := hint 6 (by decide)
  have h8 := hint 8 (by decide)
  have h10 := hint 10 le_rfl
  constructor <;> norm_num [moments]
  · exact div_nonneg (integral_nonneg fun ω => by positivity) hb.le
  · exact div_nonneg (integral_nonneg fun ω => by positivity) hb.le
  · exact div_nonneg (integral_nonneg fun ω => by positivity) hb.le
  · have h : 0 ≤ ∫ ω, D ω ^ 6 - 2 * D ω ^ 4 + D ω ^ 2 ∂P := by
      apply integral_nonneg
      intro ω
      convert mul_nonneg (sq_nonneg (D ω)) (sq_nonneg (D ω ^ 2 - 1)) using 1
      ring
    erw [integral_add (h6.sub (h4.const_mul 2)) h2, integral_sub h6 (h4.const_mul 2),
      integral_const_mul] at h
    have h' := div_nonneg h hb.le
    rw [add_div, sub_div, mul_div_assoc] at h'
    linarith
  · have h : 0 ≤ ∫ ω, D ω ^ 10 - 10 * D ω ^ 8 + 33 * D ω ^ 6 -
        40 * D ω ^ 4 + 16 * D ω ^ 2 ∂P := by
      apply integral_nonneg
      intro ω
      convert sq_nonneg (D ω * (D ω ^ 2 - 1) * (D ω ^ 2 - 4)) using 1
      ring
    have a := h10.sub (h8.const_mul 10)
    have c := a.add (h6.const_mul 33)
    erw [integral_add (c.sub (h4.const_mul 40)) (h2.const_mul 16),
      integral_sub c (h4.const_mul 40), integral_add a (h6.const_mul 33),
      integral_sub h10 (h8.const_mul 10)] at h
    simp only [integral_const_mul] at h
    have h' := div_nonneg h hb.le
    simp only [add_div, sub_div, mul_div_assoc] at h'
    linarith

lemma Positive.div {v : ℕ → ℝ} (hv : Positive v) {s : ℝ} (hs : 0 < s) :
    Positive (fun j => v j / s) := by
  refine ⟨div_nonneg hv.fourth hs.le, div_nonneg hv.sixth hs.le,
    div_nonneg hv.eighth hs.le, ?_, ?_⟩
  · simpa only [add_div, sub_div, mul_div_assoc] using div_nonneg hv.firstSquare hs.le
  · simpa only [add_div, sub_div, mul_div_assoc] using div_nonneg hv.secondSquare hs.le

end Certificate

namespace Orbit

open Finset

def band (m : ℕ) := Icc (-(m : ℤ)) (m : ℤ)
def w (a : ℝ) (i : ℤ) := Real.exp (-a * |(i : ℝ)|)
def total (m : ℕ) (a : ℝ) (f : ℤ → ℝ) := ∑ i ∈ band m, w a i * f i
def count (m : ℕ) : ℝ := (band m).card

variable {m : ℕ} {a r K : ℝ} {f g : ℤ → ℝ}

lemma count_eq (m : ℕ) : count m = 2*(m:ℝ) + 1 := by
  unfold count band
  rw [Int.card_Icc, show ((m:ℤ) + 1 - -↑m).toNat = 2*m+1 by omega]
  push_cast
  ring

lemma weight_pos (a : ℝ) (i : ℤ) : 0 < w a i := Real.exp_pos _

lemma weight_le (ha : 0 ≤ a) (i : ℤ) : w a i ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))

lemma total_add (m : ℕ) (a : ℝ) (f g : ℤ → ℝ) :
    total m a (fun i => f i + g i) = total m a f + total m a g := by
  simp only [total, mul_add, sum_add_distrib]

lemma total_sub (m : ℕ) (a : ℝ) (f g : ℤ → ℝ) :
    total m a (fun i => f i - g i) = total m a f - total m a g := by
  simp only [total, mul_sub, sum_sub_distrib]

lemma total_scale (m : ℕ) (a c : ℝ) (f : ℤ → ℝ) :
    total m a (fun i => c * f i) = c * total m a f := by
  unfold total
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma total_abs (m : ℕ) (a : ℝ) (f : ℤ → ℝ) :
    |total m a f| ≤ total m a (fun i => |f i|) := by
  unfold total
  apply (abs_sum_le_sum_abs _ _).trans
  exact le_of_eq (sum_congr rfl fun _ _ => by rw [abs_mul,abs_of_pos (weight_pos _ _)])

lemma total_mono (a : ℝ) (h : ∀ i ∈ band m, f i ≤ g i) :
    total m a f ≤ total m a g :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (weight_pos a i).le

lemma total_le (ha : 0 ≤ a) (h : ∀ i ∈ band m, |f i| ≤ r) :
    |total m a f| ≤ count m * r := by
  apply (total_abs _ _ _).trans
  unfold total count
  calc
    _ ≤ ∑ _i ∈ band m, r := sum_le_sum fun i hi =>
      (mul_le_of_le_one_left (abs_nonneg _) (weight_le ha i)).trans (h i hi)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

lemma zero_le_total (a : ℝ) (h : ∀ i ∈ band m, 0 ≤ f i) :
    f 0 ≤ total m a f := by
  have h0 : (0:ℤ) ∈ band m := by simp [band]
  simpa [w,total] using single_le_sum (f := fun i => w a i * f i)
    (fun i hi => mul_nonneg (weight_pos a i).le (h i hi)) h0

lemma total_reflect (m : ℕ) (a : ℝ) (f : ℤ → ℝ) :
    total m a (fun i => f (-i)) = total m a f := by
  unfold total
  refine sum_bij' (fun i _ => -i) (fun i _ => -i) ?_ ?_ ?_ ?_ ?_
  · simp only [band, mem_Icc]; omega
  · simp only [band, mem_Icc]; omega
  · simp
  · simp
  · intro i _
    simp [w]

lemma adjacent (ha : 0 ≤ a) (ha' : a ≤ 1) (i : ℤ) :
    |w a (1-i) - w a i| ≤ Real.exp 1 * a * w a i := by
  let u := -a * |1 - (i:ℝ)| - -a * |(i:ℝ)|
  have hu : |u| ≤ a := by
    have h : |(|1 - (i:ℝ)| - |(i:ℝ)|)| ≤ 1 := by
      have he := abs_abs_sub_abs_le_abs_sub (1 - (i:ℝ)) (-(i:ℝ))
      rwa [abs_neg,sub_neg_eq_add,sub_add_cancel,abs_one] at he
    unfold u
    rw [← mul_sub,abs_mul,abs_neg,abs_of_nonneg ha]
    exact mul_le_of_le_one_right ha h
  have he : w a (1-i) - w a i = (Real.exp u - 1) * w a i := by
    unfold w u
    push_cast
    rw [sub_mul, ← Real.exp_add, sub_add_cancel, one_mul]
  rw [he, abs_mul, abs_of_pos (weight_pos _ _)]
  apply mul_le_mul_of_nonneg_right _ (weight_pos _ _).le
  exact (Broad.exp_change ((le_abs_self u).trans (hu.trans ha'))).trans
    (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le)

/-- Reflection about 1/2 permutes all but the left endpoint of the band. -/
lemma offset (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hl : |f (-(m : ℤ))| ≤ K) (hr : |f (1+(m:ℤ))| ≤ K) :
    |total m a (fun i => f (1-i)) - total m a f| ≤
      Real.exp 1 * a * total m a (fun i => |f i|) + 2 * w a m * K := by
  let s := (band m).erase (-(m:ℤ))
  have h0 : -(m:ℤ) ∈ band m := by simp [band]
  have he : (∑ i ∈ s, w a i * f (1-i)) = ∑ i ∈ s, w a (1-i) * f i := by
    refine sum_bij' (fun i _ => 1-i) (fun i _ => 1-i) ?_ ?_ ?_ ?_ ?_
    · simp only [s,mem_erase,band,mem_Icc]; omega
    · simp only [s,mem_erase,band,mem_Icc]; omega
    · intros; omega
    · intros; omega
    · simp
  have hw : w a (-(m:ℤ)) = w a m := by simp [w]
  have hde : total m a (fun i => f (1-i)) - total m a f =
      (∑ i ∈ s, (w a (1-i) - w a i) * f i) +
        w a m * (f (1+m) - f (-m)) := by
    unfold total
    rw [← sum_erase_add _ (fun i => w a i * f (1-i)) h0,
      ← sum_erase_add _ (fun i => w a i * f i) h0, he, hw, sub_neg_eq_add]
    simp only [sub_mul, sum_sub_distrib, s]
    ring
  rw [hde]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (abs_sum_le_sum_abs _ _).trans
    unfold total
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show s ⊆ band m from erase_subset _ _)
      (fun i _ _ => mul_nonneg (mul_nonneg (Real.exp_pos 1).le ha)
        (mul_nonneg (weight_pos a i).le (abs_nonneg (f i)))))
    apply sum_le_sum
    intro i _
    rw [abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (adjacent ha ha' i) (abs_nonneg _)
  · rw [abs_mul,abs_of_pos (weight_pos _ _)]
    have h := (abs_sub _ _).trans (add_le_add hr hl)
    exact (mul_le_mul_of_nonneg_left h (weight_pos a m).le).trans_eq (by ring)


/-- Scalar data for one increment length. D and R include the factor q.
J is the mixed fourth moment after translating all filter indices back to zero.
The inverse bound is for the fixed filter (I + Lₚ)⁻¹. -/
structure Data (m : ℕ) (a q C L K ε : ℝ) where
  A : ℝ → ℤ → ℝ
  B : ℝ → ℤ → ℝ
  D : ℝ → ℤ → ℝ
  R : ℝ → ℤ → ℝ
  H : ℝ → ℤ → ℝ
  J : ℝ → ℤ → ℝ
  T : ℝ → ℤ → ℝ
  S : ℝ → ℤ → ℝ
  first : ∀ x i, i ∈ band (m+1) → 0 ≤ A x i ∧ A x i ≤ K
  second : ∀ x i, i ∈ band (m+1) → 0 ≤ B x i
  bound : ∀ x i, i ∈ band (m+1) → |S x i| ≤ K
  tail : ∀ x i, i ∈ band m → |S x i| ≤ L * B x i + ε
  reflA : ∀ x i, i ∈ band m → A x i = A (-x) (-i)
  reflB : ∀ x i, i ∈ band m → B x i = B (-x) (1-i)
  reflT : ∀ x i, i ∈ band m → T x i = -T (-x) (-i)
  reflS : ∀ x i, i ∈ band m → S x i = -S (-x) (1-i)
  quad : ∀ x i, i ∈ band (m+1) → |B x i - A x i - D x i| ≤ ε
  cube : ∀ x i, i ∈ band m →
    |S x i - T x i - 3*q*H x i - (1+q)*D x i| ≤ ε
  step : ∀ x i, i ∈ band m → |R x i - (D x i - D (-x) (1-i))| ≤ ε
  many : ∀ x i, i ∈ band m → |H x i - A x i - J x i| ≤ count m * ε
  cancel : ∀ x, total m a (J x) + total m a (J (-x)) = 0
  inverse : ∀ r, (∀ x, |total m a (R x)| ≤ r) → ∀ x, |total m a (D x)| ≤ C*r

structure Budget (m : ℕ) (a q C L K ε E : ℝ) : Prop where
  apos : 0 ≤ a
  ale : a ≤ 1
  qpos : 0 < q
  qle : q ≤ 1
  cpos : 0 ≤ C
  lpos : 0 ≤ L
  epos : 0 ≤ ε
  simple : count m * ε ≤ E
  double : count m * (count m * ε) ≤ E
  edge : 2 * w a m * K ≤ E
  small : Real.exp 1 * a ≤ 1
  cutoff : Real.exp 1 * a * L ≤ q
  absorb : C * (Real.exp 1 * a) ≤ q/6

variable {q C L ε E : ℝ}

lemma larger {i : ℤ} (hi : i ∈ band m) : i ∈ band (m+1) := by
  simp only [band,mem_Icc] at *; omega

lemma Budget.nn (b : Budget m a q C L K ε E) : 0 ≤ E :=
  (mul_nonneg (by unfold count; positivity) b.epos).trans b.simple

lemma total_congr (a : ℝ) (h : ∀ i ∈ band m, f i = g i) :
    total m a f = total m a g :=
  sum_congr rfl fun i hi => by rw [h i hi]

lemma total_linear (ha : 0 ≤ a) (h : ∀ i ∈ band m, f i ≤ g i + r) :
    total m a f ≤ total m a g + count m * |r| := by
  have h' := total_mono a h
  rw [total_add] at h'
  exact h'.trans (add_le_add le_rfl ((le_abs_self _).trans
    (total_le ha (fun _ _ => le_rfl))))

namespace Data

variable (d : Data m a q C L K ε) (b : Budget m a q C L K ε E)
include d

lemma first_total (x : ℝ) : 0 ≤ total m a (d.A x) :=
  sum_nonneg fun i hi => mul_nonneg (weight_pos _ _).le (d.first x i (larger hi)).1

lemma symmetry (x : ℝ) : total m a (d.A x) = total m a (d.A (-x)) :=
  (total_congr a (d.reflA x)).trans (total_reflect _ _ _)

lemma odd (x : ℝ) : total m a (d.T x) + total m a (d.T (-x)) = 0 := by
  rw [total_congr a (d.reflT x)]
  rw [← total_reflect m a (d.T (-x))]
  simp only [total, mul_neg, sum_neg_distrib]
  ring

include b

lemma quad_sum (x : ℝ) :
    |total m a (d.B x) - total m a (d.A x) - total m a (d.D x)| ≤ E := by
  have h := total_le b.apos (m := m) (f := fun i => d.B x i - d.A x i - d.D x i)
    (fun i hi => d.quad x i (larger hi))
  rw [total_sub, total_sub] at h
  exact h.trans b.simple

lemma cube_sum (x : ℝ) :
    |total m a (d.S x) - total m a (d.T x) - 3*q*total m a (d.H x) -
      (1+q)*total m a (d.D x)| ≤ E := by
  have h := total_le b.apos (d.cube x)
  simp only [total_sub,total_scale] at h
  exact h.trans b.simple

lemma mixed (x : ℝ) :
    |total m a (d.H x) + total m a (d.H (-x)) - 2*total m a (d.A x)| ≤ 2*E := by
  have h (y : ℝ) := (total_le b.apos (d.many y)).trans b.double
  simp only [total_sub,abs_le] at h
  rw [abs_le]
  constructor <;> linarith [h x,h (-x),d.cancel x,d.symmetry x]

lemma difference (x : ℝ) :
    |total m a (d.R x)| ≤ Real.exp 1 * a * total m a (d.A x) + 4 * E := by
  have h (i : ℤ) (hi : i ∈ band m) :
      |d.R x i - (d.A (-x) (1-i) - d.A x i)| ≤ 3 * ε := by
    have hj : 1-i ∈ band (m+1) := by simp only [band,mem_Icc] at *; omega
    have h1 := abs_le.mp (d.quad x i (larger hi))
    have h2 := abs_le.mp (d.quad (-x) (1-i) hj)
    have h3 := abs_le.mp (d.step x i hi)
    rw [abs_le]
    constructor <;> linarith [d.reflB x i hi]
  have h1 := total_le b.apos h
  rw [total_sub, total_sub] at h1
  have h2 (i : ℤ) (hi : i ∈ band (m+1)) : |d.A (-x) i| ≤ K := by
    rw [abs_of_nonneg (d.first (-x) i hi).1]
    exact (d.first (-x) i hi).2
  have h3 := offset (m := m) b.apos b.ale (h2 _ (by simp [band]; omega))
    (h2 _ (by simp [band]; omega))
  have h4 := total_congr a (m := m) (f := fun i => |d.A (-x) i|) (g := d.A (-x))
    (fun i hi => abs_of_nonneg (d.first _ i (larger hi)).1)
  rw [h4, ← d.symmetry x] at h3
  rw [abs_le] at h1 h3 ⊢
  constructor <;> linarith [b.simple, b.edge]

lemma third (x : ℝ) :
    |total m a (d.S x) + total m a (d.S (-x))| ≤
      Real.exp 1 * a * L * total m a (d.B (-x)) + 2 * E := by
  have h1 := offset (m := m) b.apos b.ale
    (d.bound (-x) _ (by simp [band]; omega)) (d.bound (-x) _ (by simp [band]; omega))
  have h2 := total_linear b.apos (d.tail (-x))
  rw [total_scale,abs_of_nonneg b.epos] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (Real.exp_pos 1).le b.apos)
  have h4 := mul_le_of_le_one_left
    (mul_nonneg (show 0 ≤ count m by unfold count; positivity) b.epos) b.small
  have h5 : total m a (d.S x) = -total m a (fun i => d.S (-x) (1-i)) := by
    rw [total_congr a (d.reflS x)]
    simp [total]
  rw [h5,neg_add_eq_sub,abs_sub_comm]
  exact h1.trans (by linarith [b.edge, b.simple])

omit b in
def top (d : Data m a q C L K ε) := sSup (Set.range fun x => total m a (d.A x))

lemma upper (x : ℝ) : total m a (d.A x) ≤ d.top := by
  apply le_csSup _ (Set.mem_range_self x)
  refine ⟨count m*K, ?_⟩
  rintro _ ⟨y,rfl⟩
  apply (le_abs_self _).trans
  apply total_le b.apos
  intro i hi
  rw [abs_of_nonneg (d.first y i (larger hi)).1]
  exact (d.first y i (larger hi)).2

lemma top_nonneg : 0 ≤ d.top := (d.first_total 0).trans (d.upper b 0)

lemma linear_bound (x : ℝ) :
    |total m a (d.D x)| ≤ q/6*d.top + 4*C*E := by
  have h (y : ℝ) := (d.difference b y).trans
    (add_le_add (mul_le_mul_of_nonneg_left (d.upper b y)
      (mul_nonneg (Real.exp_pos 1).le b.apos)) le_rfl)
  apply (d.inverse _ h x).trans
  linarith only [mul_le_mul_of_nonneg_right b.absorb (d.top_nonneg b)]

lemma second_bound (x : ℝ) :
    total m a (d.B x) ≤ d.top + (q/6*d.top + 4*C*E) + E := by
  linarith only [d.upper b x,(abs_le.mp (d.linear_bound b x)).2,
    (abs_le.mp (d.quad_sum b x)).2]

lemma local_bound (x : ℝ) :
    6*q*total m a (d.A x) ≤ 2*q*d.top + (20*C+11)*E := by
  let W := q/6*d.top + 4*C*E
  have hq := b.qpos
  have ht := d.top_nonneg b
  have hW : 0 ≤ W := add_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (by norm_num) b.cpos) b.nn)
  have hsmall := b.cutoff.trans b.qle
  have hS : total m a (d.S x) + total m a (d.S (-x)) ≤ q*d.top + W + 3*E := by
    apply (le_abs_self _).trans
    apply (d.third b x).trans
    have h1 := mul_le_mul_of_nonneg_left (d.second_bound b (-x))
      (mul_nonneg (mul_nonneg (Real.exp_pos 1).le b.apos) b.lpos)
    have h2 := mul_le_mul_of_nonneg_right b.cutoff ht
    have h3 := mul_le_of_le_one_left (add_nonneg hW b.nn) hsmall
    change _ ≤ Real.exp 1 * a * L * (d.top + W + E) at h1
    linarith only [h1,h2,h3]
  have hD (y : ℝ) : -(2*W) ≤ (1+q)*total m a (d.D y) := by
    have hy : -W ≤ total m a (d.D y) := (abs_le.mp (d.linear_bound b y)).1
    have h1 := mul_le_mul_of_nonneg_left hy (show 0 ≤ 1+q by positivity)
    linarith only [h1, mul_le_of_le_one_left hW b.qle]
  have hH := mul_le_mul_of_nonneg_left (abs_le.mp (d.mixed b x)).1
    (show 0 ≤ 3*q by positivity)
  have h1 := (abs_le.mp (d.cube_sum b x)).1
  have h2 := (abs_le.mp (d.cube_sum b (-x))).1
  have h3 := hD x
  have h4 := hD (-x)
  unfold W at hS h3 h4
  linarith only [h1,h2,h3,h4,hH,hS,d.odd x,
    mul_le_of_le_one_left b.nn b.qle,mul_nonneg hq.le ht]

lemma absorbed : 4*q*d.top ≤ (20*C+11)*E := by
  have hq := b.qpos
  have h : d.top ≤ (2*q*d.top + (20*C+11)*E) / (6*q) := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨x,rfl⟩
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact d.local_bound b x
  rw [le_div_iff₀ (by positivity)] at h
  linarith

/-- A simultaneous bound on both mixed fourth moments at the center.
E covers the double sum of the comparison errors and the two endpoints. -/
theorem orbit_average (x : ℝ) :
    q * (d.A x 0 + d.B x 0) ≤ (20*C + 10)*E := by
  have h1 := (zero_le_total a (fun i hi => (d.first x i (larger hi)).1)).trans (d.upper b x)
  have h2 := (zero_le_total a (fun i hi => d.second x i (larger hi))).trans
    (d.second_bound b x)
  have h3 := mul_le_of_le_one_left (d.top_nonneg b) b.qle
  have h4 : d.A x 0 + d.B x 0 ≤ 3*d.top + (4*C+1)*E := by
    linarith only [h1,h2,h3,d.top_nonneg b]
  have h5 := mul_le_mul_of_nonneg_left h4 b.qpos.le
  have hc := b.cpos
  have h6 := mul_le_of_le_one_left (mul_nonneg (show 0 ≤ 4*C+1 by positivity) b.nn) b.qle
  linarith only [h5,h6,d.absorbed b,b.nn,mul_nonneg hc b.nn]

end Data
end Orbit

namespace Orbit

variable {m : ℕ} {L K C q : ℝ}

/-- The exponential at the edge is smaller than any prescribed power. -/
lemma edge_bound (hL : 1 ≤ L) (hm : L^3 ≤ (m:ℝ)) (n : ℕ) :
    w (1/L^2) m * L^n ≤ n.factorial := by
  have hp : 0 < L := by linarith
  have h1 : L ≤ 1/L^2 * (m:ℝ) := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    convert hm using 1
    ring
  have h2 := Real.pow_div_factorial_le_exp L hp.le n
  have hn : 0 < (n.factorial:ℝ) := by positivity
  rw [div_le_iff₀ hn] at h2
  unfold w
  rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg m),neg_mul,Real.exp_neg,
    inv_mul_eq_div,div_le_iff₀ (Real.exp_pos _),mul_comm (n.factorial:ℝ)]
  exact h2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h1) hn.le)

def allowance (K : ℝ) := (25 + 2 * (Nat.factorial 214 : ℝ)) * K

lemma choose_budget (hL : 1 ≤ L) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hq : 0 < q) (hq' : q ≤ 1)
    (h1 : Real.exp 1 ≤ q*L) (h2 : 6*C*Real.exp 1 ≤ q*L^2) :
    Budget ⌈L^3⌉₊ (1/L^2) q C L K (K/L^220) (allowance K/L^214) := by
  have hp : 0 < L := by linarith
  let m := ⌈L^3⌉₊
  have hm : count m ≤ 5*L^3 := by
    rw [count_eq]
    have h : (m:ℝ) < L^3 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith [one_le_pow₀ hL (n := 3)]
  have h3 : 25*K ≤ allowance K := by
    unfold allowance
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hK
  have h4 : count m * (count m * (K/L^220)) ≤ allowance K/L^214 := by
    have hc : 0 ≤ count m := by unfold count; positivity
    calc
      _ ≤ (5*L^3)*((5*L^3)*(K/L^220)) := by gcongr
      _ = 25*K / L^214 := by field_simp; ring
      _ ≤ _ := by gcongr
  have h5 : Real.exp 1 * (1/L^2) * L ≤ q := by
    field_simp
    linarith
  refine ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ hL) |>.trans
    (by norm_num),hq,hq',hC,hp.le,by positivity,?_,h4,?_,?_,h5,?_⟩
  · apply le_trans _ h4
    have hc : 1 ≤ count m := by rw [count_eq]; linarith [(Nat.cast_nonneg (α := ℝ) m)]
    exact le_mul_of_one_le_left (mul_nonneg (by linarith) (by positivity)) hc
  · rw [le_div_iff₀ (by positivity)]
    have h := edge_bound hL (Nat.le_ceil (L^3)) 214
    unfold allowance
    calc
      _ = (2 * (w (1/L^2) m * L^214)) * K := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans
          (le_add_of_nonneg_left (by norm_num))) hK
  · exact (le_mul_of_one_le_right (by positivity) hL).trans (h5.trans hq')
  · field_simp
    linarith

/-- Applying the quadratic comparison to the signed cube of V. -/
lemma fourth {a ε E F G v u : ℝ} (d : Data m a q C L K ε)
    (b : Budget m a q C L K ε E) (hL : 1 ≤ L)
    (hF : |F| ≤ L*d.A 0 0 + ε) (hG : |G| ≤ L*d.B 0 0 + ε)
    (hq : |G - F - q*(v/2)| ≤ ε) (hu : |u - v| ≤ ε) :
    q^2 * v ≤ 2*L*((20*C+10)*E) + 6*ε ∧
    q^2 * u ≤ 2*L*((20*C+10)*E) + 7*ε := by
  have hp := b.qpos
  have ht : q*v ≤ 2*L*(d.A 0 0+d.B 0 0) + 6*ε := by
    linarith only [(abs_le.mp hq).1,(abs_le.mp hF).1,(abs_le.mp hG).2]
  have h1 := mul_le_mul_of_nonneg_left ht hp.le
  have h2 := mul_le_mul_of_nonneg_left (d.orbit_average b 0) (show 0 ≤ 2*L by linarith)
  have h3 := mul_le_of_le_one_left b.epos b.qle
  have h4 := mul_le_mul_of_nonneg_left (abs_le.mp hu).2 (sq_nonneg q)
  have h5 := mul_le_of_le_one_left b.epos (pow_le_one₀ hp.le b.qle (n := 2))
  constructor <;> linarith only [h1,h2,h3,h4,h5]

end Orbit

namespace Cutoff

variable {x y L : ℝ} {j : ℕ}

lemma max_pow (x y : ℝ) (j : ℕ) : (max |x| |y|)^j ≤ |x|^j + |y|^j := by
  rcases le_total |x| |y| with h|h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)

lemma two_tail (hL : 1 ≤ L) (hj : j ≤ 11) (h : L ≤ max |x| |y|) :
    L^161 * |x^j - y^j| ≤ 2 * (|x|^256 + |y|^256) := by
  let z := max |x| |y|
  have hp : 0 ≤ L := by linarith
  have hz : 1 ≤ z := hL.trans h
  have hn : 0 ≤ z := by linarith
  have h1 := abs_sub (x^j) (y^j)
  rw [abs_pow,abs_pow] at h1
  have h2 : |x^j - y^j| ≤ 2*z^j := by
    linarith only [h1, pow_le_pow_left₀ (abs_nonneg x) (show |x| ≤ z from le_max_left _ _) j,
      pow_le_pow_left₀ (abs_nonneg y) (show |y| ≤ z from le_max_right _ _) j]
  calc
    _ ≤ z^161 * (2*z^j) := mul_le_mul (pow_le_pow_left₀ hp h _) h2 (abs_nonneg _) (by positivity)
    _ = 2*z^(161+j) := by rw [pow_add]; ring
    _ ≤ 2*z^256 := by gcongr; omega
    _ ≤ _ := mul_le_mul_of_nonneg_left (max_pow _ _ _) (by norm_num)

lemma five (hL : 1 ≤ L) (x y : ℝ) :
    |x^3 * y^2| ≤ L * (x^2 * y^2) + (|x|^256 + |y|^256) / L^251 := by
  have hp : 0 < L := by linarith
  rw [abs_mul,abs_pow,abs_pow, sq_abs]
  rcases le_total |x| L with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [pow_succ, sq_abs]
    calc
      _ = |x| * (x^2 * y^2) := by ring
      _ ≤ _ := by gcongr
  let z := max |x| |y|
  have hz : L ≤ z := h.trans (le_max_left _ _)
  have hn := hp.trans_le hz
  apply le_add_of_nonneg_of_le (by positivity)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ z^3 * z^2 * z^251 := by
      rw [← sq_abs y]
      have hx : |x| ≤ z := le_max_left _ _
      have hy : |y| ≤ z := le_max_right _ _
      gcongr
    _ = z^256 := by ring
    _ ≤ _ := max_pow _ _ _

lemma small_difference (hL : 1 ≤ L) (hj : 3 ≤ j) (hk : j ≤ 11)
    (h : max |x| |y| ≤ L) (hd : |x-y| * L^9 ≤ 1) :
    L^161 * |x^j - y^j| ≤ 11 * L^160 * (x^2 + y^2) := by
  let z := max |x| |y|
  have hz : 0 ≤ z := by unfold z; positivity
  have hp : 0 < L := by linarith
  have h2 : z^2 ≤ x^2+y^2 := by simpa only [sq_abs] using max_pow x y 2
  have h3 : z^(j-1) ≤ (x^2+y^2) * L^8 := by
    rw [show j-1 = 2+(j-3) by omega,pow_add]
    apply mul_le_mul h2 _ (by positivity) (by positivity)
    exact (pow_le_pow_left₀ hz h _).trans (pow_le_pow_right₀ hL (by omega))
  have hj' : (j:ℝ) ≤ 11 := by exact_mod_cast hk
  calc
    _ ≤ L^161 * (|x-y| * j * z^(j-1)) :=
      mul_le_mul_of_nonneg_left (abs_pow_sub_pow_le _ _ _) (by positivity)
    _ ≤ L^161 * (|x-y| * 11 * ((x^2+y^2) * L^8)) := by gcongr
    _ = 11 * L^160 * (x^2+y^2) * (|x-y| * L^9) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hd

lemma large_difference (hL : 1 ≤ L) (hk : j ≤ 11)
    (h : max |x| |y| ≤ L) (hd : 1 ≤ |x-y| * L^9) :
    L^161 * |x^j - y^j| ≤ 11 * L^198 * (x-y)^4 := by
  have hp : 0 < L := by linarith
  have h1 := one_le_pow₀ hd (n := 3)
  have h2 : max |x| |y| ^ (j-1) ≤ L^10 :=
    (pow_le_pow_left₀ (by positivity) h _).trans (pow_le_pow_right₀ hL (by omega))
  have hj' : (j:ℝ) ≤ 11 := by exact_mod_cast hk
  calc
    _ ≤ L^161 * (|x-y| * j * max |x| |y|^(j-1)) :=
      mul_le_mul_of_nonneg_left (abs_pow_sub_pow_le _ _ _) (by positivity)
    _ ≤ L^161 * (|x-y| * 11 * L^10) := by gcongr
    _ ≤ L^161 * (|x-y| * 11 * L^10) * (|x-y| * L^9)^3 :=
      le_mul_of_one_le_right (by positivity) h1
    _ = 11 * L^198 * |x-y|^4 := by ring
    _ = _ := by rw [Even.pow_abs (by decide : Even 4)]

lemma difference (hL : 1 ≤ L) (hj : 3 ≤ j) (hk : j ≤ 11) (x y : ℝ) :
    L^161 * |x^j - y^j| ≤ 11 * L^160 * (x^2 + y^2) +
      11 * L^198 * (x-y)^4 + 2 * (|x|^256 + |y|^256) := by
  have hp : 0 < L := by linarith
  rcases le_total L (max |x| |y|) with h|h
  · exact le_add_of_nonneg_of_le (by positivity) (two_tail hL hk h)
  apply le_add_of_le_of_nonneg _ (by positivity)
  rcases le_total (|x-y| * L^9) 1 with hd|hd
  · exact le_add_of_le_of_nonneg (small_difference hL hj hk h hd) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity) (large_difference hL hk h hd)


/-- The odd moments are bounded after multiplication by L^161.
For the scale L = S^(-1/160), this gives the strict gain over S. -/
lemma odd_increment {X Y : Ω → ℝ} (hL : 1 ≤ L) (hj : 3 ≤ j) (hk : j ≤ 11)
    (hx : Integrable (fun ω => X ω ^ j) P) (hy : Integrable (fun ω => Y ω ^ j) P)
    (hx2 : Integrable (fun ω => X ω ^ 2) P) (hy2 : Integrable (fun ω => Y ω ^ 2) P)
    (hv : Integrable (fun ω => (X ω - Y ω) ^ 4) P)
    (hxb : Integrable (fun ω => |X ω| ^ 256) P)
    (hyb : Integrable (fun ω => |Y ω| ^ 256) P)
    (hodd : (∫ ω, Y ω ^ j ∂P) = -(∫ ω, X ω ^ j ∂P)) :
    2 * L^161 * |∫ ω, X ω ^ j ∂P| ≤
      11 * L^160 * ((∫ ω, X ω ^ 2 ∂P) + ∫ ω, Y ω ^ 2 ∂P) +
      11 * L^198 * (∫ ω, (X ω - Y ω)^4 ∂P) +
      2 * ((∫ ω, |X ω| ^ 256 ∂P) + ∫ ω, |Y ω| ^ 256 ∂P) := by
  have hp : 0 < L := by linarith
  have hi := (hx.sub hy).abs.const_mul (L^161)
  have ha := (hx2.add hy2).const_mul (11 * L^160)
  have hb := hv.const_mul (11 * L^198)
  have hc := (hxb.add hyb).const_mul 2
  have h := integral_mono hi ((ha.add hb).add hc) (fun ω => difference hL hj hk (X ω) (Y ω))
  rw [integral_add' (ha.add hb) hc,integral_add' ha hb] at h
  simp only [integral_const_mul,integral_add' hx2 hy2, integral_add' hxb hyb] at h
  apply le_trans _ h
  have hs := abs_integral_le_integral_abs (μ := P) (f := fun ω => X ω^j - Y ω^j)
  rw [integral_sub hx hy,hodd,sub_neg_eq_add,← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hs
  rw [show 2 * L^161 = L^161 * 2 by ring, mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

lemma mixed_five {X Y : Ω → ℝ} (hL : 1 ≤ L)
    (hm : Integrable (fun ω => X ω^2 * Y ω^2) P)
    (hxb : Integrable (fun ω => |X ω| ^ 256) P)
    (hyb : Integrable (fun ω => |Y ω| ^ 256) P) :
    |∫ ω, X ω^3 * Y ω^2 ∂P| ≤
      L * (∫ ω, X ω^2 * Y ω^2 ∂P) +
      ((∫ ω, |X ω| ^ 256 ∂P) + ∫ ω, |Y ω| ^ 256 ∂P) / L^251 := by
  have hp : 0 < L := by linarith
  have ha := hm.const_mul L
  have hb := (hxb.add hyb).div_const (L^251)
  have hi := ha.add hb
  by_cases h : Integrable (fun ω => X ω^3 * Y ω^2) P
  · apply abs_integral_le_integral_abs.trans
    apply le_trans (integral_mono h.abs hi (fun ω => five hL (X ω) (Y ω)))
    rw [integral_add' ha hb, integral_const_mul, integral_div, integral_add' hxb hyb]
  rw [integral_undef h,abs_zero]
  exact add_nonneg (mul_nonneg hp.le (integral_nonneg fun _ => by positivity))
    (div_nonneg (add_nonneg (integral_nonneg fun _ => by positivity)
      (integral_nonneg fun _ => by positivity)) (by positivity))

end Cutoff

namespace Transfer
open Forward

variable {k m N : ℕ} {a : ℕ → ℝ}

lemma convex (ha : Rising N a) (hz : a 0 = 0) {i : ℕ} (hi : i ≤ N) :
    (N:ℝ) * a i ≤ (i:ℝ) * a N := by
  rcases hi.eq_or_lt with rfl|hlt
  · exact le_rfl
  have h1 (j : ℕ) (hj : j ≤ i) : a j ≤ j * diff a i := by
    induction j with
    | zero => simp [hz]
    | succ j ih =>
      have h := ha.mono (m := 1) (i := j) (j := i) (by omega) (by omega)
      change a (j+1) - a j ≤ diff a i at h
      rw [Nat.cast_succ]
      linarith [ih (by omega)]
  have h2 := ha.telescoping (i := i) (m := 0) (k := N-i) (by omega) (by omega)
  rw [Nat.cast_sub hi, Nat.add_sub_of_le hi] at h2
  change ((N:ℝ) - i) * diff a i ≤ a N - a i at h2
  have h3 := mul_le_mul_of_nonneg_left (h1 i le_rfl)
    (sub_nonneg.mpr (show (i:ℝ) ≤ N by exact_mod_cast hi))
  have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) i)
  linarith

lemma shorter (ha : Rising (k*m) a) (hz : a 0 = 0) (hm : 0 < m) {j : ℕ} (hj : j ≤ k) :
    (k:ℝ)*a (j*m) ≤ (j:ℝ)*a (k*m) := by
  have h := convex ha hz (Nat.mul_le_mul_right m hj)
  rw [Nat.cast_mul,Nat.cast_mul] at h
  apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ) by positivity)
  linarith

lemma truncation (ha : Rising (k*m) a) (hz : a 0 = 0) (hm : 0 < m) (hk : 0 < k)
    {Z : ℝ} (hZ : a (k*m) ≤ Z) :
    ∃ j : ℕ, 0 < j ∧ j ≤ k ∧ (k:ℝ) ≤ 2 * (1+Z) * j ∧ a (j*m) ≤ a m + 1 := by
  have hn (i) (hi : i ≤ k*m) : 0 ≤ a i := ha 0 i hi
  have h0 := (hn _ le_rfl).trans hZ
  have h1 : 0 < 1+Z := by linarith
  have h2 : m ≤ k*m := by simpa using Nat.mul_le_mul_right m hk
  let j := ⌊(k:ℝ)/(1+Z)⌋₊
  have hj : (j:ℝ)*(1+Z) ≤ k := (le_div_iff₀ h1).mp (Nat.floor_le (by positivity))
  have hj' : (k:ℝ) < ((j:ℝ)+1)*(1+Z) := (div_lt_iff₀ h1).mp (Nat.lt_floor_add_one _)
  by_cases he : j = 0
  · rw [he,Nat.cast_zero] at hj'
    refine ⟨1, Nat.one_pos, hk, ?_, ?_⟩
    · push_cast; linarith
    · rw [one_mul]; linarith
  have hjk : j ≤ k := by
    have : (j:ℝ) ≤ k := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) h0]
    exact_mod_cast this
  refine ⟨j, Nat.pos_of_ne_zero he, hjk, ?_, ?_⟩
  · have hj1 : (1:ℝ) ≤ j := by exact_mod_cast Nat.pos_of_ne_zero he
    linarith [mul_le_mul_of_nonneg_right hj1 h1.le]
  · have h3 := (shorter ha hz hm hjk).trans
      (mul_le_mul_of_nonneg_left hZ (Nat.cast_nonneg _))
    have h4 : a (j*m) ≤ 1 := by
      apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ) by positivity)
      linarith [(Nat.cast_nonneg (α := ℝ) j)]
    linarith [hn m h2]

lemma upper (ha : Rising (k*m) a) (hz : a 0 = 0) (hm : 0 < m) (hk : 0 < k)
    {Z : ℝ} (hZ : a (k*m) ≤ Z) :
    (k:ℝ)^m * fd m (fun i => Real.exp (-a m) * Real.exp (a i)) 0 ≤
      (2 * (1+Z))^m * Real.exp 1 := by
  obtain ⟨j,hj,hjk,hk',hj'⟩ := truncation ha hz hm hk hZ
  have hn : 0 ≤ Z := (show 0 ≤ a (k*m) from ha 0 _ le_rfl).trans hZ
  have hs : j*m ≤ k*m := Nat.mul_le_mul_right _ hjk
  have hr := ha.exp.scale (Real.exp_pos (-a m)).le
  have hr' : Rising (j*m) (fun i => Real.exp (-1) * (Real.exp (-a m) * Real.exp (a i))) :=
    fun n i hi => (hr.scale (Real.exp_pos _).le) n i (hi.trans hs)
  have hu := hr'.upper (i := 0) (m := m) (k := j) (fun i hi => by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
    have h : a i ≤ a (j*m) := ha.mono (m := 0) hi hs
    linarith) hj (by omega)
  rw [Forward.const_mul, Real.exp_neg 1, ← mul_assoc, mul_right_comm, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _), one_mul] at hu
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hk' m)
    (hr m 0 (by simpa using Nat.mul_le_mul_right m hk))).trans
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (by positivity)


variable {b c R u : ℝ → ℝ} {K κ : ℝ}

structure Barrier (h b R : ℝ → ℝ) (K κ : ℝ) : Prop where
  curve : IsCurve h
  rate : 1 ≤ κ
  sub : κ * area h < 1
  meas : Measurable b
  nn : ∀ x, 0 ≤ b x
  int : Integrable b volume
  box : Box K R
  finite : Integrable R volume
  cap : ∀ x, Real.exp (future h R x) ≤ κ
  major : ∀ x, κ * (b x + future h R x) ≤ R x

lemma exp_lip (x : ℝ) : Real.exp x - 1 ≤ Real.exp x * x := by
  have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at ht
  linarith

namespace Barrier

variable (r : Barrier h b R K κ)
include r

lemma increments (hu : Box 1 u) (hc : Box 1 c) (hN : 0 < N) :
    ∃ D : ℕ → ℝ → ℝ,
      (∀ i, i ≤ N → Box K (D i) ∧ D i ≤ R ∧ D i = increment h u c b N i (D i)) ∧
      (∀ x, Rising N (fun i => D i x)) ∧ D 0 = fun _ => 0 := by
  have hh := r.curve
  apply grid_fixed r.box.nn r.box.ub
  · ext x; simp [increment, future]
  · intro i hi D hd hle
    have hn (x) : 0 ≤ increment h u c b N i D x := by
      have h1 := hc.nn x
      have h2 := r.nn x
      have h3 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (future_nn hh hd.nn x))
      unfold increment
      positivity
    have hupp (x) : increment h u c b N i D x ≤ R x := by
      have he := (Real.exp_le_exp.mpr (future_mono hh hd r.box hle x)).trans (r.cap x)
      have hi' : (N:ℝ)⁻¹ * i ≤ 1 := by
        rw [inv_mul_le_iff₀ (by positivity : (0:ℝ) < N),mul_one]
        exact_mod_cast hi
      have h1 := future_nn hh hd.nn x
      have h2 := r.nn x
      have h3 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr h1)
      have h4 := hc.nn x
      unfold increment
      apply (mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (future_nn hh hu.nn x)))).trans
      apply le_trans _ (r.major x)
      rw [mul_add,add_comm (κ * b x)]
      apply add_le_add
      · exact (mul_le_of_le_one_left h3 (hc.ub x)).trans
          ((exp_lip _).trans (mul_le_mul he (future_mono hh hd r.box hle x) h1
            ((Real.exp_pos _).le.trans he)))
      · rw [mul_comm κ]
        exact (mul_le_of_le_one_left (by positivity) hi').trans
          (mul_le_mul_of_nonneg_left he h2)
    refine ⟨⟨?_, hn, fun x => (hupp x).trans (r.box.ub x)⟩, hupp⟩
    have hd' := (future_meas hh hd.meas).exp
    exact (future_meas hh hu.meas).neg.exp.mul
      ((hc.meas.mul (hd'.sub measurable_const)).add
        (measurable_const.mul (r.meas.mul hd')))
  · intro i hi D E hd hE hle x
    apply le_of_add_le_add_right (a := c x * Real.exp (-future h u x))
    rw [increment_eq, increment_eq]
    have h1 := hc.nn x
    have h2 := r.nn x
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (neg_le_neg (sub_le_sub_left (future_mono hh hd hE hle x) _))
  · intro a ha hr' x
    have hf := future_rising hh ha hr' x
    exact (((hf.exp_sub 1 le_rfl).scale (hc.nn x)).sum
      (((Rising.index _).scale (inv_nonneg.mpr (Nat.cast_nonneg N))).mul
        (hf.exp.scale (r.nn x)))).scale (Real.exp_pos _).le
  · intro i _ a f ha hl x
    have ht := (future_lim hh ha hl x).rexp
    exact tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul (ht.sub tendsto_const_nhds)).add
        (tendsto_const_nhds.mul (tendsto_const_nhds.mul ht)))

lemma end_le {D : ℝ → ℝ} (hu : Box 1 u) (hd : Box K D) (hle : D ≤ R)
    (he : ∀ x, D x - u x = Real.exp (future h D x - future h u x) - 1) : D ≤ u := by
  have hh := r.curve
  have hK := (r.box.nn 0).trans (r.box.ub 0)
  have hk := zero_le_one.trans r.rate
  have hp := mul_nonneg hk hh.area_nn
  have h1 (n : ℕ) : ∀ x, D x ≤ u x + (κ*area h)^n*K := by
    induction n with
    | zero => intro x; simp; linarith [hu.nn x,hd.ub x]
    | succ n ih =>
      intro x
      let d := (κ*area h)^n*K
      have hn : 0 ≤ d := by unfold d; positivity
      have hf : future h D x ≤ future h u x + area h * d := by
        unfold future area
        rw [← integral_mul_const, ← integral_add (future_int hh hu x) (hh.int.restrict.mul_const d)]
        refine integral_mono (future_int hh hd x)
          ((future_int hh hu x).add (hh.int.restrict.mul_const d)) (fun t => ?_)
        simp only [← mul_add]
        exact mul_le_mul_of_nonneg_left (ih _) (hh.nn _)
      have h2 := (Real.exp_le_exp.mpr ((sub_le_self (future h D x)
        (future_nn hh hu.nn x)).trans (future_mono hh hd r.box hle x))).trans (r.cap x)
      have h3 := (exp_lip (future h D x - future h u x)).trans
        ((mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hf) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right h2 (mul_nonneg hh.area_nn hn)))
      rw [← he x] at h3
      unfold d at h3
      rw [pow_succ]
      linarith
  intro x
  have ht := (tendsto_const_nhds (x := u x)).add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hp r.sub).mul_const K)
  simpa using ge_of_tendsto ht (Eventually.of_forall fun n => h1 n x)

end Barrier

def base (b : ℝ → ℝ) (k : ℕ) (x : ℝ) := 1 - (k:ℝ)⁻¹ * b x

def node (b : ℝ → ℝ) (k m i : ℕ) (x : ℝ) :=
  base b k x + ((k*m:ℕ):ℝ)⁻¹ * i * b x

structure Grid (h b R : ℝ → ℝ) (K : ℝ) (k m : ℕ) where
  D : ℕ → ℝ → ℝ
  bound : ∀ i, i ≤ k*m → Box K (D i) ∧ D i ≤ R
  rise : ∀ x, Rising (k*m) (fun i => D i x)
  zero : D 0 = fun _ => 0
  first : ∀ x, (((k*m:ℕ):ℝ)⁻¹ * Real.exp (-1)) * b x ≤ D 1 x
  test : ∀ i, i ≤ m → Box 1 (node b k m i)
  box : ∀ i, i ≤ m → Box 1 (fun x => D m x - D i x)
  eqn : ∀ i, i ≤ m → (fun x => D m x - D i x) =
    update h (node b k m i) (fun x => D m x - D i x)

lemma upto (hk : 0 < k) (m : ℕ) : m ≤ k*m := by
  simpa using Nat.mul_le_mul_right m hk

lemma node_last (hk : 0 < k) (hm : 0 < m) (b : ℝ → ℝ) (x : ℝ) :
    node b k m m x = 1 := by
  unfold node base
  rw [Nat.cast_mul]
  field_simp
  ring

lemma Barrier.grid (r : Barrier h b R K κ) (hk : 0 < k) (hm : 0 < m)
    (hs : ∀ x, b x ≤ (k:ℝ)) : Nonempty (Grid h b R K k m) := by
  have hh := r.curve
  have hc : Box 1 (base b k) := by
    refine ⟨measurable_const.sub (measurable_const.mul r.meas),fun x => ?_,fun x => ?_⟩
    · unfold base
      rw [sub_nonneg,inv_mul_le_iff₀ (by positivity : (0:ℝ) < k),mul_one]
      exact hs x
    · exact sub_le_self _ (mul_nonneg (by positivity) (r.nn x))
  have hi : Integrable (fun x => 1 - base b k x) volume := by
    simpa only [base,sub_sub_cancel] using r.int.const_mul (k:ℝ)⁻¹
  obtain ⟨u,hu,_,he⟩ := solve hh hc hi
  have hkm := Nat.mul_pos hk hm
  obtain ⟨D,hd,hr,h0⟩ := r.increments hu hc hkm
  have hn (i : ℕ) (hi : i ≤ m) : Box 1 (node b k m i) := by
    refine ⟨hc.meas.add (measurable_const.mul r.meas),
      fun x => add_nonneg (hc.nn x) (mul_nonneg (by positivity) (r.nn x)),fun x => ?_⟩
    apply le_trans _ (node_last hk hm b x).le
    unfold node
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hi) (by positivity)) (r.nn _))
  have hw := upto hk m
  have eq (i : ℕ) (hi : i ≤ m) (x : ℝ) :
      D i x - u x = node b k m i x * Real.exp (-(future h u x - future h (D i) x)) - 1 := by
    have ht := congrFun (hd i (hi.trans hw)).2.2 x
    have hu' := congrFun he x
    rw [update] at hu'
    unfold node
    rw [← increment_eq]
    linarith
  have hd' := hd m hw
  have hle := r.end_le hu hd'.1 hd'.2.1 (fun x => by
    rw [eq m le_rfl, node_last hk hm, one_mul,neg_sub])
  have hle' (i : ℕ) (hi : i ≤ m) (x : ℝ) : D i x ≤ u x :=
    (show D i x ≤ D m x from (hr x).mono (m := 0) hi hw).trans (hle x)
  have hbox (i : ℕ) (hi : i ≤ m) : Box 1 (fun x => u x - D i x) :=
    ⟨hu.meas.sub (hd i (hi.trans hw)).1.meas,fun x => sub_nonneg.mpr (hle' i hi x),
      fun x => (sub_le_self _ ((hd i (hi.trans hw)).1.nn x)).trans (hu.ub x)⟩
  have heq (i : ℕ) (hi : i ≤ m) : (fun x => u x - D i x) =
      update h (node b k m i) (fun x => u x - D i x) := by
    funext x
    rw [update, future_sub hh hu (hd i (hi.trans hw)).1]
    linarith [eq i hi x]
  have hzero : (fun _ : ℝ => (0:ℝ)) = update h (node b k m m) (fun _ => 0) := by
    ext x
    simp [update, future, node_last hk hm]
  have hz : Box 1 (fun _ : ℝ => (0:ℝ)) :=
    ⟨measurable_const,fun _ => le_rfl,fun _ => zero_le_one⟩
  have hdme : D m = u := by
    have h := solution_le hh (hn m le_rfl) (hbox m le_rfl) hz (heq m le_rfl) hzero le_rfl
    exact funext fun x => le_antisymm (hle x) (sub_nonpos.mp (h x))
  refine ⟨⟨D,fun i h => ⟨(hd i h).1,(hd i h).2.1⟩,hr,h0,?_,hn,?_,?_⟩⟩
  · intro x
    have hf : future h u x ≤ 1 := (future_bound hh hu x).trans (by simpa using hh.subcrit.le)
    have hx := r.nn x
    calc
      _ = Real.exp (-1) * ((((k*m:ℕ):ℝ)⁻¹) * b x) := by ring
      _ ≤ Real.exp (-future h u x) * ((((k*m:ℕ):ℝ)⁻¹) * b x) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hf)) (by positivity)
      _ ≤ increment h u (base b k) b (k*m) 1 (D 1) x := by
        unfold increment
        have h1 := Real.one_le_exp_iff.mpr (future_nn hh (hd 1 hkm).1.nn x)
        rw [Nat.cast_one, mul_one]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact le_add_of_nonneg_of_le (mul_nonneg (hc.nn _) (sub_nonneg.mpr h1))
          (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hx h1) (by positivity))
      _ = D 1 x := (congrFun (hd 1 hkm).2.2 x).symm
  · rw [hdme]; exact hbox
  · rw [hdme]; exact heq


namespace Grid

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']
variable (d : Grid h b R K k m)

def W (B : Ω → ℝ → ℝ) (i : ℕ) (ω : Ω) :=
  Real.exp (-pairing B (d.D m) ω) * Real.exp (pairing B (d.D i) ω)

def Y (B : Ω → ℝ → ℝ) (ω : Ω) :=
  (k:ℝ)^m * fd m (fun i => d.W B i ω) 0

include d

lemma integrable (hR : Integrable R volume) {i : ℕ} (hi : i ≤ k*m) :
    Integrable (d.D i) volume :=
  hR.mono' (d.bound i hi).1.meas.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg ((d.bound i hi).1.nn x)]
    exact (d.bound i hi).2 x)

lemma W_eq (hB : IsStationaryBackground P B) (hR : Integrable R volume) (hk : 0 < k)
    {i : ℕ} (hi : i ≤ m) :
    d.W B i =ᵐ[P] weight B (fun x => d.D m x - d.D i x) := by
  have hm := upto hk m
  filter_upwards [pairing_sub hB (d.bound m hm).1.meas (d.integrable hR hm)
    (d.bound i (hi.trans hm)).1.meas (d.integrable hR (hi.trans hm))] with ω hw
  change _ = Real.exp (-pairing B _ ω)
  rw [hw,W,← Real.exp_add]
  congr 1
  ring

lemma W_int (hB : IsStationaryBackground P B) (hR : Integrable R volume) (hk : 0 < k)
    (i : ℕ) (hi : i ≤ m) : Integrable (d.W B i) P := by
  apply Integrable.congr _ (d.W_eq hB hR hk hi).symm
  apply Integrable.of_bound (weight_meas hB (d.box i hi).meas).aestronglyMeasurable 1
  exact ae_of_all _ (weight_bound hB (d.box i hi).nn)

lemma Y_int (hB : IsStationaryBackground P B) (hR : Integrable R volume) (hk : 0 < k) :
    Integrable (d.Y B) P :=
  ((Forward.integrate (d.W_int hB hR hk) (show 0+m ≤ m by omega)).1).const_mul _

lemma matching {R' : ℝ → ℝ} {K' : ℝ} (d' : Grid g b R' K' k m)
    (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g) (hlaw : SameTiming P B h P' B' g)
    (hR : Integrable R volume) (hR' : Integrable R' volume) (hk : 0 < k) :
    (∫ ω, d.Y B ω ∂P) = ∫ ω, d'.Y B' ω ∂P' := by
  unfold Y
  have hl : 0+m ≤ m := by omega
  rw [integral_const_mul, integral_const_mul,
    ← (Forward.integrate (d.W_int hB hR hk) hl).2,
    ← (Forward.integrate (d'.W_int hB' hR' hk) hl).2]
  congr 1
  apply Forward.congr
  intro i _ hi
  rw [zero_add] at hi
  rw [integral_congr_ae (d.W_eq hB hR hk hi),integral_congr_ae (d'.W_eq hB' hR' hk hi)]
  exact hlaw.extend hB hB' hh hg (d.test i hi) (d.box i hi)
    ((d.integrable hR (upto hk m)).sub (d.integrable hR (hi.trans (upto hk m)))) (d.eqn i hi)
    (d'.box i hi) ((d'.integrable hR' (upto hk m)).sub (d'.integrable hR' (hi.trans (upto hk m))))
    (d'.eqn i hi)

lemma estimates (hB : IsStationaryBackground P B) (r : Barrier h b R K κ)
    (hk : 0 < k) (hm : 0 < m) :
    ∀ᵐ ω ∂P,
      (k:ℝ) * pairing B (d.D m) ω ≤ pairing B R ω ∧
      Real.exp (-pairing B (d.D m) ω) *
        (((m:ℝ)⁻¹ * Real.exp (-1)) * pairing B b ω)^m ≤ d.Y B ω ∧
      d.Y B ω ≤ (2 * (1+pairing B R ω))^m * Real.exp 1 := by
  have hr : ∀ᵐ ω ∂P, ∀ i, i ≤ k*m → Integrable (fun x => B ω x * d.D i x) volume := by
    refine ae_all_iff.mpr fun i => ?_
    by_cases h : i ≤ k*m
    · exact (pair_ae hB (d.bound i h).1.meas (d.integrable r.finite h)).mono fun _ hw _ => hw
    · exact ae_of_all _ fun _ hi => (h hi).elim
  have hkm := Nat.mul_pos hk hm
  let c := (((k*m:ℕ):ℝ)⁻¹ * Real.exp (-1))
  have hl := pair_mono_ae hB (measurable_const.mul r.meas) (r.int.const_mul c)
    (d.bound 1 hkm).1.meas (d.integrable r.finite hkm) d.first
  filter_upwards [hr,hl,pair_mono_ae hB (d.bound (k*m) le_rfl).1.meas
    (d.integrable r.finite le_rfl) r.box.meas r.finite (d.bound _ le_rfl).2] with ω hw h1 h2
  let a := fun i => pairing B (d.D i) ω
  have ha : Rising (k*m) a :=
    Rising.integral hw (ae_of_all _ fun x => (d.rise x).scale (hB.2.1 ω x))
  have hz : a 0 = 0 := by simp [a,d.zero,pairing]
  have hZ : a (k*m) ≤ pairing B R ω := h2
  have hc : c * pairing B b ω ≤ a 1 := by
    apply le_trans _ h1
    apply le_of_eq
    unfold pairing
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => mul_left_comm _ _ _)
  have h3 := shorter ha hz hm (show 1 ≤ k from hk)
  rw [one_mul,Nat.cast_one,one_mul] at h3
  refine ⟨h3.trans hZ, ?_, upper ha hz hm hk hZ⟩
  change Real.exp (-a m) * _ ≤ (k:ℝ)^m * fd m (fun i => Real.exp (-a m) * Real.exp (a i)) 0
  rw [Forward.const_mul,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hb : 0 ≤ pairing B b ω := integral_nonneg fun x => mul_nonneg (hB.2.1 _ _) (r.nn x)
  have hc' : 0 ≤ c := by unfold c; positivity
  have h4 := ha.exp_lower (upto hk m)
  rw [hz,Real.exp_zero,one_mul,Forward.diff,hz,sub_zero] at h4
  have h5 := (pow_le_pow_left₀ (mul_nonneg hc' hb) hc m).trans h4
  apply le_trans _ (mul_le_mul_of_nonneg_left h5 (by positivity))
  rw [← mul_pow]
  apply le_of_eq
  congr 1
  unfold c
  rw [Nat.cast_mul]
  field_simp

end Grid


lemma fatou {f : Ω → ℝ} {u : ℕ → Ω → ℝ} {C : ℝ}
    (hf : Measurable f) (hn : ∀ ω, 0 ≤ f ω)
    (hu : ∀ i, Integrable (u i) P) (hp : ∀ i, ∀ᵐ ω ∂P, 0 ≤ u i ω)
    (hb : ∀ i, (∫ ω, u i ω ∂P) ≤ C)
    (ht : ∀ᵐ ω ∂P, Tendsto (fun i => u i ω) atTop (𝓝 (f ω))) :
    Integrable f P ∧ (∫ ω, f ω ∂P) ≤ C := by
  have h : (∫⁻ ω, ENNReal.ofReal (f ω) ∂P) ≤ ENNReal.ofReal C := by
    have hl := lintegral_liminf_le' (μ := P) (u := atTop)
      (fun i => (hu i).aemeasurable.ennreal_ofReal)
    refine le_trans (lintegral_mono_ae ?_) (hl.trans ?_)
    · filter_upwards [ht] with ω hw
      exact (ENNReal.tendsto_ofReal hw).liminf_eq.ge
    · apply le_trans liminf_le_limsup
      refine limsup_le_of_le (h := ?_)
      apply Eventually.of_forall
      intro i
      rw [← ofReal_integral_eq_lintegral_ofReal (hu i) (hp i)]
      exact ENNReal.ofReal_le_ofReal (hb i)
  have hi : Integrable f P := ⟨hf.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hn)).mpr
      (lt_of_le_of_lt h ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)] at h
  have hc := (integral_nonneg_of_ae (hp 0)).trans (hb 0)
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hc).mp h⟩

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']
variable {R' : ℝ → ℝ} {K' κ' C : ℝ}

lemma pass_grid (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (hlaw : SameTiming P B h P' B' g)
    (r : Barrier h b R K κ) (r' : Barrier g b R' K' κ') (hm : 0 < m)
    {Z : Ω → ℝ} (hi : Integrable Z P)
    (hZ : ∀ᵐ ω ∂P, (2*(1+pairing B R ω))^m * Real.exp 1 ≤ Z ω) :
    let c := (m:ℝ)⁻¹ * Real.exp (-1)
    Integrable (fun ω => (c*pairing B' b ω)^m) P' ∧
      (∫ ω, (c*pairing B' b ω)^m ∂P') ≤ ∫ ω, Z ω ∂P := by
  let c := (m:ℝ)⁻¹ * Real.exp (-1)
  let k := fun i : ℕ => i + ⌈K⌉₊ + 1
  have hk (i) : 0 < k i := Nat.succ_pos _
  have hs (i) (x : ℝ) : b x ≤ (k i:ℝ) := by
    have h1 := (r.major x).trans (r.box.ub x)
    have h2 := future_nn r.curve r.box.nn x
    have h3 := le_mul_of_one_le_left (add_nonneg (r.nn x) h2) r.rate
    have h4 : ⌈K⌉₊ ≤ k i := by unfold k; omega
    exact (show b x ≤ K by linarith).trans ((Nat.le_ceil K).trans (by exact_mod_cast h4))
  let d i := Classical.choice (r.grid (hk i) hm (hs i))
  let e i := Classical.choice (r'.grid (hk i) hm (hs i))
  let U i ω := Real.exp (-pairing B' ((e i).D m) ω) * (c * pairing B' b ω)^m
  have h0 (ω) : 0 ≤ c * pairing B' b ω :=
    mul_nonneg (by unfold c; positivity) (integral_nonneg fun x =>
      mul_nonneg (hB'.2.1 _ _) (r.nn x))
  have hu (i) : ∀ᵐ ω ∂P', 0 ≤ U i ω :=
    ae_of_all _ fun ω => mul_nonneg (Real.exp_pos _).le (pow_nonneg (h0 ω) _)
  have hle (i) : U i ≤ᵐ[P'] (e i).Y B' :=
    ((e i).estimates hB' r' (hk i) hm).mono fun _ h => h.2.1
  have hme : Measurable (fun ω => (c*pairing B' b ω)^m) :=
    (measurable_const.mul (pair_meas hB' r.meas)).pow_const _
  have hint (i) : Integrable (U i) P' :=
    ((e i).Y_int hB' r'.finite (hk i)).mono_nonneg
      (((pair_meas hB' ((e i).bound m (upto (hk i) m)).1.meas).neg.exp.mul
        hme).aestronglyMeasurable) (hu i) (hle i)
  apply fatou hme (fun ω => pow_nonneg (h0 ω) _) hint hu
  · intro i
    apply (integral_mono_ae (hint i) ((e i).Y_int hB' r'.finite (hk i)) (hle i)).trans
    rw [← (d i).matching (e i) hB hB' r.curve r'.curve hlaw r.finite r'.finite (hk i)]
    apply integral_mono_ae ((d i).Y_int hB r.finite (hk i)) hi
    filter_upwards [(d i).estimates hB r (hk i) hm,hZ] with ω hw hz
    exact hw.2.2.trans hz
  · filter_upwards [ae_all_iff.mpr fun i => (e i).estimates hB' r' (hk i) hm] with ω hω
    have hk' : Tendsto (fun i => (k i:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun i => show i ≤ k i by
        unfold k; omega) tendsto_id)
    have ht : Tendsto (fun i => pairing B' ((e i).D m) ω) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_const_nhds.div_atTop hk' (a := pairing B' R' ω))
      · exact Eventually.of_forall fun i => integral_nonneg fun x =>
          mul_nonneg (hB'.2.1 _ _) (((e i).bound m (upto (hk i) m)).1.nn x)
      · refine Eventually.of_forall fun i => ?_
        have hpi := hk i
        rw [le_div_iff₀ (by positivity),mul_comm]
        exact (hω i).1
    simpa only [neg_zero,Real.exp_zero,one_mul] using
      ht.neg.rexp.mul_const ((c*pairing B' b ω)^m)


lemma rate_shift (hB : IsStationaryBackground P B) {s t : ℝ}
    (hs : RateTime P B s) (ht : RateTime P B t) :
    P.map (fun ω => B ω s) = P.map (fun ω => B ω t) := by
  have h := rate_law hB (x := fun _ : Fin 1 => s) (y := fun _ => t)
    (fun _ => hs) (fun _ => ht) (fun w => by
      have he := hB.2.2.2 1 (fun _ => s) (fun _ => s+w) (t-s)
      simpa only [show s+(t-s) = t by ring, show s+w+(t-s) = t+w by ring] using he.symm)
  have hm x : Measurable (fun ω (_ : Fin 1) => B ω x) :=
    Measurable.of_eval fun _ => rate_meas hB x
  have h' := congrArg (Measure.map (fun f : Fin 1 → ℝ => f 0)) h
  rwa [Measure.map_map (measurable_pi_apply _) (hm s),
    Measure.map_map (measurable_pi_apply _) (hm t)] at h'

lemma uniform_rate (hB : IsStationaryBackground P B)
    (hm : ∀ᵐ x : ℝ, Integrable (fun ω => B ω x ^ m) P) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x : ℝ, Integrable (fun ω => B ω x ^ m) P ∧
      (∫ ω, B ω x ^ m ∂P) = M := by
  obtain ⟨s,hs,hi⟩ := ((ae_rate_time hB).and hm).exists
  refine ⟨_,integral_nonneg (μ := P) (fun ω => pow_nonneg (hB.2.1 ω s) m),?_⟩
  filter_upwards [hm,ae_rate_time hB] with x hx hr
  have hf : Measurable (fun y : ℝ => y ^ m) := by fun_prop
  refine ⟨hx,?_⟩
  rw [← integral_map (rate_meas hB x).aemeasurable hf.aestronglyMeasurable,
    ← integral_map (rate_meas hB s).aemeasurable hf.aestronglyMeasurable, rate_shift hB hr hs]

lemma pair_power (hB : IsStationaryBackground P B) {M : ℝ}
    (hM : ∀ᵐ x : ℝ, Integrable (fun ω => B ω x ^ m) P ∧ (∫ ω, B ω x ^ m ∂P) = M)
    (hR : Box K R) (hi : Integrable R volume) :
    Integrable (pairing (fun ω x => B ω x ^ m) R) P ∧
    (∫ ω, pairing (fun ω x => B ω x ^ m) R ω ∂P) = M * ∫ x, R x ∧
    ∀ᵐ ω ∂P, Integrable (fun x => B ω x ^ m * R x) volume := by
  have ht : Integrable (fun p : Ω × ℝ => B p.1 p.2 ^ m * R p.2) (P.prod volume) := by
    refine (integrable_prod_iff' ((hB.1.pow_const m).mul
      (hR.meas.comp measurable_snd)).aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [hM] with x hx
      exact hx.1.mul_const (R x)
    · apply (hi.norm.const_mul M).congr
      filter_upwards [hM] with x hx
      change M * ‖R x‖ = ∫ ω, ‖B ω x ^ m * R x‖ ∂P
      simp_rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (hB.2.1 _ x) m),
        integral_mul_const,hx.2]
  refine ⟨ht.integral_prod_left,?_,ht.prod_right_ae⟩
  unfold pairing
  rw [integral_integral_swap (f := fun ω x => B ω x ^ m * R x) ht,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hM] with x hx
  rw [integral_mul_const,hx.2]

lemma young {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : 0 < m) :
    x^(m-1)*y ≤ x^m + y^m := by
  rcases le_total y x with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by
      rw [← pow_succ,Nat.sub_add_cancel hm])
  apply le_add_of_nonneg_of_le (by positivity)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h _) hy).trans_eq (by
    rw [← pow_succ,Nat.sub_add_cancel hm])

omit [IsProbabilityMeasure P] in
lemma raised (hB : IsStationaryBackground P B) (hR : Box K R) (hi : Integrable R volume)
    (hm : 0 < m) (hc : 0 < C) (hC : (∫ x, R x) ≤ C) {ω : Ω}
    (ha : Integrable (fun x => B ω x * R x) volume)
    (hb : Integrable (fun x => B ω x ^ m * R x) volume) :
    pairing B R ω ^ m ≤ (2*C)^m / C * pairing (fun ω x => B ω x ^ m) R ω := by
  let A := pairing B R ω
  have hn : 0 ≤ A := integral_nonneg fun x => mul_nonneg (hB.2.1 _ _) (hR.nn x)
  have h := integral_mono (ha.const_mul (A^(m-1)*(2*C)))
    ((hi.const_mul (A^m)).add (hb.const_mul ((2*C)^m))) (fun x => by
      have h1 := mul_le_mul_of_nonneg_right
        (young hn (mul_nonneg (show 0 ≤ 2*C by positivity) (hB.2.1 ω x)) hm) (hR.nn x)
      simp only [Pi.add_apply,mul_pow] at *
      linarith only [h1])
  rw [integral_add' (hi.const_mul _) (hb.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul] at h
  change A^(m-1)*(2*C)*A ≤ A^m * (∫ x, R x) + (2*C)^m *
    pairing (fun ω x => B ω x ^ m) R ω at h
  rw [mul_right_comm,← pow_succ,Nat.sub_add_cancel hm] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  change A^m*C ≤ _
  linarith only [h,mul_le_mul_of_nonneg_left hC (pow_nonneg hn m)]


lemma good_bound (hB : IsStationaryBackground P B) (hm : 0 < m)
    (hmom : ∀ᵐ x : ℝ, Integrable (fun ω => B ω x ^ m) P) (hc : 0 < C) :
    ∃ T : ℝ, ∀ {K : ℝ} {R : ℝ → ℝ}, Box K R → Integrable R volume → (∫ x, R x) ≤ C →
      ∃ Z : Ω → ℝ, Integrable Z P ∧ (∫ ω, Z ω ∂P) ≤ T ∧
        ∀ᵐ ω ∂P, (2*(1+pairing B R ω))^m * Real.exp 1 ≤ Z ω := by
  obtain ⟨M,hM,he⟩ := uniform_rate hB hmom
  let D := (2*C)^m / C
  let A : ℝ := 2^m * 2^(m-1) * Real.exp 1
  have hd : 0 < D := by unfold D; positivity
  have ha : 0 < A := by unfold A; positivity
  refine ⟨A * (1 + D * (M*C)),?_⟩
  intro K R hR hi hC
  let Y := pairing (fun ω x => B ω x ^ m) R
  obtain ⟨hi',he',hω⟩ := pair_power hB he hR hi
  refine ⟨fun ω => A * (1 + D * Y ω),
    ((integrable_const 1).add (hi'.const_mul D)).const_mul A,?_,?_⟩
  · rw [integral_const_mul,integral_add (integrable_const _) (hi'.const_mul D),
      integral_const_mul,show (∫ ω, Y ω ∂P) = _ from he']
    simp only [integral_const,probReal_univ,one_smul]
    gcongr
  · filter_upwards [pair_ae hB hR.meas hi,hω] with ω h1 h2
    have h3 : 0 ≤ pairing B R ω := integral_nonneg fun x =>
      mul_nonneg (hB.2.1 _ _) (hR.nn _)
    have h4 := add_pow_le (show (0:ℝ) ≤ 1 by norm_num) h3 m
    rw [one_pow] at h4
    calc
      _ ≤ A*(1+pairing B R ω ^ m) := by
        rw [mul_pow]
        apply le_trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h4 (by positivity : (0:ℝ) ≤ 2^m)) (Real.exp_pos _).le)
        unfold A
        exact le_of_eq (by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (raised hB hR hi hm hc hC h1 h2)) ha.le

lemma barriers (hh : IsCurve h) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {J : ℝ} {b : ℝ → ℝ}, Box J b →
      Integrable b volume → (∫ x, b x) ≤ δ →
      ∃ K κ R, Barrier h b R K κ ∧ (∫ x, R x) ≤ C := by
  obtain ⟨M,hM⟩ := hh.2.2.2.1
  have hM' := (hh.nn 0).trans (hM 0)
  let κ := 1 + (1-area h)/2
  have hs := hh.subcrit
  have hκ : 1 < κ := by unfold κ; linarith
  have hk : 0 < κ := by linarith
  have hκ' : κ * area h < 1 := by unfold κ; nlinarith
  let g := fun x => κ*h x
  have he : area g = κ * area h := scaled_area κ (fun _ _ => rfl)
  have hg : IsCurve g := by
    refine ⟨measurable_const.mul hh.1,fun x => mul_nonneg hk.le (hh.nn _),
      fun x hx => by simp [g,hh.2.2.1 x hx],⟨κ*M,fun x => mul_le_mul_of_nonneg_left
      (hM x) hk.le⟩,continuousOn_const.mul hh.2.2.2.2.1,hh.int.const_mul κ,he.trans_lt hκ'⟩
  have hδ : ∀ᶠ y : ℝ in 𝓝[>] 0, Real.exp (M*y) < κ :=
    (show Continuous (fun y => Real.exp (M*y)) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa using hκ))
  obtain ⟨C,hc,hCap⟩ := (eventually_mem_nhdsWithin.and hδ).exists
  change 0 < C at hc
  have hgap := sub_pos.mpr hg.subcrit
  refine ⟨C*(1-area g)/κ,C,by positivity,hc,?_⟩
  intro J b hb hi hmass
  have hb' : Box (κ*J) (fun x => κ*b x) :=
    ⟨measurable_const.mul hb.meas,fun x => mul_nonneg hk.le (hb.nn _),
      fun x => mul_le_mul_of_nonneg_left (hb.ub x) hk.le⟩
  obtain ⟨R,hR,hf,hres⟩ := resolvent hg hb' (hi.const_mul κ)
  have htot : (∫ x, R x) ≤ C := by
    obtain ⟨hj,hj'⟩ := future_mass hg hR.meas hf
    have h := integral_congr_ae (μ := (volume : Measure ℝ)) (ae_of_all _ hres)
    rw [integral_add (hi.const_mul κ) hj, integral_const_mul, hj'] at h
    rw [le_div_iff₀ hk] at hmass
    apply le_of_mul_le_mul_right _ hgap
    linarith
  refine ⟨_,κ,R,⟨hh,hκ.le,hκ',hb.meas,hb.nn,hi,hR,hf,?_,?_⟩,htot⟩
  · intro x
    apply le_trans _ hCap.le
    apply Real.exp_le_exp.mpr
    exact (pulse_integral_bounds hh hR hf (x := x) (L := 0) (fun _ _ => ⟨hh.nn _,hM _⟩)).2.trans
      (mul_le_mul_of_nonneg_left htot hM')
  · intro x
    apply le_of_eq
    refine Eq.trans ?_ (hres x).symm
    unfold future g
    simp only [mul_add, ← integral_const_mul, mul_assoc]

/-- A uniform moment estimate on the other space, independent of the height
of the bounded profile. Only its total mass must be small. -/
lemma small_mass (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g) (hlaw : SameTiming P B h P' B' g)
    (hm : 0 < m) (hmom : ∀ᵐ x : ℝ, Integrable (fun ω => B ω x ^ m) P) :
    ∃ δ c T : ℝ, 0 < δ ∧ 0 < c ∧ ∀ {J : ℝ} {f : ℝ → ℝ}, Box J f →
      Integrable f volume → (∫ x, f x) ≤ δ →
      Integrable (fun ω => (c*pairing B' f ω)^m) P' ∧
        (∫ ω, (c*pairing B' f ω)^m ∂P') ≤ T := by
  obtain ⟨δ,C,hd,hc,ha⟩ := barriers hh
  obtain ⟨δ',C',hd',_,ha'⟩ := barriers hg
  obtain ⟨T,hT⟩ := good_bound hB hm hmom hc
  refine ⟨min δ δ', (m:ℝ)⁻¹*Real.exp (-1), T, lt_min hd hd',by positivity,?_⟩
  intro J f hf hi hs
  obtain ⟨K,κ,R,hr,hR⟩ := ha hf hi (le_min_iff.mp hs).1
  obtain ⟨K',κ',R',hr',_⟩ := ha' hf hi (le_min_iff.mp hs).2
  obtain ⟨Z,hz,hle,hz'⟩ := hT hr.box hr.finite hR
  obtain ⟨hint,hbd⟩ := pass_grid hB hB' hlaw hr hr' hm hz hz'
  exact ⟨hint,hbd.trans hle⟩

/-- All positive integral rate moments pass through equality of the timing laws,
without reversibility or any assumptions about the curves at zero. -/
theorem moment_transfer (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g) (hlaw : SameTiming P B h P' B' g)
    (hm : 0 < m) (hmom : ∀ᵐ x : ℝ, Integrable (fun ω => B ω x ^ m) P) :
    ∀ᵐ x : ℝ, Integrable (fun ω => B' ω x ^ m) P' := by
  obtain ⟨δ,c,T,hd,hc,hT⟩ := small_mass hB hB' hh hg hlaw hm hmom
  filter_upwards [ae_rate_time hB'] with s hs
  let w := Signed.width
  have hw (n : ℕ) : 0 < w n := by unfold w Signed.width; positivity
  let f n x := (δ * (w n)⁻¹) * segment s (s + w n) x
  have hf (n) : Box (δ * (w n)⁻¹) (f n) := by
    have h := segment_box s (s + w n)
    have hp := hw n
    exact ⟨measurable_const.mul h.meas,fun x => mul_nonneg (by positivity) (h.nn x),
      fun x => mul_le_of_le_one_right (by positivity) (h.ub x)⟩
  have hmass (n) : (∫ x, f n x) ≤ δ := by
    unfold f QuakeTiming.segment
    rw [integral_const_mul,integral_indicator measurableSet_Ioc,setIntegral_const,
      Real.volume_real_Ioc,add_sub_cancel_left,max_eq_left (hw n).le,smul_eq_mul,
      mul_one,mul_assoc,inv_mul_cancel₀ (hw n).ne',mul_one]
  have hfit (n) := hT (hf n) ((segment_int _ _).const_mul _) (hmass n)
  have hlim : ∀ᵐ ω ∂P', Tendsto (fun n => (c * pairing B' (f n) ω)^m)
      atTop (𝓝 ((c*(δ*B' ω s))^m)) := by
    filter_upwards [local_paths hB',hs] with ω hω hω'
    have h := (mass_limit hω hω' hw).const_mul δ
    apply Tendsto.pow _ m
    apply Tendsto.const_mul
    apply h.congr
    intro n
    rw [← pairing_segment]
    unfold pairing f
    rw [← integral_mul_const, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have hfi := (fatou
    (show Measurable (fun ω => (c*(δ*B' ω s))^m) from
      (measurable_const.mul (measurable_const.mul (rate_meas hB' _))).pow_const _)
    (fun ω => pow_nonneg (mul_nonneg hc.le (mul_nonneg hd.le (hB'.2.1 _ _))) _)
    (fun n => (hfit n).1) (fun n => ae_of_all _ fun ω => pow_nonneg
      (mul_nonneg hc.le (integral_nonneg fun x => mul_nonneg (hB'.2.1 _ _) ((hf n).nn _))) _)
    (fun n => (hfit n).2) hlim).1
  apply (hfi.const_mul ((c*δ)^m)⁻¹).congr
  refine ae_of_all _ fun ω => ?_
  dsimp only
  rw [← mul_assoc c δ, mul_pow (c*δ) (B' ω s), inv_mul_cancel_left₀ (by positivity)]

end Transfer

namespace Masked
open Signed Inside
open scoped Classical
variable {V W : ℝ → ℂ} {C : ℝ}

/-- The continued test is allowed to change on a measurable subset of
the window, leaving the original test in force in the intervening gaps. -/
structure Window where
  length : ℝ
  support : Set ℝ
  meas : MeasurableSet support
  sub : support ⊆ Set.Ioc 0 length

variable {c : ℝ → ℝ} {l : Window} {t : ℝ} {w : ℂ}

def wire (c : ℝ → ℝ) (l : Window) (w : ℂ) (x : ℝ) : ℂ :=
  if x ∈ l.support then -w * c x else c x

lemma wire_meas (hc : Base c) (l : Window) (w : ℂ) : Measurable (wire c l w) :=
  (measurable_const.mul (Complex.measurable_ofReal.comp hc.meas)).piecewise l.meas
    (Complex.measurable_ofReal.comp hc.meas)

lemma wire_bound (hc : Base c) (hw : ‖w‖ ≤ C) (hC : 1 ≤ C) (l : Window) (x : ℝ) :
    ‖wire c l w x‖ ≤ if 0 < x then C else 1 := by
  rcases le_or_gt x 0 with hx | hx
  · have hn : x ∉ l.support := fun h => (l.sub h).1.not_ge hx
    simpa [wire, hn, hx.not_gt, Real.norm_eq_abs, abs_of_nonneg (hc.nn x)] using hc.ub x
  · simp only [wire, ite_eq_left hx]

    split
    · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc.nn x)]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hc.ub x)).trans hw
    · simpa [Real.norm_eq_abs, abs_of_nonneg (hc.nn x)] using (hc.ub x).trans hC

lemma wire_pulse (hc : Base c) (l : Window) (w : ℂ)
    (x : ℝ) (hx : x ∉ l.support) : ‖wire c l w x‖ ≤ 1 := by
  simpa [wire, hx, Real.norm_eq_abs, abs_of_nonneg (hc.nn x)] using hc.ub x

lemma step_upper (hh : IsCurve h) (hc : Base c) (hw : ‖w‖ ≤ C) (hC : 1 ≤ C)
    (hv : Good (1+C) V) (x : ℝ) :
    ‖step h (wire c l w) V x‖ ≤ 1+C := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_mul]
  exact add_le_add_right ((mul_le_of_le_one_right (norm_nonneg _) (hexp hh hv x)).trans
    ((wire_bound hc hw hC l x).trans (by split <;> simp [hC]))) _

lemma step_outside (hh : IsCurve h) (hc : Base c) (hv : Good C V)
    {x : ℝ} (hx : x ∉ l.support) : 0 ≤ (step h (wire c l w) V x).re := by
  rw [step, Complex.sub_re, Complex.one_re]
  apply sub_nonneg.mpr
  apply (Complex.re_le_norm _).trans
  rw [norm_mul]
  exact product_le_unit (wire_pulse hc l w x hx) (norm_nonneg _) (hexp hh hv x)

def iter (h c : ℝ → ℝ) (l : Window) (w : ℂ) (n : ℕ) :=
  (step h (wire c l w))^[n] (fun x => ↑(Broad.fitted h c x))

lemma iter_succ (h c : ℝ → ℝ) (l : Window) (w : ℂ) (n : ℕ) :
    iter h c l w (n+1) = step h (wire c l w) (iter h c l w n) :=
  Function.iterate_succ_apply' _ _ _

lemma iter_meas (hh : IsCurve h) (hc : Base c) (l : Window) (w : ℂ) (n : ℕ) :
    Measurable (iter h c l w n) := by
  induction n with
  | zero => exact Complex.measurable_ofReal.comp (start hh hc).1.meas
  | succ n ih => rw [iter_succ]; exact step_meas hh (wire_meas hc _ _) ih

def realWire (c : ℝ → ℝ) (l : Window) (t : ℝ) (x : ℝ) :=
  if x ∈ l.support then -t * c x else c x

lemma step_real (h c f : ℝ → ℝ) (l : Window) (t x : ℝ) :
    step h (wire c l t) (fun y => f y) x = (update h (realWire c l t) f x : ℂ) := by
  have hz : wire c l t x = (realWire c l t x : ℂ) := by unfold wire realWire; split_ifs <;> simp
  simp [step, H_real, hz, update, Complex.ofReal_exp]

lemma iter_real (h c : ℝ → ℝ) (l : Window) (t : ℝ) (n : ℕ) :
    ∃ f : ℝ → ℝ, iter h c l t n = fun x => (f x : ℂ) := by
  induction n with
  | zero => exact ⟨Broad.fitted h c, rfl⟩
  | succ n ih =>
    obtain ⟨f, hf⟩ := ih
    rw [iter_succ, hf]
    exact ⟨_, funext (step_real h c f l t)⟩

lemma first_good (hh : IsCurve h) (hc : Base c) (hC : 1 ≤ C) (l : Window) (w : ℂ) :
    Good (1+C) (iter h c l w 0) := by
  have hb := (start hh hc).1
  refine ⟨iter_meas hh hc l w 0,hb.nn,fun x => ?_⟩
  change ‖(Broad.fitted h c x : ℂ)‖ ≤ _
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb.nn x)]
  linarith [hb.ub x]

lemma real_good (hh : IsCurve h) (hc : Base c) (ht : -(1/2 : ℝ) < t)
    (hw : ‖(t : ℂ)‖ ≤ C) (hC : 1 ≤ C) (l : Window) (n : ℕ) :
    Good (1+C) (iter h c l t n) ∧
    ∀ x ∈ l.support, 1/2 ≤ (iter h c l t (n+1) x).re := by
  have base (m : ℕ) (hv : Good (1+C) (iter h c l t m)) :
      ∀ x ∈ l.support, 1/2 ≤ (iter h c l t (m+1) x).re := by
    intro x hx
    obtain ⟨f, hf⟩ := iter_real h c l t m
    rw [hf] at hv
    rw [iter_succ, hf, step_real, Complex.ofReal_re, update, realWire,
      ite_eq_left hx]
    have hn : ∀ x, 0 ≤ f x := hv.nn
    have hub := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (future_nn hh hn x))
    have h1 := product_le_unit (hc.ub x) (Real.exp_pos _).le hub
    have h2 := mul_nonneg (hc.nn x) (Real.exp_pos (-future h f x)).le
    linarith [mul_le_mul_of_nonneg_right (by linarith : -t ≤ 1/2) h2]
  suffices hg : Good (1+C) (iter h c l t n) from ⟨hg, base n hg⟩
  induction n with
  | zero => exact first_good hh hc hC _ _
  | succ n ih =>
    refine ⟨iter_meas hh hc _ _ _, fun x => ?_, ?_⟩
    · by_cases hx : x ∈ l.support
      · exact (by norm_num : (0:ℝ) ≤ 1/2).trans (base n ih x hx)
      · rw [iter_succ]; exact step_outside hh hc ih hx
    · rw [iter_succ]; exact step_upper hh hc hw hC ih

lemma step_variation (hh : IsCurve h) (θ : Tilt h C l.length) (hc : Base c)
    (hv : Good (1+C) V) (hw : Good (1+C) W) (hw' : ‖w‖ ≤ C) (hC : 1 ≤ C)
    (he : ∀ x, ‖V x - W x‖ ≤ 1/2 * θ.w x)
    (hb : ‖w - t‖ ≤ (1 - θ.α)/2 * θ.δ) (x : ℝ) :
    ‖step h (wire c l w) V x - step h (wire c l t) W x‖ ≤ 1/2 * θ.w x := by
  have hdiff := step_dist hh θ hv hw (wire_bound hc hw' hC l) (by norm_num) he x
  apply (norm_sub_le_norm_sub_add_norm_sub _ (step h (wire c l w) W x) _).trans
  have hnext : ‖step h (wire c l w) W x - step h (wire c l t) W x‖ ≤
      (1 - θ.α)/2 * θ.w x := by
    have hn := half_pos (sub_pos.mpr θ.lt)
    rw [step, step, sub_sub_sub_cancel_left, ← sub_mul, norm_mul]
    apply (mul_le_of_le_one_right (norm_nonneg _) (hexp hh hw x)).trans
    by_cases hx : x ∈ l.support
    · rw [wire, wire, ite_eq_left hx, ite_eq_left hx, ← sub_mul, neg_sub_neg, norm_mul,

        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc.nn x)]
      apply (mul_le_of_le_one_right (norm_nonneg _) (hc.ub x)).trans
      exact hb.trans (mul_le_mul_of_nonneg_left (θ.lower x (l.sub hx).2) hn.le)
    · have heq : wire c l t x = wire c l w x := by
        simp [wire,hx]

      rw [heq, sub_self, norm_zero]
      exact mul_nonneg hn.le (θ.box.nn _)
  linarith

lemma disk_good (hh : IsCurve h) (θ : Tilt h C l.length) (hc : Base c) (ht : -(1/2 : ℝ) < t)
    (hC : 1 ≤ C) (ht' : ‖(t : ℂ)‖ ≤ C) (hw : ‖w‖ ≤ C)
    (hb : ‖w - t‖ ≤ (1 - θ.α)/2 * θ.δ) (n : ℕ) :
    Good (1+C) (iter h c l w n) ∧
      ∀ x, ‖iter h c l w n x - iter h c l t n x‖ ≤ 1/2 * θ.w x := by
  induction n with
  | zero =>
    refine ⟨first_good hh hc hC _ _, fun x => ?_⟩
    simpa [iter] using mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (θ.box.nn x)
  | succ n ih =>
    have hr := real_good hh hc ht ht' hC l n
    have hd (x) : ‖iter h c l w (n+1) x - iter h c l t (n+1) x‖ ≤ 1/2 * θ.w x := by
      rw [iter_succ, iter_succ]
      exact step_variation hh θ hc ih.1 hr.1 hw hC ih.2 hb x
    refine ⟨⟨iter_meas hh hc _ _ _, fun x => ?_, ?_⟩, hd⟩
    · by_cases hx : x ∈ l.support
      · have hn := (Complex.abs_re_le_norm _).trans (hd x)
        rw [Complex.sub_re, abs_le] at hn
        linarith [hr.2 x hx, θ.box.ub x]
      · rw [iter_succ]; exact step_outside hh hc ih.1 hx
    · rw [iter_succ]; exact step_upper hh hc hw hC ih.1

def limitV (h c : ℝ → ℝ) (l : Window) (w : ℂ) (x : ℝ) :=
  atTop.limUnder (fun n => iter h c l w n x)

structure Regular (h c : ℝ → ℝ) (l : Window) (C : ℝ) (w : ℂ) : Prop where
  one : 1 ≤ C
  norm : ‖w‖ ≤ C
  good : ∀ n, Good (1+C) (iter h c l w n)

lemma regular_near (hh : IsCurve h) (hc : Base c) (l : Window) (ht : -(1/2 : ℝ) < t) :
    ∃ C : ℝ, ∃ S : Set ℂ, IsOpen S ∧ (t : ℂ) ∈ S ∧ ∀ w ∈ S, Regular h c l C w := by
  let C := 1 + ‖(t : ℂ)‖
  obtain ⟨θ⟩ := has_tilt hh C l.length
  let R := (1 - θ.α)/2 * θ.δ
  have hp : 0 < R := mul_pos (half_pos (sub_pos.mpr θ.lt)) θ.pos
  refine ⟨C, Metric.ball t (min 1 R), Metric.isOpen_ball,
    Metric.mem_ball_self (lt_min zero_lt_one hp), fun w hw => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, lt_min_iff] at hw
  have h1 : ‖w‖ ≤ C := (norm_le_norm_sub_add w t).trans (add_le_add_left hw.1.le _)
  have h2 : 1 ≤ C := le_add_of_nonneg_right (norm_nonneg _)
  exact ⟨h2, h1, fun n => (disk_good hh θ hc ht h2 (le_add_of_nonneg_left zero_le_one)
    h1 hw.2.le n).1⟩

lemma iter_tail (hh : IsCurve h) (hc : Base c) (w : ℂ) (_hl : 0 < l.length) (n : ℕ)
    {x : ℝ} (hx : l.length < x) : iter h c l w n x = (Broad.fitted h c x : ℂ) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have eq : H h (iter h c l w n) x = (future h (Broad.fitted h c) x : ℂ) := by
      rw [← H_real]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      rw [ih (hx.trans (lt_add_of_pos_right _ hr))]
    rw [iter_succ, step, eq,congrFun (start hh hc).2.2 x]
    have hn : x ∉ l.support := fun h => hx.not_ge (l.sub h).2
    simp [wire, hn, update,Complex.ofReal_exp]

lemma iter_dist (hh : IsCurve h) (hc : Base c) (hl : 0 < l.length)
    (θ : Tilt h C l.length) (hr : Regular h c l C w) (n m : ℕ) (x : ℝ) :
    ‖iter h c l w (n+m) x - iter h c l w n x‖ ≤
      ((2+C)/θ.δ * θ.α^n) * θ.w x := by
  have h1 := hr.one
  have hp := θ.pos
  induction n generalizing x with
  | zero =>
    rw [zero_add, pow_zero, mul_one]
    rcases le_or_gt x l.length with hx | hx
    · apply (norm_sub_le _ _).trans
      have h2 : ‖iter h c l w 0 x‖ ≤ 1 := by
        have hb := (start hh hc).1
        change ‖(Broad.fitted h c x : ℂ)‖ ≤ _
        simpa [Real.norm_eq_abs,abs_of_nonneg (hb.nn x)] using hb.ub x
      apply (show ‖iter h c l w m x‖ + ‖iter h c l w 0 x‖ ≤ 2+C by
        linarith [(hr.good m).ub x]).trans
      rw [div_mul_eq_mul_div, le_div_iff₀ hp]
      exact mul_le_mul_of_nonneg_left (θ.lower x hx) (by linarith)
    · rw [iter_tail hh hc _ hl m hx, iter_tail hh hc _ hl 0 hx, sub_self,norm_zero]
      exact mul_nonneg (div_nonneg (by linarith) hp.le) (θ.box.nn x)
  | succ n ih =>
    rw [Nat.succ_add, iter_succ, iter_succ, pow_succ, ← mul_assoc]
    exact step_dist hh θ (hr.good _) (hr.good _) (wire_bound hc hr.norm hr.one _)
      (mul_nonneg (div_nonneg (by linarith) hp.le) (pow_nonneg θ.nn _)) ih x

lemma iter_tendsto (hh : IsCurve h) (hc : Base c) (hl : 0 < l.length)
    (hr : Regular h c l C w) (x : ℝ) :
    Tendsto (fun n => iter h c l w n x) atTop (𝓝 (limitV h c l w x)) := by
  obtain ⟨θ⟩ := has_tilt hh C l.length
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε he
  have ht : Tendsto (fun n : ℕ => ((2+C)/θ.δ * θ.α^n) * θ.w x) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one θ.nn θ.lt).const_mul
      ((2+C)/θ.δ)).mul_const (θ.w x)
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds he)).exists
  refine ⟨n, fun k hk => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [dist_eq_norm]
  exact (iter_dist hh hc hl θ hr n m x).trans_lt hn

lemma limit_good (hh : IsCurve h) (hc : Base c) (hl : 0 < l.length)
    (hr : Regular h c l C w) : Good (1+C) (limitV h c l w) := by
  have ht := iter_tendsto hh hc hl hr
  exact ⟨measurable_of_tendsto_metrizable (fun n => (hr.good n).meas)
    (tendsto_pi_nhds.mpr ht), fun x => ge_of_tendsto
      ((Complex.continuous_re.tendsto _).comp (ht x)) (Eventually.of_forall fun n =>
        (hr.good n).nn x), fun x => le_of_tendsto (ht x).norm
      (Eventually.of_forall fun n => (hr.good n).ub x)⟩

lemma limit_eq (hh : IsCurve h) (hc : Base c) (hl : 0 < l.length)
    (hr : Regular h c l C w) :
    limitV h c l w = step h (wire c l w) (limitV h c l w) := by
  have ht := iter_tendsto hh hc hl hr
  funext x
  have ht' : Tendsto (fun n => step h (wire c l w) (iter h c l w n) x)
      atTop (𝓝 (limitV h c l w x)) := by
    simp_rw [← iter_succ]
    exact (ht x).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique ht' (tendsto_const_nhds.sub
    (tendsto_const_nhds.mul (hlim hh hr.good ht x).neg.cexp))

lemma limit_hol (hh : IsCurve h) (hc : Base c) (hl : 0 < l.length)
    {S : Set ℂ} (hs : IsOpen S) (hr : ∀ w ∈ S, Regular h c l C w) (x : ℝ) :
    DifferentiableOn ℂ (fun w => limitV h c l w x) S := by
  have hd (n : ℕ) (x : ℝ) : DifferentiableOn ℂ (fun w => iter h c l w n x) S := by
    induction n generalizing x with
    | zero => exact differentiableOn_const _
    | succ n ih =>
      have hz : DifferentiableOn ℂ (fun w => wire c l w x) S := by
        unfold wire
        by_cases hx : x ∈ l.support
        · simp only [ite_eq_left hx]; exact differentiableOn_id.neg.mul_const _
        · simp only [ite_eq_right hx]; exact differentiableOn_const _

      simp_rw [iter_succ, step]
      exact (differentiableOn_const _).sub
        (hz.mul (hhol hs hh (fun w hw => (hr w hw).good n) ih x).neg.cexp)
  obtain ⟨θ⟩ := has_tilt hh C l.length
  have ht : TendstoUniformlyOn (fun n w => iter h c l w n x)
      (fun w => limitV h c l w x) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε he
    have hlim : Tendsto (fun n : ℕ => ((2+C)/θ.δ * θ.α^n) * θ.w x) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one θ.nn θ.lt).const_mul
        ((2+C)/θ.δ)).mul_const (θ.w x)
    filter_upwards [hlim.eventually (gt_mem_nhds he)] with n hn
    intro w hw
    have htn : Tendsto (fun m => iter h c l w (n+m) x) atTop (𝓝 (limitV h c l w x)) := by
      simp_rw [Nat.add_comm n]
      exact (iter_tendsto hh hc hl (hr w hw) x).comp (tendsto_add_atTop_nat n)
    rw [dist_eq_norm]
    exact (le_of_tendsto (htn.sub_const (iter h c l w n x)).norm
      (Eventually.of_forall fun m => iter_dist hh hc hl θ (hr w hw) n m x)).trans_lt hn
  exact ht.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n => hd n x) hs

lemma limit_envelope (hh : IsCurve h) (hc : Base c) (hl : 0 < l.length) (C : ℝ) (hC : 1 ≤ C) :
    ∃ v : ℝ → ℝ, Measurable v ∧ Integrable v volume ∧
      ∀ w, Regular h c l C w → ∀ x, ‖limitV h c l w x‖ ≤ v x := by
  let q := fun x => Broad.fitted h c x + complTest c x + (1+C)*QuakeTiming.segment 0 l.length x
  obtain ⟨hb,hi,_⟩ := start hh hc
  have hd := hc.toBox.compl
  have hs := segment_box 0 l.length
  have hn : 0 ≤ 1+C := by linarith
  have hp (x) := mul_nonneg hn (hs.nn x)
  have hq : Box (3+C) q := by
    refine ⟨(hb.meas.add hd.meas).add (measurable_const.mul hs.meas),
      fun x => add_nonneg (add_nonneg (hb.nn _) (hd.nn _)) (hp _),fun x => ?_⟩
    unfold q
    linarith [hb.ub x,hd.ub x,mul_le_of_le_one_right hn (hs.ub x)]
  obtain ⟨v, hv, hj, he⟩ := resolvent hh hq
    ((hi.add hc.int).add ((segment_int 0 l.length).const_mul _))
  refine ⟨v, hv.meas, hj, fun w hw => ?_⟩
  have h1 (x : ℝ) : ‖1-wire c l w x‖ ≤ q x := by
    by_cases hx : x ∈ Set.Ioc (0:ℝ) l.length
    · apply (norm_sub_le _ _).trans
      rw [norm_one]
      simp only [q,QuakeTiming.segment, Set.indicator_of_mem hx,mul_one]
      have hu := wire_bound hc hw.norm hC l x
      rw [ite_eq_left hx.1] at hu
      linarith [hb.nn x,hd.nn x]
    · have hz : wire c l w x = c x := by
        simp only [wire, ite_eq_right (show x ∉ l.support from fun h => hx (l.sub h))]

      rw [hz,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hc.ub _))]
      exact (le_add_of_nonneg_left (hb.nn x)).trans (le_add_of_nonneg_right (hp x))
  have h2 (n : ℕ) (x : ℝ) : ‖iter h c l w n x‖ ≤ v x := by
    induction n generalizing x with
    | zero =>
      change ‖(Broad.fitted h c x : ℂ)‖ ≤ _
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb.nn _),he x]
      exact ((le_add_of_nonneg_right (hd.nn x)).trans
        (le_add_of_nonneg_right (hp x))).trans (le_add_of_nonneg_right (future_nn hh hv.nn _))
    | succ n ih =>
      rw [iter_succ]
      exact (step_bound hh (hw.good n) hv ih x).trans
        ((add_le_add_left (h1 x) _).trans_eq (he x).symm)
  exact fun x => le_of_tendsto (iter_tendsto hh hc hl hw x).norm
    (Eventually.of_forall fun n => h2 n x)

def transform (P : Measure Ω) (B : Ω → ℝ → ℝ) (h c : ℝ → ℝ) (l : Window) (w : ℂ) : ℂ :=
  ∫ ω, Complex.exp (-(∫ x, (B ω x : ℂ) * limitV h c l w x)) ∂P

lemma transform_analytic [IsProbabilityMeasure P] (hB : IsStationaryBackground P B)
    (hh : IsCurve h) (hc : Base c) (hl : 0 < l.length)
    (ht : -(1/2 : ℝ) < t) :
    AnalyticAt ℂ (transform P B h c l) (t : ℂ) := by
  obtain ⟨C, S, hs, htS, hr⟩ := regular_near hh hc l ht
  have hg := fun w hw => limit_good hh hc hl (hr w hw)
  obtain ⟨v, hv, hi, hb⟩ := limit_envelope hh hc hl C (hr t htS).one
  have hm (w) (hw : w ∈ S) :
      Measurable (fun ω => ∫ x, (B ω x : ℂ) * limitV h c l w x) :=
    (show Measurable (fun p : Ω × ℝ => (B p.1 p.2 : ℂ) * limitV h c l w p.2)
      from (Complex.measurable_ofReal.comp hB.1).mul
        ((hg w hw).meas.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  suffices hd : DifferentiableOn ℂ (transform P B h c l) S from hd.analyticOnNhd hs _ htS
  unfold transform
  apply hol_integral hs (fun w hw => Complex.continuous_exp.measurable.comp (hm w hw).neg)
    (integrable_const (1 : ℝ))
  filter_upwards [pair_ae hB hv hi] with ω hw
  have hf (w) (hw : w ∈ S) : Measurable (fun x => (B ω x : ℂ) * limitV h c l w x) :=
    (Complex.measurable_ofReal.comp (show Measurable (B ω) from
      hB.1.comp (measurable_const.prodMk measurable_id))).mul (hg w hw).meas
  have h1 (x : ℝ) (w : ℂ) (hw : w ∈ S) :
      ‖(B ω x : ℂ) * limitV h c l w x‖ ≤ B ω x * v x := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hB.2.1 _ _)]
    exact mul_le_mul_of_nonneg_left (hb _ (hr w hw) x) (hB.2.1 _ _)
  constructor
  · intro w hsw
    have hint := hw.mono' (hf w hsw).aestronglyMeasurable (ae_of_all _ fun x => h1 x w hsw)
    rw [Function.comp_apply, Pi.neg_apply, Complex.norm_exp, Real.exp_le_one_iff, Complex.neg_re, neg_nonpos]
    rw [← show Complex.reCLM (∫ x, (B ω x : ℂ) * limitV h c l w x) =
      (∫ x, (B ω x : ℂ) * limitV h c l w x).re from rfl,
      ← Complex.reCLM.integral_comp_comm hint]
    apply integral_nonneg
    intro x
    simpa using mul_nonneg (hB.2.1 ω x) ((hg w hsw).nn x)
  · exact (hol_integral hs hf hw (ae_of_all _ fun x =>
      ⟨h1 x, (limit_hol hh hc hl hs hr x).const_mul _⟩)).neg.cexp

def realV (h c : ℝ → ℝ) (l : Window) (t x : ℝ) := (limitV h c l t x).re

lemma limit_real (hh : IsCurve h) (hc : Base c) (hl : 0 < l.length) (ht : -(1/2 : ℝ) < t) :
    limitV h c l t = fun x => (realV h c l t x : ℂ) := by
  obtain ⟨_, _, _, hS, hr⟩ := regular_near hh hc l ht
  funext x
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]
    have ht' := (Complex.continuous_im.tendsto _).comp (iter_tendsto hh hc hl (hr _ hS) x)
    apply tendsto_nhds_unique ht'
    apply tendsto_const_nhds.congr
    intro n
    obtain ⟨f, hf⟩ := iter_real h c l t n
    simp [hf]

lemma real_eq (hh : IsCurve h) (hc : Base c) (hl : 0 < l.length) (ht : -(1/2 : ℝ) < t) :
    realV h c l t = update h (realWire c l t) (realV h c l t) := by
  obtain ⟨_, _, _, hS, hr⟩ := regular_near hh hc l ht
  have he := limit_eq hh hc hl (hr _ hS)
  rw [limit_real hh hc hl ht] at he
  funext x
  exact Complex.ofReal_injective ((congrFun he x).trans (step_real _ _ _ _ _ _))

lemma transform_real (P : Measure Ω) (B : Ω → ℝ → ℝ) (hh : IsCurve h)
    (hc : Base c) (hl : 0 < l.length) (ht : -(1/2 : ℝ) < t) :
    transform P B h c l t = Complex.ofReal (∫ ω, weight B (realV h c l t) ω ∂P) := by
  unfold transform
  rw [limit_real hh hc hl ht]
  simp only [transform_real_aux, integral_complex_ofReal]

lemma real_box (hh : IsCurve h) (hc : Base c) (hl : 0 < l.length) (ht : -(1/2 : ℝ) < t) :
    ∃ K : ℝ, 1 ≤ K ∧ Box K (realV h c l t) := by
  obtain ⟨C, _, _, hS, hr⟩ := regular_near hh hc l ht
  have hg := limit_good hh hc hl (hr _ hS)
  refine ⟨1+C, le_add_of_nonneg_right (zero_le_one.trans (hr _ hS).one),
    Complex.continuous_re.measurable.comp hg.meas, hg.nn, fun x => ?_⟩
  exact (Complex.re_le_norm _).trans (hg.ub x)

lemma solution_int (hh : IsCurve h) (hc : Base c) (hl : 0 < l.length)
    (ht : -(1/2 : ℝ) < t) : Integrable (realV h c l t) volume := by
  obtain ⟨C, _, _, hS, hr⟩ := regular_near hh hc l ht
  obtain ⟨v,_,hi,hb⟩ := limit_envelope hh hc hl C (hr t hS).one
  obtain ⟨_, _, hv⟩ := real_box hh hc hl ht
  apply hi.mono' hv.meas.aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (hb t (hr t hS) x)

lemma real_test (hc : Base c) (l : Window) (ht : -(1/2 : ℝ) < t) (ht0 : t ≤ 0) :
    Box 1 (realWire c l t) := by
  refine ⟨(measurable_const.mul hc.meas).piecewise l.meas hc.meas, fun x => ?_,fun x => ?_⟩

  · unfold realWire
    split_ifs <;> first | exact hc.nn _ | exact mul_nonneg (neg_nonneg.mpr ht0) (hc.nn x)
  · unfold realWire
    split_ifs <;> first | exact hc.ub _ | exact product_le_unit (by linarith) (hc.nn x) (hc.ub x)

lemma unit_box (hh : IsCurve h) (hc : Base c) (hl : 0 < l.length)
    (ht : -(1/2 : ℝ) < t) (ht0 : t ≤ 0) : Box 1 (realV h c l t) := by
  obtain ⟨_,_,hv⟩ := real_box hh hc hl ht
  refine ⟨hv.meas,hv.nn,fun x => ?_⟩
  rw [congrFun (real_eq hh hc hl ht) x, update]
  exact sub_le_self _ (mul_nonneg ((real_test hc l ht ht0).nn x) (Real.exp_pos _).le)

lemma equality [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g) (hlaw : SameTiming P B h P' B' g)
    (hc : Base c) (hl : 0 < l.length) (ht : -(1/2 : ℝ) < t) :
    laplace P B (realV h c l t) = laplace P' B' (realV g c l t) := by
  unfold laplace
  apply Complex.ofReal_injective
  rw [← transform_real P B hh hc hl ht, ← transform_real P' B' hg hc hl ht]
  refine continue_real (fun s hs => transform_analytic hB hh hc hl hs)
    (fun s hs => transform_analytic hB' hg hc hl hs) ?_ ht
  intro s hs hs0
  rw [transform_real P B hh hc hl hs, transform_real P' B' hg hc hl hs]
  exact congrArg Complex.ofReal (hlaw.extend hB hB' hh hg (real_test hc l hs hs0)
    (unit_box hh hc hl hs hs0) (solution_int hh hc hl hs) (real_eq hh hc hl hs)
    (unit_box hg hc hl hs hs0) (solution_int hg hc hl hs) (real_eq hg hc hl hs))

end Masked

namespace Atoms

open PastMap
variable {z f g u v : ℝ → ℝ} {s a b e : ℝ}

structure Response (h z f u : ℝ → ℝ) : Prop where
  box : Box 1 u
  int : Integrable u volume
  eqn : ∀ x, u x = 1 - z x * Real.exp (-(f x + future h u x))

lemma Response.source (hu : Response h z f u) : Source u := Source.bound hu.box hu.int

lemma response_exists (hh : IsCurve h) (hz : Inside.Base z) (hf : Source f) :
    ∃ u, Response h z f u := by
  let w x := z x * Real.exp (-f x)
  have hw : Box 1 w := ⟨hz.meas.mul hf.meas.neg.exp,
    fun x => mul_nonneg (hz.nn x) (Real.exp_pos _).le,
    fun x => product_le_unit (hz.ub x) (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf.nn x)))⟩
  have hi : Integrable (complTest w) volume := by
    apply (hz.int.add hf.int).mono_nonneg hw.compl.meas.aestronglyMeasurable
      (ae_of_all _ hw.compl.nn)
    refine ae_of_all _ fun x => ?_
    have h1 := mul_le_of_le_one_left (loss_nn (hf.nn x)) (hz.ub x)
    have h2 := loss_upper (f x)
    unfold loss at h1 h2
    simp only [Pi.add_apply,complTest,w]
    linarith
  obtain ⟨u,hb,hu,he⟩ := solve hh hw hi
  refine ⟨u,hb,hu,fun x => ?_⟩
  simpa only [w,update,neg_add,Real.exp_add,mul_assoc] using congrFun he x

lemma response_error (hh : IsCurve h) (hz : Box 1 z) (hg : Source g)
    (hu : Response h z f u) (hv : Response h z g v)
    {d : ℝ → ℝ} (hd : Box 1 d) (he : ∀ x, u x ≤ v x + d x)
    (x : ℝ) (hn : 0 ≤ e) (hl : f x ≤ g x + e) :
    u x ≤ v x + (e + future h d x) := by
  have h1 := add_nonneg hn (future_nn hh hd.nn x)
  have h2 := loss_dist (add_nonneg (hg.nn x) (future_nn hh hv.box.nn x)) h1
    (x := f x + future h u x) (by linarith [future_error hh hu.box hv.box hd he x])
  have h3 := mul_le_mul_of_nonneg_left h2 (hz.nn x)
  unfold loss at h3
  rw [hu.eqn x,hv.eqn x]
  linarith [mul_le_of_le_one_left h1 (hz.ub x)]

lemma stability (hh : IsCurve h) (hz : Box 1 z) (hf : Source f) (hg : Source g)
    (hu : Response h z f u) (hv : Response h z g v) :
    (∫ x, |u x - v x|) ≤ (∫ x, |f x - g x|) / (1-area h) := by
  let d := fun x => |u x - v x|
  have hd : Box 1 d := by
    refine ⟨continuous_abs.measurable.comp (hu.box.meas.sub hv.box.meas),
      fun _ => abs_nonneg _, fun x => abs_le.mpr ?_⟩
    constructor <;> linarith [hu.box.ub x, hu.box.nn x, hv.box.ub x, hv.box.nn x]
  have hi : Integrable d volume := (hu.int.sub hv.int).abs
  have he (x) : d x ≤ |f x - g x| + future h d x := by
    have h1 := response_error hh hz hg hu hv hd
      (fun y => by unfold d; linarith [le_abs_self (u y - v y)]) x (abs_nonneg (f x-g x))
      (by linarith [le_abs_self (f x-g x)])
    have h2 := response_error hh hz hf hv hu hd
      (fun y => by unfold d; linarith [neg_le_abs (u y - v y)]) x (abs_nonneg (f x-g x))
      (by linarith [neg_le_abs (f x-g x)])
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨h1,h2⟩ := future_mass hh hd.meas hi
  have h3 := (hf.int.sub hg.int).abs
  have h4 := integral_mono hi (h3.add h1) he
  rw [integral_add' h3 h1, h2] at h4
  rw [le_div_iff₀ (sub_pos.mpr hh.subcrit)]
  change (∫ x, d x) * _ ≤ (∫ x, |(f-g) x|)
  linarith

def field (h : ℝ → ℝ) (s a b x : ℝ) := a*h (0-x) + b*h (s-x)

lemma field_source (hh : IsCurve h) (s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Source (field h s a b) :=
  ((Source.atom hh 0).scale ha).add ((Source.atom hh s).scale hb)

def inputs (h : ℝ → ℝ) (p q : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) :=
  future h (p n) x + future h (q n) x

lemma response_limit {p q U : ℕ → ℝ → ℝ}
    (hh : IsCurve h) (hz : Box 1 z) (hp : Spike p 0 a) (hq : Spike q s b)
    (hu : ∀ n, Response h z (inputs h p q n) (U n))
    (hv : Response h z (field h s a b) v) :
    Tendsto (fun n => ∫ x, |U n x - v x|) atTop (𝓝 0) := by
  have he := (hp.future_limit hh).add (hq.future_limit hh)
  rw [zero_add] at he
  have ht := he.div_const (1-area h)
  rw [zero_div] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => integral_nonneg fun x => abs_nonneg _)
  intro n
  apply (stability hh hz (((hp.src n).future hh).add ((hq.src n).future hh))
    (field_source hh s hp.nn hq.nn) (hu n) hv).trans
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr hh.subcrit).le
  have i1 := (((hp.src n).future hh).int.sub ((Source.atom hh 0).scale hp.nn).int).abs
  have i2 := (((hq.src n).future hh).int.sub ((Source.atom hh s).scale hq.nn).int).abs
  simp only [Pi.sub_apply] at i1 i2
  rw [← integral_add i1 i2]
  apply integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _) (i1.add i2)
  refine ae_of_all _ fun x => ?_
  simp only [Pi.add_apply,field,add_sub_add_comm]
  exact abs_add_le _ _

lemma future_continuous {K : ℝ} (hh : IsCurve h) (hv : Box K v) (hi : Integrable v volume) :
    Continuous (future h v) := by
  obtain ⟨M,hM⟩ := hh.2.2.2.1
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rw [ContinuousAt, tendsto_iff_seq_tendsto]
  intro y hy
  let t n := y n - x
  have ht : Tendsto t atTop (𝓝 0) := by simpa using hy.sub_const x
  have hl := (translation_l1 hi ht).const_mul M
  rw [mul_zero] at hl
  rw [tendsto_iff_dist_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ => dist_nonneg)
  intro n
  have hi' : Integrable (Broad.slide v (-(t n))) volume := by
    unfold Broad.slide; simpa using hi.comp_add_right (t n)
  have h := Broad.future_lip hh hM (Broad.Box_slide hv (-(t n))) hv hi' hi x
  rw [Broad.slide_future,show x - -t n = y n by unfold t; ring] at h
  simpa only [Function.comp_apply,Real.dist_eq,Real.norm_eq_abs,Broad.diff,
    Broad.slide,sub_neg_eq_add,add_comm _ (t n)] using h

lemma uniform {U : ℕ → ℝ → ℝ} {d : ℕ → ℝ} (hh : IsCurve h)
    (hu : ∀ n, Box 1 (U n)) (hi : ∀ n, Integrable (U n) volume)
    (hv : Box 1 v) (hj : Integrable v volume)
    (hl : Tendsto (fun n => ∫ x, |U n x - v x|) atTop (𝓝 0))
    (hd : Tendsto d atTop (𝓝 0)) (s : ℝ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ Set.Ioc s (s+d n), |future h (U n) x - future h v s| ≤ ε := by
  obtain ⟨M,hM⟩ := hh.2.2.2.1
  have ht := hl.const_mul M
  rw [mul_zero] at ht
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.mp
    ((future_continuous hh hv hj).continuousAt (x := s)) _ (half_pos he)
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos he)), hd.eventually (gt_mem_nhds hδ)]
    with n hn hn'
  intro x hx
  have h1 := hc (show dist x s < δ by
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hx.1)]
    linarith [hx.2,show d n < δ from hn'])
  have h2 := (Broad.future_lip hh hM (hu n) hv (hi n) hj x).trans hn.le
  rw [Real.dist_eq] at h1
  exact (abs_sub_le _ (future h v x) _).trans (by linarith)


variable {d A B₁ : ℝ} {U : ℝ → ℝ}

def patch (z : ℝ → ℝ) (s d A B₁ x : ℝ) :=
  if x ∈ Set.Ioc 0 d then -(A/d) else if x ∈ Set.Ioc s (s+d) then -(B₁/d) else z x

def excess (h z U : ℝ → ℝ) (s d A : ℝ) :=
  (Set.Ioc s (s+d)).indicator fun x =>
    (z x + A/d)*Real.exp (-future h U x)

structure Piece (h z U : ℝ → ℝ) (s d A : ℝ) : Prop where
  box : Box (1 + A/d) (excess h z U s d A)
  int : Integrable (excess h z U s d A) volume
  mass : (∫ x, excess h z U s d A x) ≤ d+A
  sandwich : ∀ x ∈ Set.Ioc s (s+d),
    A/d * Real.exp (-future h U x) ≤ excess h z U s d A x ∧
    excess h z U s d A x ≤ 1 + A/d * Real.exp (-future h U x)

lemma piece {K : ℝ} (hh : IsCurve h) (hz : Box 1 z) (hU : Box K U)
    (s : ℝ) (hd : 0 < d) (hA : 0 ≤ A) : Piece h z U s d A := by
  have he x : Real.exp (-future h U x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (future_nn hh hU.nn x))
  have hf : Box (1+A/d) (excess h z U s d A) := by
    refine ⟨((hz.meas.add measurable_const).mul
      (future_meas hh hU.meas).neg.exp).indicator measurableSet_Ioc,?_,?_⟩
    · exact Set.indicator_nonneg fun x _ =>
        mul_nonneg (add_nonneg (hz.nn x) (by positivity)) (Real.exp_pos _).le
    · intro x
      by_cases hx : x ∈ Set.Ioc s (s+d)
      · rw [excess,Set.indicator_of_mem hx]
        exact (mul_le_of_le_one_right (add_nonneg (hz.nn x) (by positivity)) (he x)).trans
          (add_le_add (hz.ub x) le_rfl)
      rw [excess,Set.indicator_of_notMem hx]
      positivity
  have hub (x) : excess h z U s d A x ≤ (1+A/d)*QuakeTiming.segment s (s+d) x := by
    by_cases hx : x ∈ Set.Ioc s (s+d)
    · simpa only [QuakeTiming.segment,Set.indicator_of_mem hx,mul_one] using hf.ub x
    simp [excess,QuakeTiming.segment,hx]
  have hi := ((segment_int s (s+d)).const_mul (1+A/d)).mono_nonneg
    hf.meas.aestronglyMeasurable (ae_of_all _ hf.nn) (ae_of_all _ hub)
  refine ⟨hf,hi,?_,?_⟩
  · apply (integral_mono hi ((segment_int _ _).const_mul _) hub).trans
    rw [integral_const_mul,QuakeTiming.segment,integral_indicator measurableSet_Ioc,
      setIntegral_const,Real.volume_real_Ioc,add_sub_cancel_left,max_eq_left hd.le,
      smul_eq_mul,mul_one,add_mul,one_mul,div_mul_cancel₀ _ hd.ne']
  · intro x hx
    rw [excess,Set.indicator_of_mem hx,add_mul]
    exact ⟨le_add_of_nonneg_left (mul_nonneg (hz.nn _) (Real.exp_pos _).le),
      add_le_add (product_le_unit (hz.ub _) (Real.exp_pos _).le (he x)) le_rfl⟩

structure Split (h z U : ℝ → ℝ) (s d A B₁ : ℝ) : Prop where
  left : Piece h z U 0 d A
  right : Piece h z U s d B₁
  sum : U = fun x => (excess h z U 0 d A x + excess h z U s d B₁ x) + update h z U x
  regular : Response h z (fun x => future h (excess h z U 0 d A) x +
    future h (excess h z U s d B₁) x) (update h z U)
  convolution : ∀ x, future h U x = future h (excess h z U 0 d A) x +
    future h (excess h z U s d B₁) x + future h (update h z U) x

lemma decompose {K : ℝ} (hh : IsCurve h) (hz : Box 1 z) (hU : Box K U)
    (hi : Integrable U volume) (hd : 0 < d) (hs : d < s) (hA : 0 ≤ A) (hB₁ : 0 ≤ B₁)
    (he : U = update h (patch z s d A B₁) U) : Split h z U s d A B₁ := by
  have hp := piece hh hz hU 0 hd hA
  have hq := piece hh hz hU s hd hB₁
  have hsum : U = fun x =>
      (excess h z U 0 d A x + excess h z U s d B₁ x) + update h z U x := by
    funext x
    have hx := congrFun he x
    by_cases h1 : x ∈ Set.Ioc 0 d
    · have h2 : x ∉ Set.Ioc s (s+d) := fun h => (h1.2.trans hs.le).not_gt h.1
      simp only [update,patch,excess,zero_add,Set.indicator_of_mem h1,Set.indicator_of_notMem h2,
        ite_eq_left h1] at hx ⊢
      linarith
    · by_cases h2 : x ∈ Set.Ioc s (s+d)
      · simp only [update,patch,excess,zero_add,Set.indicator_of_mem h2,Set.indicator_of_notMem h1,
          ite_eq_right h1,ite_eq_left h2] at hx ⊢
        linarith
      simpa [patch,h1,h2,excess,update] using hx
  have hw : Box 1 (update h z U) :=
    ⟨measurable_const.sub (hz.meas.mul (future_meas hh hU.meas).neg.exp),
      fun x => sub_nonneg.mpr (product_le_unit (hz.ub x) (Real.exp_pos _).le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (future_nn hh hU.nn x)))),
      fun x => sub_le_self _ (mul_nonneg (hz.nn x) (Real.exp_pos _).le)⟩
  have hw' := hi.mono_nonneg hw.meas.aestronglyMeasurable (ae_of_all _ hw.nn)
    (ae_of_all _ fun x => (le_add_of_nonneg_left (add_nonneg (hp.box.nn x)
      (hq.box.nn x))).trans_eq (congrFun hsum x).symm)
  have hb : Box ((1+A/d)+(1+B₁/d)) (fun x => excess h z U 0 d A x + excess h z U s d B₁ x) :=
    ⟨hp.box.meas.add hq.box.meas,fun x => add_nonneg (hp.box.nn _) (hq.box.nn _),
      fun x => add_le_add (hp.box.ub _) (hq.box.ub _)⟩
  have hconv := congrArg (future h) hsum
  rw [future_add hh hb hw,future_add hh hp.box hq.box] at hconv
  refine ⟨hp,hq,hsum,⟨hw,hw',fun x => ?_⟩,congrFun hconv⟩
  exact congrArg (fun y => 1 - z x * Real.exp (-y)) (congrFun hconv x)


lemma matched [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g) (hlaw : SameTiming P B h P' B' g)
    (hz : Inside.Base z) (hd : 0 < d) (hs : d < s) (hA : 0 ≤ A) (hB₁ : 0 ≤ B₁) :
    ∃ U V, Split h z U s d A B₁ ∧ Split g z V s d A B₁ ∧
      laplace P B U = laplace P' B' V := by
  let L : Masked.Window := ⟨s+d,Set.Ioc 0 d ∪ Set.Ioc s (s+d),
    measurableSet_Ioc.union measurableSet_Ioc,by
      rintro x (h|h)
      · exact ⟨h.1,by linarith [h.2]⟩
      · exact ⟨(hd.trans hs).trans h.1,h.2⟩⟩
  let t := 1+A+B₁
  have ht : 0 < t := by unfold t; positivity
  let c (x : ℝ) := if x ∈ Set.Ioc 0 d then A/t else
    if x ∈ Set.Ioc s (s+d) then B₁/t else z x
  have hc : Box 1 c := by
    refine ⟨measurable_const.piecewise measurableSet_Ioc
      (measurable_const.piecewise measurableSet_Ioc hz.meas),fun x => ?_,fun x => ?_⟩
    · unfold c; split_ifs <;> first | positivity | exact hz.nn _
    · unfold c; split_ifs <;> first | exact hz.ub _ | rw [div_le_one ht]; unfold t; linarith
  have hc' : Inside.Base c := by
    refine ⟨hc,(hz.int.add (segment_int 0 (s+d))).mono_nonneg hc.compl.meas.aestronglyMeasurable
      (ae_of_all _ hc.compl.nn) (ae_of_all _ fun x => ?_)⟩
    change complTest c x ≤ complTest z x + QuakeTiming.segment 0 (s+d) x
    by_cases hx : x ∈ L.support
    · rw [QuakeTiming.segment,Set.indicator_of_mem (L.sub hx)]
      exact (hc.compl.ub x).trans (le_add_of_nonneg_left (hz.toBox.compl.nn x))
    have hx1 : x ∉ Set.Ioc 0 d := fun h => hx (.inl h)
    have hx2 : x ∉ Set.Ioc s (s+d) := fun h => hx (.inr h)
    exact le_add_of_le_of_nonneg (by simp only [complTest,c,ite_eq_right hx1,ite_eq_right hx2,le_refl]) ((segment_box _ _).nn _)
  have he : Masked.realWire c L (t/d) = patch z s d A B₁ := by
    funext x
    by_cases hx : x ∈ Set.Ioc 0 d
    · have h1 : x ∈ L.support := .inl hx
      simp only [Masked.realWire,patch,c,ite_eq_left hx,ite_eq_left h1]
      field_simp
    by_cases hy : x ∈ Set.Ioc s (s+d)
    · have h2 : x ∈ L.support := .inr hy
      simp only [Masked.realWire,patch,c,ite_eq_right hx,ite_eq_left hy,ite_eq_left h2]
      field_simp
    have h3 : x ∉ L.support := fun h => h.elim hx hy
    simp only [Masked.realWire,patch,c,ite_eq_right hx,ite_eq_right hy,ite_eq_right h3]
  have hl : 0 < L.length := add_pos (hd.trans hs) hd
  have ht' : -(1/2:ℝ) < t/d := lt_trans (by norm_num) (div_pos ht hd)
  have hsplit {k} (hk : IsCurve k) : Split k z (Masked.realV k c L (t/d)) s d A B₁ := by
    obtain ⟨_,_,hu⟩ := Masked.real_box hk hc' hl ht'
    apply decompose hk hz.toBox hu (Masked.solution_int hk hc' hl ht') hd hs hA hB₁
    rw [← he]
    exact Masked.real_eq hk hc' hl ht'
  exact ⟨_,_,hsplit hh,hsplit hg,Masked.equality hB hB' hh hg hlaw hc' hl ht'⟩

/-- The regular solution and the two limiting masses of the pulse equations. -/
structure Solution (h z : ℝ → ℝ) (s e A B₁ : ℝ) where
  a : ℝ
  b : ℝ
  v : ℝ → ℝ
  first : 0 ≤ a
  second : 0 ≤ b
  resp : Response h z (field h s a b) v
  late : b = amplitude e (B₁ * Real.exp (-future h v s))
  early : a = amplitude e (A * Real.exp (-(h s*b + future h v 0)))

def Solution.value (r : Solution h z s e A B₁) (P : Measure Ω) (B : Ω → ℝ → ℝ) :=
  ∫ ω, Real.exp (-(B ω 0 * r.a + B ω s * r.b + pairing B r.v ω)) ∂P

section Limit

variable {w : ℕ → ℝ} {V : ℕ → ℝ → ℝ}

lemma narrow (hw : ∀ n, 0 < w n) (hs : ∀ n, w n < s) (_hA : 0 ≤ A)
    {t : ℝ} (hc : ∀ n, Piece h z (V n) t (w n) A) :
    Narrow (fun n => excess h z (V n) t (w n) A) t w := by
  refine ⟨fun n => ⟨_,(hc n).box⟩,fun n => (hc n).int,
    fun n x hx => Set.indicator_of_notMem hx _,s+A,fun n x => ?_⟩
  apply ((hc n).box.ub x).trans
  rw [← div_eq_mul_inv, show 1 + A / w n = (w n + A) / w n by rw [add_div,div_self (hw n).ne']]
  exact div_le_div_of_nonneg_right (add_le_add (hs n).le le_rfl) (hw n).le

lemma narrow_bound {t : ℝ} (hs : ∀ n, w n < s)
    (hc : ∀ n, Piece h z (V n) t (w n) A) (n : ℕ) :
    (∫ x, excess h z (V n) t (w n) A x) ∈ Set.Icc 0 (s+A) :=
  ⟨integral_nonneg (hc n).box.nn,
    (hc n).mass.trans (add_le_add (hs n).le le_rfl)⟩

lemma limit [IsProbabilityMeasure P] (hB : IsStationaryBackground P B)
    (hh : IsCurve h) (hz : Inside.Base z)
    (h0 : ∀ᵐ ω ∂P, Tendsto (fun n => oscillation B (w n) (ω,0)) atTop (𝓝 0))
    (h1 : ∀ᵐ ω ∂P, Tendsto (fun n => oscillation B (w n) (ω,s)) atTop (𝓝 0))
    (hw : ∀ n, 0 < w n) (hs : ∀ n, w n < s) (ht : Tendsto w atTop (𝓝 0))
    (hA : 0 ≤ A) (hB₁ : 0 ≤ B₁) (he : 0 < e) (he' : Tendsto h (𝓝[>] 0) (𝓝 e))
    (hV : ∀ n, Split h z (V n) s (w n) A B₁)
    (ha : Tendsto (fun n => ∫ x, excess h z (V n) 0 (w n) A x) atTop (𝓝 a))
    (hb : Tendsto (fun n => ∫ x, excess h z (V n) s (w n) B₁ x) atTop (𝓝 b)) :
    ∃ r : Solution h z s e A B₁,
      Tendsto (fun n => laplace P B (V n)) atTop (𝓝 (r.value P B)) := by
  let p n := excess h z (V n) 0 (w n) A
  let q n := excess h z (V n) s (w n) B₁
  let W n := update h z (V n)
  have hp : Narrow p 0 w := narrow hw hs hA (fun n => (hV n).left)
  have hq : Narrow q s w := narrow hw hs hB₁ (fun n => (hV n).right)
  have hp' := hp.spike ht ha
  have hq' := hq.spike ht hb
  obtain ⟨v,hv⟩ := response_exists hh hz (field_source hh s hp'.nn hq'.nn)
  have hW (n) : Response h z (inputs h p q n) (W n) := (hV n).regular
  have hl := response_limit hh hz.toBox hp' hq' hW hv
  have huni := uniform hh (fun n => (hW n).box) (fun n => (hW n).int) hv.box hv.int hl ht
  have hconv n x : future h (V n) x =
      future h (p n) x + future h (q n) x + future h (W n) x := (hV n).convolution x
  have late : b = amplitude e (B₁ * Real.exp (-future h v s)) := by
    apply tendsto_nhds_unique hb
    apply narrow_mass (F := fun n => future h (W n)) hh hq
      (fun n => (narrow_bound hs (fun n => (hV n).right) n).2) hw ht he hB₁ he' _
      (huni s)
    intro n x hx
    have hoff : future h (p n) x = 0 := by
      rw [future_tail (r := x) hh,Set.Ioc_self,Measure.restrict_empty,integral_zero_measure]
      intro y hy
      apply hp.off
      rintro ⟨_,h⟩
      linarith [hx.1,hs n]
    have h := (hV n).right.sandwich x hx
    rw [hconv,hoff,zero_add] at h
    exact h
  have early : a = amplitude e (A * Real.exp (-(h s*b + future h v 0))) := by
    apply tendsto_nhds_unique ha
    refine narrow_mass (F := fun n x => future h (q n) x + future h (W n) x) hh hp
      (fun n => (narrow_bound hs (fun n => (hV n).left) n).2) hw ht he hA he' ?_ ?_
    · intro n x hx
      have h := (hV n).left.sandwich x hx
      rw [hconv,add_assoc] at h
      exact h
    intro ε hε
    filter_upwards [huni 0 _ (half_pos hε),
      hq.uniform_future hh ((hw 0).trans (hs 0)) ht hb _ (half_pos hε)] with n hn hn'
    intro x hx
    have h := hn x hx
    rw [zero_add] at hx
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (by linarith [hn' x hx])
  refine ⟨⟨a,b,v,hp'.nn,hq'.nn,hv,late,early⟩,?_⟩
  let L n x := p n x + q n x
  have hL (n) : Source (L n) := (hp.src n).add (hq.src n)
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => pairing B (L n) ω) atTop
      (𝓝 (B ω 0 * a + B ω s * b)) := by
    filter_upwards [local_paths hB,h0,h1,ae_all_iff.mpr fun n =>
      (hp.src n).pair_add hB (hq.src n)] with ω hw' hω hω' hn
    exact ((hp.pairing_limit hw' hω ha).add (hq.pairing_limit hw' hω' hb)).congr
      fun n => (hn n).symm
  apply (average_limit hB (fun n => (hW n).source) hv.source hl
    (fun n => pair_meas hB (hL n).meas) (fun n => (hL n).pair_nn hB) hlim).congr
  intro n
  apply integral_congr_ae
  filter_upwards [(hL n).pair_add hB (hW n).source] with ω hw'
  change Real.exp (-(pairing B (L n) ω + pairing B (W n) ω)) = _
  rw [← hw']
  exact congrArg (fun U => weight B U ω) (hV n).sum.symm

end Limit

/-- Two point inputs with an arbitrary integrable regular deficit. The ordinary
test z is retained both in the gap and beyond the second input. -/
theorem two_atom_identity [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g) (hlaw : SameTiming P B h P' B' g)
    (h0 : RateTime P B 0) (h1 : RateTime P B s)
    (h0' : RateTime P' B' 0) (h1' : RateTime P' B' s)
    {e' : ℝ} (he : 0 < e) (he' : 0 < e')
    (ht : Tendsto h (𝓝[>] 0) (𝓝 e)) (ht' : Tendsto g (𝓝[>] 0) (𝓝 e'))
    (hz : Inside.Base z) (hs : 0 < s) (hA : 0 ≤ A) (hB₁ : 0 ≤ B₁) :
    ∃ r : Solution h z s e A B₁, ∃ r' : Solution g z s e' A B₁,
      r.value P B = r'.value P' B' := by
  have hw : Tendsto Signed.width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hw.eventually (gt_mem_nhds hs))
  let w n := Signed.width (n+N)
  have hp (n) : 0 < w n := by unfold w Signed.width; positivity
  have hd (n) : w n < s := hN _ (Nat.le_add_left _ _)
  choose U V hU hV heq using fun n =>
    matched hB hB' hh hg hlaw hz (hp n) (hd n) hA hB₁
  obtain ⟨a,_,a',_,i,hi,ha,ha'⟩ := extract_pair
    (narrow_bound hd (fun n => (hU n).left))
    (narrow_bound hd (fun n => (hV n).left))
  obtain ⟨b,_,b',_,j,hj,hb,hb'⟩ := extract_pair
    (narrow_bound (fun n => hd (i n)) (fun n => (hU (i n)).right))
    (narrow_bound (fun n => hd (i n)) (fun n => (hV (i n)).right))
  let k n := i (j n)
  have hk := (tendsto_add_atTop_nat N).comp (hi.comp hj)
  obtain ⟨r,hr⟩ := limit hB hh hz (h0.mono fun _ h => h.comp hk)
    (h1.mono fun _ h => h.comp hk) (fun n => hp (k n)) (fun n => hd (k n))
    (hw.comp hk) hA hB₁ he ht (fun n => hU (k n)) (ha.comp hj) hb
  obtain ⟨r',hr'⟩ := limit hB' hg hz (h0'.mono fun _ h => h.comp hk)
    (h1'.mono fun _ h => h.comp hk) (fun n => hp (k n)) (fun n => hd (k n))
    (hw.comp hk) hA hB₁ he' ht' (fun n => hV (k n)) (ha'.comp hj) hb'
  exact ⟨r,r',tendsto_nhds_unique (hr.congr fun n => heq (k n)) hr'⟩

end Atoms


/-- Positive resolvent density. The convolution equation holds pointwise,
including at the chosen zero extension. -/
structure Resolvent (h R : ℝ → ℝ) : Prop where
  curve : IsCurve h
  box : ∃ K, Box K R
  int : Integrable R volume
  off : ∀ x, x ≤ 0 → R x = 0
  eqn : ∀ x, R x = h x + future h (fun y => R (-y)) (-x)

namespace Resolvent

open PastMap

variable {R : ℝ → ℝ} {K e : ℝ}

lemma exists_density (hh : IsCurve h) : ∃ R, Resolvent h R := by
  obtain ⟨M,hM⟩ := hh.2.2.2.1
  have hq : Box M (fun x => h (-x)) :=
    ⟨hh.1.comp measurable_neg,fun _ => hh.nn _,fun _ => hM _⟩
  obtain ⟨v,hv,hi,he⟩ := resolvent hh hq hh.int.comp_neg
  refine ⟨fun x => v (-x),hh,⟨_,hv.meas.comp measurable_neg,fun _ => hv.nn _,fun _ => hv.ub _⟩,
    hi.comp_neg,?_,?_⟩
  · have bound (n : ℕ) : ∀ y, 0 ≤ y → v y ≤ area h ^ n * (M/(1-area h)) := by
      induction n with
      | zero => intro y _; simpa using hv.ub y
      | succ n ih =>
        intro y hy
        rw [he y,hh.2.2.1 (-y) (neg_nonpos.mpr hy),zero_add,pow_succ',mul_assoc]
        set d := area h ^ n * (M/(1-area h))
        change future h v y ≤ area h * d
        unfold area
        rw [← integral_mul_const]
        apply integral_mono_ae (future_int hh hv _) (hh.int.restrict.mul_const _)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        exact mul_le_mul_of_nonneg_left (ih _ (add_nonneg hy (le_of_lt hr))) (hh.nn _)
    intro x hx
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hh.area_nn hh.subcrit).mul_const
      (M/(1-area h))
    rw [zero_mul] at ht
    exact le_antisymm (ge_of_tendsto ht (Eventually.of_forall fun n =>
      bound n _ (neg_nonneg.mpr hx))) (hv.nn _)
  · intro x
    simpa only [neg_neg] using he (-x)

variable (r : Resolvent h R)
include r

lemma nn (x : ℝ) : 0 ≤ R x := r.box.choose_spec.nn x
lemma meas : Measurable R := r.box.choose_spec.meas

lemma mass : (∫ x, R x) = area h / (1-area h) := by
  have h1 := future_mass (f := fun y => R (-y)) r.curve (r.meas.comp measurable_neg) r.int.comp_neg
  have h2 := integral_congr_ae (μ := (volume : Measure ℝ)) (ae_of_all _ r.eqn)
  rw [integral_add r.curve.int h1.1.comp_neg,integral_neg_eq_self,
    h1.2,integral_neg_eq_self,curve_total r.curve] at h2
  rw [eq_div_iff (sub_pos.mpr r.curve.subcrit).ne']
  linarith

lemma echo_cont : Continuous (fun x => R x - h x) := by
  have hb : Box r.box.choose (fun x => R (-x)) :=
    ⟨r.meas.comp measurable_neg,fun _ => r.nn _,fun _ => r.box.choose_spec.ub _⟩
  have ht := (Atoms.future_continuous r.curve hb r.int.comp_neg).comp
    (continuous_neg (G := ℝ))
  convert ht using 1
  funext x
  simp only [Function.comp_apply]
  exact sub_eq_of_eq_add' (r.eqn x)

lemma cont : ContinuousOn R (Set.Ioi 0) := by
  have hh : (fun x => R x - h x) + h = R := by ext; simp
  simpa only [hh] using
    r.echo_cont.continuousOn.add r.curve.2.2.2.2.1

lemma initial (ht : Tendsto h (𝓝[>] 0) (𝓝 e)) : Tendsto R (𝓝[>] 0) (𝓝 e) := by
  have hf := (r.echo_cont.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  simpa only [r.off 0 le_rfl,r.curve.2.2.1 0 le_rfl,sub_zero,zero_add,sub_add_cancel]
    using hf.add ht

lemma gap (t : ℝ) : R t - h t = ∫ x in Set.Ioo 0 t, h x * R (t-x) := by
  have he := sub_eq_of_eq_add' (r.eqn t)
  rw [he,future]
  simp_rw [show ∀ x : ℝ, -(-t+x) = t-x by intro x; ring]
  rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  by_cases hx : 0 < x
  · rw [Set.indicator_of_mem (show x ∈ Set.Ioi 0 from hx)]
    rcases lt_or_ge x t with h1|h1
    · rw [Set.indicator_of_mem (show x ∈ Set.Ioo 0 t from ⟨hx,h1⟩)]
    rw [Set.indicator_of_notMem (show x ∉ Set.Ioo 0 t from fun h => h1.not_gt h.2),
      r.off _ (sub_nonpos.mpr h1),mul_zero]
  · rw [Set.indicator_of_notMem (show x ∉ Set.Ioi 0 from hx),
      Set.indicator_of_notMem (show x ∉ Set.Ioo 0 t from fun h => hx h.1)]

/-- First order correction from the convolution even when the curve itself
has no derivative at the origin. -/
lemma slope (ht : Tendsto h (𝓝[>] 0) (𝓝 e)) :
    Tendsto (fun t => (R t - h t) / t) (𝓝[>] 0) (𝓝 (e^2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht' := (ht.comp (tendsto_fst (f := 𝓝[>] (0:ℝ)) (g := 𝓝[>] (0:ℝ)))).mul
    ((r.initial ht).comp tendsto_snd)
  rw [← sq] at ht'
  obtain ⟨s,hs,u,hu,hle⟩ := mem_prod_iff.mp
    (ht'.eventually (Metric.ball_mem_nhds _ (half_pos hε)))
  obtain ⟨δ,hδ,hsmall⟩ := Metric.mem_nhdsWithin_iff.mp (inter_mem hs hu)
  filter_upwards [eventually_mem_nhdsWithin, (gt_mem_nhds hδ).filter_mono
    nhdsWithin_le_nhds] with t ht0 htd
  change 0 < t at ht0
  have hsu y (hy : 0 < y) (hy' : y < t) : y ∈ s ∩ u :=
    hsmall ⟨by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hy]; exact lt_trans hy' htd,hy⟩
  have hbd x (hx : x ∈ Set.Ioo 0 t) : ‖h x * R (t-x) - e^2‖ ≤ ε/2 := by
    have hmem : (x,t-x) ∈ s ×ˢ u :=
      ⟨(hsu x hx.1 hx.2).1,(hsu _ (sub_pos.mpr hx.2) (sub_lt_self _ hx.1)).2⟩
    exact le_of_lt (by simpa only [Set.mem_ofPred_eq,dist_eq_norm,Function.comp_apply] using hle hmem)
  have hi : IntegrableOn (fun x => h x * R (t-x)) (Set.Ioo 0 t) := by
    obtain ⟨M,hM⟩ := r.box
    apply r.curve.int.restrict.mul_bdd (c := M)
      (r.meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    exact ae_of_all _ fun x => by simpa [Real.norm_eq_abs,abs_of_nonneg (r.nn _)] using hM.ub (t-x)
  have hj : IntegrableOn (fun _ : ℝ => e^2) (Set.Ioo 0 t) :=
    integrableOn_const measure_Ioo_lt_top.ne
  have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun x => h x * R (t-x) - e^2) measure_Ioo_lt_top hbd
  rw [integral_sub hi hj,setIntegral_const,Real.volume_real_Ioo,sub_zero,max_eq_left ht0.le,
    smul_eq_mul] at hb
  rw [Real.dist_eq,r.gap,div_sub' ht0.ne',abs_div,abs_of_pos ht0,div_lt_iff₀ ht0]
  rw [Real.norm_eq_abs] at hb
  linarith [mul_pos hε ht0]

end Resolvent


namespace Filters

/-- Bounded integrable measurable densities with pointwise representatives. -/
def densities : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | Measurable f ∧ Integrable f volume ∧ ∃ M : ℝ, ∀ x, |f x| ≤ M}
  zero_mem' := ⟨measurable_const,integrable_zero _ _ _,0,by simp⟩
  add_mem' := by
    rintro f g ⟨hf,hi,M,hM⟩ ⟨hg,hj,K,hK⟩
    exact ⟨hf.add hg,hi.add hj,M+K,fun x => (abs_add_le _ _).trans (add_le_add (hM x) (hK x))⟩
  smul_mem' := by
    rintro a f ⟨hf,hi,M,hM⟩
    refine ⟨measurable_const.mul hf,hi.const_mul a,|a| * M,fun x => ?_⟩
    rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg _)

abbrev Density := ↥densities

namespace Density

def ofBox {K : ℝ} {f : ℝ → ℝ} (hf : Box K f) (hi : Integrable f volume) : Density :=
  ⟨f,hf.meas,hi,K,fun x => (abs_of_nonneg (hf.nn x)).le.trans (hf.ub x)⟩

lemma meas (f : Density) : Measurable (f : ℝ → ℝ) := f.property.1
lemma int (f : Density) : Integrable (f : ℝ → ℝ) volume := f.property.2.1
lemma bounded (f : Density) : ∃ M, ∀ x, |f.val x| ≤ M := f.property.2.2

def conv (f g : Density) (x : ℝ) := ∫ t, f.val t * g.val (x-t)

lemma existsAt (f g : Density) (x : ℝ) :
    ConvolutionExistsAt f.val g.val x (ContinuousLinearMap.mul ℝ ℝ) volume := by
  obtain ⟨M,hM⟩ := bounded g
  apply (int f).mul_bdd (c := M)
    ((meas g).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  exact ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact hM (x-t)

lemma conv_mem (f g : Density) : conv f g ∈ densities := by
  obtain ⟨M,hM⟩ := bounded g
  refine ⟨(show Measurable (fun p : ℝ × ℝ => f.val p.2 * g.val (p.1 - p.2)) from
    ((meas f).comp measurable_snd).mul
      ((meas g).comp (measurable_fst.sub measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable,
    (int f).integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) (int g),
    (∫ t, |f.val t| * M),fun x => ?_⟩
  apply abs_integral_le_integral_abs.trans
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    ((int f).abs.mul_const M) (ae_of_all _ fun t => by
      dsimp only; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _))

instance : Mul Density where
  mul f g := ⟨conv f g, conv_mem f g⟩

lemma mul_apply (f g : Density) (x : ℝ) :
    (f*g).val x = ∫ t, f.val t * g.val (x-t) := rfl

lemma comm (f g : Density) : f*g = g*f := by
  ext x
  change convolution f.val g.val (ContinuousLinearMap.mul ℝ ℝ) volume x = _
  rw [convolution_mul_swap,mul_apply]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

lemma assoc (f g k : Density) : (f*g)*k = f*(g*k) := by
  ext x
  let L := ContinuousLinearMap.mul ℝ ℝ
  refine convolution_assoc' L L L L (f := f.val) (g := g.val) (k := k.val)
    (μ := volume) (ν := volume) (x₀ := x) (fun a b c => mul_assoc a b c)
    (ae_of_all _ (existsAt f g)) (ae_of_all _ (existsAt g k)) ?_
  obtain ⟨M,hM⟩ := bounded k
  have h := ((int f).convolution_integrand L (int g)).mul_bdd (c := M)
    ((meas k).comp (measurable_const (a := x) |>.sub measurable_fst)).aestronglyMeasurable
    (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hM (x-p.1))
  exact h.congr (ae_of_all _ fun p => mul_assoc _ _ _)

lemma distrib (f g k : Density) : f*(g+k) = f*g+f*k := by
  ext x
  exact (existsAt f g x).distrib_add (existsAt f k x)

instance : NonUnitalCommRing Density where
  mul_assoc := assoc
  mul_comm := comm
  left_distrib := distrib
  right_distrib f g k := by rw [comm,distrib,comm k f,comm k g]
  zero_mul f := by ext x; simp [mul_apply]
  mul_zero f := by rw [comm]; ext x; simp [mul_apply]

instance : IsScalarTower ℝ Density Density where
  smul_assoc a f g := by
    ext x
    change (∫ t, a * f.val t * g.val (x-t)) = a * ∫ t, f.val t * g.val (x-t)
    simp only [mul_assoc,integral_const_mul]

instance : SMulCommClass ℝ Density Density where
  smul_comm a f g := by
    change a • (f*g) = f*(a • g)
    rw [mul_comm,← smul_mul_assoc,mul_comm]

def flip (f : Density) : Density :=
  ⟨fun x => f.val (-x),(meas f).comp measurable_neg,(int f).comp_neg,
    (bounded f).choose,fun x => (bounded f).choose_spec (-x)⟩

@[simp] lemma flip_flip (f : Density) : flip (flip f) = f := by
  ext x; change f.val (- -x) = _; rw [neg_neg]

@[simp] lemma flip_mul (f g : Density) : flip (f*g) = flip f * flip g := by
  ext x
  change (∫ t, f.val t * g.val (-x-t)) = ∫ t, f.val (-t) * g.val (-(x-t))
  rw [← integral_neg_eq_self]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by dsimp only; rw [show -x - -t = -(x-t) by ring]

@[simp] lemma flip_add (f g : Density) : flip (f+g) = flip f + flip g := rfl
@[simp] lemma flip_smul (c : ℝ) (f : Density) : flip (c • f) = c • flip f := rfl
@[simp] lemma flip_zero : flip 0 = 0 := rfl

end Density

abbrev Operator := Unitization ℝ Density

instance : StarRing Density where
  star := Density.flip
  star_involutive := Density.flip_flip
  star_mul f g := (Density.flip_mul f g).trans (mul_comm _ _)
  star_add := Density.flip_add

instance : StarModule ℝ Density where
  star_smul _ _ := rfl

lemma reflect (f : Density) (x : ℝ) : (star f).val x = f.val (-x) := rfl

def curve (hh : IsCurve h) : Density :=
  Density.ofBox ⟨hh.1,hh.nn,hh.2.2.2.1.choose_spec⟩ hh.int

def echo {R : ℝ → ℝ} (r : Resolvent h R) : Density :=
  Density.ofBox r.box.choose_spec r.int

lemma density_future (hh : IsCurve h) (f : Density) (x : ℝ) :
    (curve hh * f).val x = future h (fun y => f.val (-y)) (-x) := by
  rw [Density.mul_apply, future,← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  change h y * f.val (x-y) = _
  rcases lt_or_ge 0 y with hy|hy
  · rw [Set.indicator_of_mem (show y ∈ Set.Ioi 0 from hy)]
    rw [show -(-x+y) = x-y by ring]
  · rw [Set.indicator_of_notMem (show y ∉ Set.Ioi 0 from hy.not_gt),hh.2.2.1 _ hy,zero_mul]

lemma density_identity {R : ℝ → ℝ} (r : Resolvent h R) :
    echo r = curve r.curve + curve r.curve * echo r := by
  ext x
  change R x = h x + (curve r.curve * echo r).val x
  rw [density_future]
  exact r.eqn x

def A (hh : IsCurve h) : Operator := 1 - Unitization.inr (curve hh)
def S {R : ℝ → ℝ} (r : Resolvent h R) : Operator := 1 + Unitization.inr (echo r)

lemma inverse {R : ℝ → ℝ} (r : Resolvent h R) : A r.curve * S r = 1 := by
  have he := congrArg (Unitization.inr (R := ℝ)) (density_identity r)
  rw [Unitization.inr_add,Unitization.inr_mul] at he
  unfold A S
  linear_combination he

def unit {R : ℝ → ℝ} (r : Resolvent h R) : Operatorˣ :=
  ⟨A r.curve,S r,inverse r,(mul_comm _ _).trans (inverse r)⟩

def phase {R : ℝ → ℝ} (r : Resolvent h R) : Operatorˣ :=
  unit r * (star (unit r))⁻¹

lemma phase_reflect {R : ℝ → ℝ} (r : Resolvent h R) : star (phase r) = (phase r)⁻¹ := by
  simp [phase]

def rotation {R Q : ℝ → ℝ} (r : Resolvent h R) (s : Resolvent g Q) :=
  phase s * (phase r)⁻¹

lemma rotation_reflect {R Q : ℝ → ℝ} (r : Resolvent h R) (s : Resolvent g Q) :
    star (rotation r s) = (rotation r s)⁻¹ := by
  simp [rotation,phase_reflect,mul_comm]

lemma orbit_reflect {R Q : ℝ → ℝ} (r : Resolvent h R) (s : Resolvent g Q) (i : ℤ) :
    star ((rotation r s)^i) = (rotation r s)^(-i) := by
  rw [star_zpow,rotation_reflect, inv_zpow,zpow_neg]

end Filters

namespace Filters

variable {R Q : ℝ → ℝ} (r : Resolvent h R) (s : Resolvent g Q)

lemma phase_mul : (phase r : Operator) * star (A r.curve) = A r.curve := by
  have hi : (phase r) * star (unit r) = unit r := by simp [phase]
  exact congrArg Units.val hi

lemma phase_form : (phase r : Operator) = A r.curve * star (S r) := by
  have hi : phase r = unit r * star ((unit r)⁻¹) := by simp [phase]
  exact congrArg Units.val hi

lemma star_inverse : star (A r.curve) * star (S r) = 1 := by
  rw [mul_comm,← star_mul,inverse,star_one]

lemma phase_diff :
    1 - (phase r : Operator) = (star (A r.curve) - A r.curve) * star (S r) := by
  rw [phase_form,sub_mul,star_inverse]

variable {p : ℝ}

lemma scaled {hh : IsCurve h} {hg : IsCurve g}
    (he : ∀ x, 0 < x → g x = p*h x) : A hg = 1 - p • (1 - A hh) := by
  have hd : curve hg = p • curve hh := by
    ext x
    change g x = p * h x
    rcases lt_or_ge 0 x with hx|hx
    · exact he x hx
    · rw [hg.2.2.1 x hx,hh.2.2.1 x hx,mul_zero]
  rw [A,hd,Unitization.inr_smul,A,sub_sub_cancel]

lemma phase_transfer (he : ∀ x, 0 < x → g x = p*h x) :
    1 - (phase s : Operator) =
      p • (star (A r.curve) * star (S s) * (1 - (phase r : Operator))) := by
  have hs := scaled (hh := r.curve) (hg := s.curve) he
  have h1 : star (A s.curve) - A s.curve = p • (star (A r.curve) - A r.curve) := by
    rw [hs,star_sub,star_smul,star_trivial p,star_one,star_sub,star_one]
    module
  rw [phase_diff s,h1,smul_mul_assoc]
  congr 1
  linear_combination star (S s) * phase_mul r

lemma echo_diff :
    A s.curve * (S r - S s) = A s.curve * S r - 1 := by
  rw [mul_sub,inverse]

lemma recover_larger (he : ∀ x, 0 < x → g x = p*h x) :
    A s.curve * (S r - S s) = (1-p) • (S r - 1) := by
  rw [echo_diff,scaled (hh := r.curve) he, sub_mul, one_mul, smul_mul_assoc,
    sub_mul,one_mul,inverse]
  module

lemma recover_smaller (he : ∀ x, 0 < x → g x = p*h x) :
    p • (A r.curve * (S r - S s)) = (1-p) • (S s - 1) := by
  have h1 := inverse s
  rw [scaled (hh := r.curve) he,sub_mul,one_mul,smul_mul_assoc,sub_mul,one_mul] at h1
  rw [mul_sub,inverse]
  linear_combination (norm := module) -h1

/-- Multiplication by the reflected denominator expresses the operator
needed in the orbit estimate in terms of two contractions. -/
lemma phase_sum :
    (1 + (phase r : Operator)) * star (A r.curve) =
      (2 : Operator) - ((curve r.curve : Operator) + star (curve r.curve : Operator)) := by
  rw [add_mul,one_mul,phase_mul,A,star_sub,star_one]
  ring

end Filters

namespace Filters

open Atoms

variable {R z : ℝ → ℝ} {s e u v : ℝ}

def pin (f : Density) (x : ℝ) : Density :=
  ⟨fun y => f.val (x-y),(Density.meas f).comp (measurable_const.sub measurable_id),
    by simpa [sub_eq_add_neg] using ((Density.int f).comp_add_left x).comp_neg,
    (Density.bounded f).choose,fun _ => (Density.bounded f).choose_spec _⟩

lemma pin_mul (f g : Density) (x : ℝ) : pin (f*g) x = star f * pin g x := by
  ext y
  change (f*g).val (x-y) = ∫ t, f.val (-t) * g.val (x-(y-t))
  rw [Density.mul_apply, ← integral_neg_eq_self]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by dsimp only; rw [show x-y- -t = x-(y-t) by ring]

lemma pin_add (f g : Density) (x : ℝ) : pin (f+g) x = pin f x + pin g x := rfl

def points (f : Density) (s a b : ℝ) := a • pin f 0 + b • pin f s

lemma points_val (f : Density) (s a b x : ℝ) :
    (points f s a b).val x = field f.val s a b x := rfl

lemma point_resolve (r : Resolvent h R) (s a b : ℝ) :
    points (echo r) s a b =
      points (curve r.curve) s a b + star (echo r) * points (curve r.curve) s a b := by
  have he x : pin (echo r) x =
      pin (curve r.curve) x + star (echo r) * pin (curve r.curve) x := by
    have he := density_identity r
    rw [mul_comm] at he
    exact (congrArg (fun d => pin d x) he).trans (by rw [pin_add,pin_mul])
  unfold points
  rw [he,he,mul_add,mul_smul_comm,mul_smul_comm,smul_add,smul_add]
  abel

lemma filter_eq (hh : IsCurve h) (f : Density) (x : ℝ) :
    (star (curve hh) * f).val x = future h f.val x := by
  rw [future_translate hh,mul_comm,Density.mul_apply]
  exact integral_congr_ae (ae_of_all _ fun t => by
    change f.val t * h (-(x-t)) = h (t-x) * f.val t
    rw [neg_sub,mul_comm])

namespace Ray

variable (r : Resolvent h R) (w : Solution h z s e u v)

def response (w : Solution h z s e u v) : Density := Density.ofBox w.resp.box w.resp.int

def force (hh : IsCurve h) (w : Solution h z s e u v) : Density :=
  points (curve hh) s w.a w.b + star (curve hh) * response w

def residual (hh : IsCurve h) (w : Solution h z s e u v) : Density :=
  response w - force hh w

lemma force_val (hh : IsCurve h) (x : ℝ) :
    (force hh w).val x = field h s w.a w.b x + future h w.v x := by
  change field h s w.a w.b x + (star (curve hh) * response w).val x = _
  rw [filter_eq]; rfl

lemma force_nn (hh : IsCurve h) (x : ℝ) : 0 ≤ (force hh w).val x := by
  rw [force_val]
  exact add_nonneg ((field_source hh s w.first w.second).nn x)
    (future_nn hh w.resp.box.nn x)

def remainder (b : ℝ) := b - 1 + Real.exp (-b)

lemma residual_val (hh : IsCurve h) (x : ℝ) :
    (residual hh w).val x = (1-z x) * Real.exp (-(force hh w).val x) -
      remainder ((force hh w).val x) := by
  change w.v x - (force hh w).val x = _
  rw [w.resp.eqn x,force_val,remainder]
  ring

lemma force_late (hh : IsCurve h) (hs : 0 ≤ s) :
    w.b = PastMap.amplitude e (v * Real.exp (-(force hh w).val s)) := by
  simpa only [force_val,field,hh.2.2.1 (0-s) (sub_nonpos.mpr hs),
      sub_self,hh.2.2.1 0 le_rfl,mul_zero,zero_add] using w.late

lemma force_early (hh : IsCurve h) :
    w.a = PastMap.amplitude e (u * Real.exp (-(force hh w).val 0)) := by
  rw [force_val,field,sub_self,hh.2.2.1 0 le_rfl,mul_zero,zero_add,sub_zero,
    mul_comm w.b]
  exact w.early

lemma resolved :
    force r.curve w = points (echo r) s w.a w.b + star (echo r) * residual r.curve w := by
  let f := star (curve r.curve)
  let g := star (echo r)
  have he : g = f + g*f := by
    have he := congrArg star (density_identity r)
    rw [star_add,star_mul] at he
    exact he
  rw [point_resolve,residual,force,mul_sub,mul_add,← mul_assoc (star (echo r)) (star (curve r.curve))]
  have he' : star (echo r) * response w =
      star (curve r.curve) * response w +
      star (echo r) * star (curve r.curve) * response w := by
    rw [← add_mul]
    exact congrArg (· * response w) he
  rw [he']
  abel

lemma resolved_response :
    response w = points (echo r) s w.a w.b +
      (residual r.curve w + star (echo r) * residual r.curve w) := by
  rw [add_left_comm,← resolved,residual]
  abel

end Ray

end Filters

namespace Filters

variable [IsProbabilityMeasure P]

def smooth (B : Ω → ℝ → ℝ) (f : Density) (ω : Ω) (x : ℝ) :=
  pairing B (pin f x).val ω

def action (B : Ω → ℝ → ℝ) (F : Operator) (ω : Ω) (x : ℝ) :=
  F.toProd.1 * B ω x + smooth B F.toProd.2 ω x

def magnitude (f : Density) : Density :=
  ⟨fun x => |f.val x|,(Density.meas f).abs,(Density.int f).abs,
    (Density.bounded f).choose,fun x => by rw [abs_abs]; exact (Density.bounded f).choose_spec x⟩

lemma adjoint_formula (f g : Density) (x : ℝ) :
    (star f * g).val x = ∫ y, f.val (y-x) * g.val y := by
  rw [mul_comm,Density.mul_apply]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    change g.val t * f.val (-(x-t)) = _
    rw [neg_sub,mul_comm]

omit [IsProbabilityMeasure P] in
lemma smooth_meas (hB : IsStationaryBackground P B) (f : Density) :
    Measurable (Function.uncurry (smooth B f)) := by
  have h : Measurable (fun p : (Ω × ℝ) × ℝ => B p.1.1 p.2 * f.val (p.1.2 - p.2)) :=
    (hB.1.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      ((Density.meas f).comp ((measurable_snd.comp measurable_fst).sub measurable_snd))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

lemma joint (hB : IsStationaryBackground P B) (f g : Density) :
    ∀ᵐ ω ∂P, Integrable (fun p : ℝ × ℝ =>
      B ω p.1 * f.val (p.2 - p.1) * g.val p.2) (volume.prod volume) := by
  let k := star (magnitude f) * magnitude g
  filter_upwards [pair_ae hB (Density.meas k) (Density.int k)] with ω hω
  have hm : Measurable (fun p : ℝ × ℝ => B ω p.1 * f.val (p.2 - p.1) * g.val p.2) :=
    ((hB.1.comp (measurable_const.prodMk measurable_fst)).mul
      ((Density.meas f).comp (measurable_snd.sub measurable_fst))).mul
      ((Density.meas g).comp measurable_snd)
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · refine ae_of_all _ fun x => ?_
    have hi := (Density.existsAt g (star f) x).integrable.const_mul (B ω x)
    apply hi.congr
    apply ae_of_all
    intro y
    change B ω x * (g.val y * f.val (-(x-y))) = B ω x * f.val (y-x) * g.val y
    rw [neg_sub]; ring
  · apply hω.congr
    refine ae_of_all _ fun x => ?_
    change B ω x * (star (magnitude f) * magnitude g).val x =
      ∫ y, ‖B ω x * f.val (y-x) * g.val y‖
    rw [adjoint_formula,← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      change B ω x * (|f.val (y-x)| * |g.val y|) = _
      simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hB.2.1 _ _),mul_assoc]

lemma adjoint (hB : IsStationaryBackground P B) (f g : Density) :
    ∀ᵐ ω ∂P, Integrable (fun x => smooth B f ω x * g.val x) volume ∧
      pairing (smooth B f) g.val ω = pairing B (star f * g).val ω := by
  filter_upwards [joint hB f g] with ω hω
  have hi := hω.integral_prod_right
  have he x : smooth B f ω x * g.val x =
      ∫ y, B ω y * f.val (x-y) * g.val x := (integral_mul_const _ _).symm
  constructor
  · simp_rw [he]
    exact hi
  · unfold pairing
    simp_rw [he,adjoint_formula]
    rw [integral_integral_swap (f := fun x y => B ω y * f.val (x-y) * g.val x) hω.swap]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    dsimp only
    rw [← integral_const_mul]
    simp only [mul_assoc]

lemma pair_add (hB : IsStationaryBackground P B) (f g : Density) :
    ∀ᵐ ω ∂P, pairing B (f+g).val ω = pairing B f.val ω + pairing B g.val ω := by
  filter_upwards [pair_ae hB (Density.meas f) (Density.int f),
    pair_ae hB (Density.meas g) (Density.int g)] with ω hf hg
  unfold pairing
  rw [← integral_add hf hg]
  apply integral_congr_ae
  exact ae_of_all _ fun x => mul_add _ _ _

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
lemma pair_scale (B : Ω → ℝ → ℝ) (f : Density) (c : ℝ) (ω : Ω) :
    pairing B (c • f).val ω = c * pairing B f.val ω := by
  unfold pairing
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => mul_left_comm _ _ _

lemma action_dual (hB : IsStationaryBackground P B) (F : Operator) (g : Density) :
    ∀ᵐ ω ∂P, Integrable (fun x => action B F ω x * g.val x) volume ∧
      pairing (action B F) g.val ω =
        pairing B (F.toProd.1 • g + star F.toProd.2 * g).val ω := by
  filter_upwards [adjoint hB F.toProd.2 g,pair_ae hB (Density.meas g) (Density.int g),
    pair_add hB (F.toProd.1 • g) (star F.toProd.2 * g)] with ω hω hi he
  have h x : action B F ω x * g.val x =
      F.toProd.1 * (B ω x * g.val x) + smooth B F.toProd.2 ω x * g.val x := by
    rw [action,add_mul,mul_assoc]
  constructor
  · simp_rw [h]
    exact (hi.const_mul _).add hω.1
  · rw [he,pair_scale,← hω.2]
    unfold pairing
    simp_rw [h]
    rw [integral_add (hi.const_mul _) hω.1,integral_const_mul]

variable {R z : ℝ → ℝ} {s e u v : ℝ}

def intensity (r : Resolvent h R) (B : Ω → ℝ → ℝ) (ω : Ω) (x : ℝ) :=
  B ω x + smooth B (echo r) ω x

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
lemma intensity_eq (r : Resolvent h R) (B : Ω → ℝ → ℝ) :
    intensity r B = action B (S r) := by
  funext ω x
  simp [action,S,intensity]

lemma Ray.exponent (hB : IsStationaryBackground P B)
    (r : Resolvent h R) (w : Atoms.Solution h z s e u v) :
    ∀ᵐ ω ∂P, B ω 0 * w.a + B ω s * w.b + pairing B w.v ω =
      intensity r B ω 0 * w.a + intensity r B ω s * w.b +
      pairing (intensity r B) (residual r.curve w).val ω := by
  let f := echo r
  let g := residual r.curve w
  filter_upwards [pair_add hB (w.a • pin f 0) (w.b • pin f s),
    pair_add hB (points f s w.a w.b) (g + star f * g),
    action_dual hB (S r) g] with ω h1 h2 h3
  have h4 : pairing (intensity r B) g.val ω = pairing B (g + star f * g).val ω := by
    rw [intensity_eq,h3.2]
    simp [S,f]
  change _ + pairing B (response w).val ω = _ + pairing (intensity r B) g.val ω
  rw [resolved_response r w, h4]
  change _ + pairing B (points f s w.a w.b + (g + star f * g)).val ω = _
  rw [h2, points, h1, pair_scale,pair_scale]
  unfold intensity smooth f
  ring

end Filters


namespace Filters

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']
variable {X : Ω → ℝ} {X' : Ω' → ℝ}

lemma project (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (he : SameBackground P B P' B') (f : Density) :
    (∫ ω, Complex.exp ((pairing B f.val ω : ℂ) * Complex.I) ∂P) =
    ∫ ω, Complex.exp ((pairing B' f.val ω : ℂ) * Complex.I) ∂P' := by
  have hz : IsCurve (fun _ => 0) :=
    ⟨measurable_const,fun _ => le_rfl,fun _ _ => rfl,⟨0,fun _ => le_rfl⟩,
      continuousOn_const,integrable_zero _ _ _,by simp [area]⟩
  have hl : SameTiming P B (fun _ => 0) P' B' (fun _ => 0) := by
    intro z ht F G hf hg
    have hu := family_well_defined hz ht
    rw [hu.1.unique hf hg]
    exact Steps.same_cap hB hB' he (PastMap.Source.bound (Box.compl
      (show Box 1 G from ⟨hg.1,fun x => (hg.2.1 x).1,fun x => (hg.2.1 x).2⟩)) (hu.2 G hg))
  obtain ⟨M,hM⟩ := Density.bounded f
  exact hl.projection hB hB' hz (Density.meas f) (Density.int f)
    (K := M) ⟨(Density.meas f).abs,fun _ => abs_nonneg _,hM⟩

/-- Two observables admitting the same approximating sequence of deterministic
tests. This includes rate evaluations at regular times. -/
structure Common (P : Measure Ω) (B : Ω → ℝ → ℝ) (P' : Measure Ω') (B' : Ω' → ℝ → ℝ)
    (X : Ω → ℝ) (X' : Ω' → ℝ) : Prop where
  left : Measurable X
  right : Measurable X'
  approx : ∃ f : ℕ → Density,
    (∀ᵐ ω ∂P, Tendsto (fun i => pairing B (f i).val ω) atTop (𝓝 (X ω))) ∧
    (∀ᵐ ω ∂P', Tendsto (fun i => pairing B' (f i).val ω) atTop (𝓝 (X' ω)))

namespace Common
variable {Y : Ω → ℝ} {Y' : Ω' → ℝ}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure P'] in
lemma test (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (f : Density) : Common P B P' B' (pairing B f.val) (pairing B' f.val) :=
  ⟨pair_meas hB (Density.meas f), pair_meas hB' (Density.meas f),fun _ => f,
    ae_of_all _ fun _ => tendsto_const_nhds,ae_of_all _ fun _ => tendsto_const_nhds⟩

lemma add (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (hx : Common P B P' B' X X') (hy : Common P B P' B' Y Y') :
    Common P B P' B' (fun ω => X ω + Y ω) (fun ω => X' ω + Y' ω) := by
  obtain ⟨f,hf,hf'⟩ := hx.approx
  obtain ⟨g,hg,hg'⟩ := hy.approx
  refine ⟨hx.left.add hy.left,hx.right.add hy.right,fun n => f n + g n,?_,?_⟩
  · filter_upwards [hf,hg,ae_all_iff.mpr fun n => pair_add hB (f n) (g n)] with ω h1 h2 hw
    exact (h1.add h2).congr fun n => (hw n).symm
  · filter_upwards [hf',hg',ae_all_iff.mpr fun n => pair_add hB' (f n) (g n)] with ω h1 h2 hw
    exact (h1.add h2).congr fun n => (hw n).symm

omit [IsProbabilityMeasure P] [IsProbabilityMeasure P'] in
lemma scale (hx : Common P B P' B' X X') (c : ℝ) :
    Common P B P' B' (fun ω => c * X ω) (fun ω => c * X' ω) := by
  obtain ⟨f,hf,hf'⟩ := hx.approx
  refine ⟨measurable_const.mul hx.left,measurable_const.mul hx.right,fun n => c • f n,?_,?_⟩
  · exact hf.mono fun ω h => (h.const_mul c).congr fun n => (pair_scale B (f n) c ω).symm
  · exact hf'.mono fun ω h => (h.const_mul c).congr fun n => (pair_scale B' (f n) c ω).symm

lemma rate (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    {x : ℝ} (hx : RateTime P B x) (hx' : RateTime P' B' x) :
    Common P B P' B' (fun ω => B ω x) (fun ω => B' ω x) := by
  let f n := Density.ofBox (segment_box x (x+Signed.width n)) (segment_int _ _)
  have hd n : 0 < Signed.width n := by unfold Signed.width; positivity
  refine ⟨rate_meas hB _,rate_meas hB' _,fun n => (Signed.width n)⁻¹ • f n,?_,?_⟩
  · filter_upwards [hx,local_paths hB] with ω hω hi
    apply (mass_limit hi hω hd).congr
    intro n
    rw [pair_scale,← pairing_segment,mul_comm]; rfl
  · filter_upwards [hx',local_paths hB'] with ω hω hi
    apply (mass_limit hi hω hd).congr
    intro n
    rw [pair_scale,← pairing_segment,mul_comm]; rfl

lemma filtered (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    {x : ℝ} (hx : RateTime P B x) (hx' : RateTime P' B' x) (F : Operator) :
    Common P B P' B' (fun ω => action B F ω x) (fun ω => action B' F ω x) :=
  add hB hB' ((rate hB hB' hx hx').scale F.toProd.1)
    (test hB hB' (pin F.toProd.2 x))

lemma char_limit (hB : IsStationaryBackground P B) (f : ℕ → Density)
    (hl : ∀ᵐ ω ∂P, Tendsto (fun i => pairing B (f i).val ω) atTop (𝓝 (X ω))) :
    Tendsto (fun n => ∫ ω, Complex.exp ((pairing B (f n).val ω : ℂ) * Complex.I) ∂P)
      atTop (𝓝 (∫ ω, Complex.exp ((X ω : ℂ) * Complex.I) ∂P)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => 1) _ (integrable_const _)
  · intro n
    exact ae_of_all _ fun ω => by simp [Complex.norm_exp]
  · filter_upwards [hl] with ω hω
    exact (hω.ofReal.mul_const _).cexp
  · intro n
    exact (Complex.continuous_exp.measurable.comp
      ((Complex.measurable_ofReal.comp (pair_meas hB (Density.meas (f n)))).mul
        measurable_const)).aestronglyMeasurable

lemma char (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (he : SameBackground P B P' B') (hx : Common P B P' B' X X') :
    (∫ ω, Complex.exp ((X ω : ℂ) * Complex.I) ∂P) =
    ∫ ω, Complex.exp ((X' ω : ℂ) * Complex.I) ∂P' := by
  obtain ⟨f,h1,h2⟩ := hx.approx
  exact tendsto_nhds_unique ((char_limit hB f h1).congr
    fun n => project hB hB' he (f n)) (char_limit hB' f h2)

lemma law {k : ℕ} {Y : Ω → Fin k → ℝ} {Y' : Ω' → Fin k → ℝ}
    (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (he : SameBackground P B P' B')
    (hY : ∀ i, Common P B P' B' (fun ω => Y ω i) (fun ω => Y' ω i)) :
    P.map Y = P'.map Y' := by
  have hm : Measurable Y := Measurable.of_eval fun i => (hY i).left
  have hm' : Measurable Y' := Measurable.of_eval fun i => (hY i).right
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_apply,charFunDual_apply,integral_map hm.aemeasurable (by fun_prop),
    integral_map hm'.aemeasurable (by fun_prop)]
  let A (i : Fin k) := L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin k => ℝ) i)
  let c := fun i => A i 1
  have hlin (v : Fin k → ℝ) : L v = ∑ i, c i * v i := by
    rw [← ContinuousLinearMap.sum_comp_single ℝ (fun _ : Fin k => ℝ) L v]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ha := (A i).map_smul (v i) (1 : ℝ)
    simp only [smul_eq_mul,mul_one] at ha
    exact ha.trans (mul_comm _ _)
  have hsum (s : Finset (Fin k)) : Common P B P' B' (fun ω => ∑ i ∈ s, c i * Y ω i)
      (fun ω => ∑ i ∈ s, c i * Y' ω i) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      simpa only [show pairing B (0 : Density).val = (fun _ => 0) by ext; simp [pairing],
        show pairing B' (0 : Density).val = (fun _ => 0) by ext; simp [pairing]] using test hB hB' 0
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact add hB hB' ((hY i).scale (c i)) ih
  simp_rw [hlin]
  exact char hB hB' he (hsum Finset.univ)

end Common

end Filters

namespace Filters

variable {R : ℝ → ℝ}

omit [MeasurableSpace Ω] in
lemma translate_action (B : Ω → ℝ → ℝ) (a : ℝ) (F : Operator) (ω : Ω) (x : ℝ) :
    action (translate B a) F ω x = action B F ω (x+a) := by
  unfold action smooth pairing QuakeTiming.translate
  congr 1
  rw [← integral_add_right_eq_self (fun y => B ω y * (pin F.toProd.2 (x+a)).val y) a]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    change B ω (y+a) * F.toProd.2.val (x-y) = B ω (y+a) * F.toProd.2.val (x+a-(y+a))
    rw [add_sub_add_right_eq_sub]

omit [MeasurableSpace Ω] in
lemma reverse_action (B : Ω → ℝ → ℝ) (F : Operator) (ω : Ω) (x : ℝ) :
    action (reversed B) F ω x = action B (star F) ω (-x) := by
  unfold action smooth pairing reversed flipTime
  rw [Unitization.fst_star,Unitization.snd_star,star_trivial F.toProd.1]
  congr 1
  rw [← integral_neg_eq_self (fun y => B ω y * (pin (star F.toProd.2) (-x)).val y)]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    change B ω (-y) * F.toProd.2.val (x-y) = B ω (-y) * F.toProd.2.val (-(-x- -y))
    rw [show -(-x- -y) = x-y by ring]

def inc (B : Ω → ℝ → ℝ) (r : Resolvent h R) (F : Operator) (t x : ℝ) (ω : Ω) :=
  action B (F * S r) ω (x+t) - action B (F * S r) ω x

def back (B : Ω → ℝ → ℝ) (t : ℝ) := translate (reversed B) (-t)

lemma star_filter (r : Resolvent h R) (F : Operator) :
    star (F * S r) = ((phase r : Operator) * star F) * S r := by
  rw [star_mul,phase_form]
  linear_combination -(star (S r) * star F) * inverse r

omit [MeasurableSpace Ω] in
lemma inc_back (B : Ω → ℝ → ℝ) (r : Resolvent h R) (F : Operator) (t x : ℝ) (ω : Ω) :
    inc (back B t) r F t x ω =
      -inc B r ((phase r : Operator) * star F) t (-x) ω := by
  unfold back inc
  rw [translate_action,translate_action,reverse_action,reverse_action,star_filter,
    add_neg_cancel_right,neg_add,neg_neg,neg_sub]

omit [MeasurableSpace Ω] in
lemma inc_shift (B : Ω → ℝ → ℝ) (r : Resolvent h R) (F : Operator) (t x a : ℝ) (ω : Ω) :
    inc (translate B a) r F t x ω = inc B r F t (x+a) ω := by
  rw [inc,inc,translate_action,translate_action,add_right_comm x]

def Ready (P : Measure Ω) (B : Ω → ℝ → ℝ) (F : Operator) (t x : ℝ) :=
  F.toProd.1 = 0 ∨ (RateTime P B x ∧ RateTime P B (x+t))

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma Common.inc {t x : ℝ} (r : Resolvent h R) (F : Operator)
    (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (hf : Ready P B F t x) (hf' : Ready P' B' F t x) :
    Common P B P' B' (inc B r F t x) (inc B' r F t x) := by
  have hc (y) (hy : y = x ∨ y = x+t) :
      Common P B P' B' (fun ω => action B (F*S r) ω y) (fun ω => action B' (F*S r) ω y) := by
    by_cases h : F.toProd.1 = 0
    · simpa only [action,Unitization.fst_mul,h,zero_mul,zero_add,smooth] using
        Common.test hB hB' (pin (F*S r).toProd.2 y)
    have hr := hf.resolve_left h
    have hs := hf'.resolve_left h
    rcases hy with rfl|rfl
    · exact Common.filtered hB hB' hr.1 hs.1 _
    · exact Common.filtered hB hB' hr.2 hs.2 _
  unfold Filters.inc
  simpa only [neg_one_mul,sub_eq_add_neg] using
    Common.add hB hB' (hc (x+t) (.inr rfl)) ((hc x (.inl rfl)).scale (-1))

lemma filter_reflection {k : ℕ} (hB : IsBackground P B)
    (r : Resolvent h R) (F : Fin k → Operator) (t : ℝ) (x : Fin k → ℝ)
    (hf : ∀ i, Ready P B (F i) t (x i))
    (hg : ∀ i, Ready P (back B t) (F i) t (x i)) :
    P.map (fun ω i => inc B r (F i) t (x i) ω) =
      P.map (fun ω i => -inc B r ((phase r : Operator) * star (F i)) t (-x i) ω) := by
  have hr := hB.reversed.translate_by (-t)
  have he : SameBackground P B P (back B t) := by
    intro n l u
    rw [back,translate_law hB.reversed,hB.mirror]
  simp_rw [← inc_back]
  exact Common.law hB.1 hr he fun i => Common.inc r (F i) hB.1 hr (hf i) (hg i)

lemma filter_stationary {k : ℕ} (hB : IsStationaryBackground P B)
    (r : Resolvent h R) (F : Fin k → Operator) (t a : ℝ) (x : Fin k → ℝ)
    (hf : ∀ i, Ready P B (F i) t (x i))
    (hg : ∀ i, Ready P (translate B a) (F i) t (x i)) :
    P.map (fun ω i => inc B r (F i) t (x i) ω) =
      P.map (fun ω i => inc B r (F i) t (x i+a) ω) := by
  have he : SameBackground P B P (translate B a) := fun n l u =>
    (translate_law hB a n l u).symm
  simp_rw [← inc_shift]
  exact Common.law hB (hB.translate_by a) he fun i =>
    Common.inc r (F i) hB (hB.translate_by a) (hf i) (hg i)

end Filters

namespace Filters.Ray
open Asymptotics PastMap Atoms

lemma rem_bound {x : ℝ} (hx : 0 ≤ x) : remainder x ∈ Set.Icc 0 (x^2) := by
  have h := Real.add_one_le_exp (-x)
  have h' := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h'
  unfold remainder
  constructor <;> nlinarith

variable {t a b : ℕ → ℝ} {e u v s : ℝ}

lemma small (hp : ∀ n, 0 < t n) (ht : Tendsto t atTop (𝓝 0))
    (ha : Tendsto (fun n => a n / t n) atTop (𝓝 u)) : Tendsto a atTop (𝓝 0) := by
  simpa only [div_mul_cancel₀ _ (hp _).ne',mul_zero] using ha.mul ht

lemma rem_limit (hp : ∀ n, 0 < t n) (ht : Tendsto t atTop (𝓝 0))
    (ha : Tendsto (fun n => a n / t n) atTop (𝓝 u)) :
    Tendsto (fun n => remainder (a n) / t n ^ 2) atTop (𝓝 (u^2/2)) := by
  have ho : a =O[atTop] t := isBigO_of_div_tendsto_nhds
    (Eventually.of_forall fun n h => ((hp n).ne' h).elim) u ha
  have h := (((Real.exp_sub_sum_range_succ_isLittleO_pow 2).comp_tendsto
    (show Tendsto (fun n => -a n) atTop (𝓝 0) by simpa using (small hp ht ha).neg)).trans_isBigO
    (ho.neg_left.pow 2)).tendsto_div_nhds_zero
  rw [← zero_add (u^2/2)]
  apply (h.add ((ha.pow 2).div_const 2)).congr
  intro n
  norm_num [Finset.sum_range_succ,Nat.factorial,remainder]
  ring

lemma divided (hp : ∀ n, 0 < t n) (ht : Tendsto t atTop (𝓝 0))
    (ha : Tendsto (fun n => (a n - t n * u) / t n ^ 2) atTop (𝓝 v)) :
    Tendsto (fun n => a n / t n) atTop (𝓝 u) := by
  have h := (ha.mul ht).add_const u
  rw [mul_zero, zero_add] at h
  apply h.congr
  intro n
  have := hp n
  field_simp
  ring

lemma amp_first (he : 0 < e) (hu : 0 ≤ u)
    (hp : ∀ n, 0 < t n) (ht : Tendsto t atTop (𝓝 0))
    (hb : ∀ n, 0 ≤ b n) (hb' : Tendsto b atTop (𝓝 0))
    (ha : ∀ n, a n = amplitude e (t n * u * Real.exp (-b n))) :
    Tendsto (fun n => a n / t n) atTop (𝓝 u) := by
  have hle n : 0 ≤ a n ∧ a n ≤ t n * u := by
    have := hp n
    rw [ha]
    exact ⟨amplitude_nonneg he (by positivity), (amplitude_le he (by positivity)).trans
      (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hb n))))⟩
  have hf : Tendsto (fun n => e * a n) atTop (𝓝 0) := by
    have hh := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n => t n * u) atTop (𝓝 0) by simpa using ht.mul_const u)
      (f := a) (fun n => (hle n).1) (fun n => (hle n).2)
    simpa using hh.const_mul e
  have ho : (fun n => e * a n) =O[atTop] t :=
    isBigO_of_le' (c := e*u) _ fun n => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hp n),
        abs_of_nonneg (mul_nonneg he.le (hle n).1),mul_assoc,mul_comm u]
      exact mul_le_mul_of_nonneg_left (hle n).2 he.le
  have h := (((Real.exp_sub_sum_range_succ_isLittleO_pow 1).comp_tendsto hf).trans_isBigO
    (by simp only [pow_one,Function.comp_def]; exact ho)).tendsto_div_nhds_zero
  have h' := (((Real.continuous_exp.continuousAt.tendsto.comp hb'.neg).const_mul u).sub (h.div_const e))
  simp only [neg_zero,Real.exp_zero,mul_one,zero_div,sub_zero] at h'
  apply h'.congr
  intro n
  have := hp n
  have hi := inv_amp he (show 0 ≤ t n * u * Real.exp (-b n) by positivity)
  rw [← ha n,invAmp,div_eq_iff he.ne'] at hi
  norm_num [Finset.sum_range_succ] 
  field_simp
  linarith

lemma amp_second (he : 0 < e) (hu : 0 ≤ u)
    (hp : ∀ n, 0 < t n) (ht : Tendsto t atTop (𝓝 0))
    (hb : ∀ n, 0 ≤ b n) (hb' : Tendsto (fun n => b n / t n) atTop (𝓝 v))
    (ha : ∀ n, a n = amplitude e (t n * u * Real.exp (-b n))) :
    Tendsto (fun n => (a n - t n * u) / t n ^ 2) atTop (𝓝 (-u*v - e*u^2/2)) := by
  have h1 := amp_first he hu hp ht hb (small hp ht hb') ha
  have h2 : Tendsto (fun n => -e * a n / t n) atTop (𝓝 (-e*u)) := by
    simpa only [← mul_div_assoc] using h1.const_mul (-e)
  have h3 := rem_limit hp ht (a := fun n => -e * a n) h2
  have h4 := (((rem_limit hp ht hb').mul ht).sub hb').const_mul u
  have h5 := h4.sub (h3.div_const e)
  rw [show u*(v^2/2*0 - v) - (-e*u)^2/2/e = -u*v - e*u^2/2 by field_simp; ring] at h5
  apply h5.congr
  intro n
  have := hp n
  have hi := inv_amp he (show 0 ≤ t n * u * Real.exp (-b n) by positivity)
  rw [← ha n,invAmp,div_eq_iff he.ne'] at hi
  simp only [remainder,neg_mul,neg_neg]
  field_simp
  linarith

lemma rem_dominated {F : ℕ → Ω → ℝ} {M : Ω → ℝ}
    (hp : ∀ n, 0 < t n) (ht : Tendsto t atTop (𝓝 0))
    (hf : ∀ n, Measurable (F n)) (hi : Integrable (fun ω => M ω ^ 2) P)
    (hb : ∀ n, ∀ᵐ ω ∂P, F n ω ∈ Set.Icc 0 (t n * M ω))
    (hl : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω / t n) atTop (𝓝 (M ω))) :
    Tendsto (fun n => (∫ ω, remainder (F n ω) ∂P) / t n ^ 2) atTop
      (𝓝 ((∫ ω, M ω ^ 2 ∂P) / 2)) := by
  simp_rw [← integral_div]
  refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) hi (fun n => ?_) ?_
  · unfold remainder
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  · filter_upwards [hb n] with ω hω
    have hr := rem_bound hω.1
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg hr.1 (sq_nonneg _)),
      div_le_iff₀ (pow_pos (hp n) _),mul_comm (M ω ^ 2),← mul_pow]
    exact hr.2.trans (pow_le_pow_left₀ hω.1 hω.2 _)
  · filter_upwards [hl] with ω hω
    exact rem_limit hp ht hω

variable {R : ℝ → ℝ}

lemma mass_bound (he : 0 < e) (hu : 0 ≤ u) {x : ℝ} (hx : 0 ≤ x) :
    amplitude e (u * Real.exp (-x)) ≤ u :=
  (amplitude_le he (by positivity)).trans
    (mul_le_of_le_one_right hu (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)))

lemma caps (r : Resolvent h R) (hs : 0 ≤ s) (he : 0 < e) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (w : Solution h (fun _ => 1) s e u v) :
    w.a ≤ u ∧ w.b ≤ v ∧ ∀ x, (force r.curve w).val x ≤ field R s u v x := by
  have ha := (force_early w r.curve).trans_le (mass_bound he hu (force_nn w r.curve _))
  have hb := (force_late w r.curve hs).trans_le (mass_bound he hv (force_nn w r.curve _))
  refine ⟨ha,hb,fun x => ?_⟩
  rw [resolved r w]
  change field R s w.a w.b x + (star (echo r) * residual r.curve w).val x ≤ _
  apply add_le_of_le_of_nonpos
  · exact add_le_add (mul_le_mul_of_nonneg_right ha (r.nn _))
      (mul_le_mul_of_nonneg_right hb (r.nn _))
  rw [adjoint_formula]
  apply integral_nonpos
  intro y
  dsimp only
  rw [residual_val]
  simp only [sub_self,zero_mul,zero_sub]
  exact mul_nonpos_of_nonneg_of_nonpos (r.nn _) (neg_nonpos.mpr (rem_bound (force_nn w r.curve _)).1)

abbrev Path (h : ℝ → ℝ) (s e u v : ℝ) (t : ℕ → ℝ) :=
  ∀ n, Solution h (fun _ => 1) s e (t n * u) (t n * v)

lemma field_scale (R : ℝ → ℝ) (s u v t x : ℝ) :
    field R s (t*u) (t*v) x = t * field R s u v x := by unfold field; ring

lemma force_small (r : Resolvent h R) (hs : 0 ≤ s) (he : 0 < e) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : ∀ n, 0 < t n) (ht : Tendsto t atTop (𝓝 0)) (w : Path h s e u v t) (x : ℝ) :
    Tendsto (fun n => (force r.curve (w n)).val x) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n => t n * field R s u v x) atTop (𝓝 0) by simpa using ht.mul_const _)
  · exact fun n => force_nn (w n) r.curve _
  · intro n
    dsimp only
    rw [← field_scale]
    exact (caps r hs he (mul_nonneg (hp n).le hu) (mul_nonneg (hp n).le hv) (w n)).2.2 x

lemma force_slope (r : Resolvent h R) (hs : 0 ≤ s) (he : 0 < e) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : ∀ n, 0 < t n) (ht : Tendsto t atTop (𝓝 0)) (w : Path h s e u v t) (x : ℝ) :
    Tendsto (fun n => (force r.curve (w n)).val x / t n) atTop (𝓝 (field R s u v x)) := by
  have h1 := force_small r hs he hu hv hp ht w
  have ha := amp_first he hu hp ht (fun n => force_nn (w n) r.curve 0)
    (h1 0) (a := fun n => (w n).a) (fun n => force_early (w n) r.curve)
  have hb := amp_first he hv hp ht (fun n => force_nn (w n) r.curve s)
    (h1 s) (a := fun n => (w n).b) (fun n => force_late (w n) r.curve hs)
  let f := points (echo r) s u v
  have ho : Tendsto (fun n => (star (echo r) * residual r.curve (w n)).val x / t n)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => t n * ((star (echo r) * f).val x * (Density.bounded f).choose))
    · intro n
      have hn := hp n
      rw [Real.norm_eq_abs,abs_div,abs_of_pos hn,div_le_iff₀ hn,adjoint_formula,adjoint_formula,
        ← integral_mul_const,← integral_const_mul,← integral_mul_const]
      apply abs_integral_le_integral_abs.trans
      have hi : Integrable (fun y => R (y-x) * f.val y) volume := by
        exact ((Density.int f).bdd_mul (c := r.box.choose)
          (r.meas.comp (measurable_id.sub measurable_const)).aestronglyMeasurable
          (ae_of_all _ fun y => by rw [Real.norm_eq_abs,abs_of_nonneg (r.nn _)]; exact r.box.choose_spec.ub _))
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
        (((hi.mul_const _).const_mul _).mul_const _) (ae_of_all _ fun y => ?_)
      have hf : 0 ≤ f.val y :=
        add_nonneg (mul_nonneg hu (r.nn _)) (mul_nonneg hv (r.nn _))
      have hk := (le_abs_self _).trans ((Density.bounded f).choose_spec y)
      have hcap := (caps r hs he (mul_nonneg hn.le hu) (mul_nonneg hn.le hv) (w n)).2.2 y
      rw [field_scale] at hcap
      have hr := rem_bound (force_nn (w n) r.curve y)
      dsimp only
      rw [residual_val,sub_self,zero_mul,zero_sub,abs_mul,abs_neg,abs_of_nonneg hr.1,
        abs_of_nonneg (show 0 ≤ (echo r).val (y-x) from r.nn _)]
      have hq : remainder ((force r.curve (w n)).val y) ≤ (t n * f.val y)^2 :=
        hr.2.trans (pow_le_pow_left₀ (force_nn (w n) r.curve y) hcap _)
      apply (mul_le_mul_of_nonneg_left hq (r.nn (y-x))).trans
      rw [sq]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk hn.le) (mul_nonneg hn.le hf))
        (r.nn (y-x))).trans_eq (by ring)
    · simpa using ht.mul_const ((star (echo r) * f).val x * (Density.bounded f).choose)
  have hl := ((ha.mul_const (R (0-x))).add (hb.mul_const (R (s-x)))).add ho
  rw [add_zero] at hl
  apply hl.congr
  intro n
  rw [resolved r (w n)]
  change _ = (field R s (w n).a (w n).b x + _) / t n
  unfold field
  ring

end Filters.Ray

namespace Filters

variable [IsProbabilityMeasure P] {m : ℕ} {R : ℝ → ℝ}

omit [IsProbabilityMeasure P] in
lemma lp_of_power {f : Ω → ℝ} (hm : 0 < m) (hf : Measurable f)
    (hi : Integrable (fun ω => f ω ^ m) P) : MemLp f m P := by
  rw [← integrable_norm_rpow_iff hf.aestronglyMeasurable (by positivity) (by simp)]
  simpa only [ENNReal.toReal_natCast,Real.rpow_natCast,Real.norm_eq_abs,abs_pow] using hi.abs

lemma rate_lp (hB : IsStationaryBackground P B) (hm : 0 < m)
    (hi : ∀ᵐ x : ℝ, Integrable (fun ω => B ω x ^ m) P)
    {x : ℝ} (hx : RateTime P B x) : MemLp (fun ω => B ω x) m P := by
  obtain ⟨y,hy,hj⟩ := ((ae_rate_time hB).and hi).exists
  apply lp_of_power hm (rate_meas hB x)
  have hm' : Measurable (fun x : ℝ => x ^ m) := by fun_prop
  have h := (integrable_map_measure hm'.aestronglyMeasurable
    (rate_meas hB y).aemeasurable).mpr hj
  rw [Transfer.rate_shift hB hy hx] at h
  exact (integrable_map_measure hm'.aestronglyMeasurable (rate_meas hB x).aemeasurable).mp h

lemma test_lp (hB : IsStationaryBackground P B) (hm : 0 < m)
    (hi : ∀ᵐ x : ℝ, Integrable (fun ω => B ω x ^ m) P) (f : Density) :
    MemLp (pairing B f.val) m P := by
  obtain ⟨M,_,hM⟩ := Transfer.uniform_rate hB hi
  let g := magnitude f
  have hg : Box (Density.bounded f).choose g.val :=
    ⟨Density.meas g,fun _ => abs_nonneg _,(Density.bounded f).choose_spec⟩
  obtain ⟨hj,_,hk⟩ := Transfer.pair_power hB hM hg (Density.int g)
  let C := 1 + ∫ x, g.val x
  have hc : 0 < C := add_pos_of_pos_of_nonneg one_pos (integral_nonneg hg.nn)
  apply lp_of_power hm (pair_meas hB (Density.meas f))
  apply (hj.const_mul ((2*C)^m / C)).mono'
    ((pair_meas hB (Density.meas f)).pow_const m).aestronglyMeasurable
  filter_upwards [pair_ae hB hg.meas (Density.int g),hk] with ω hw hw'
  rw [Real.norm_eq_abs,abs_pow]
  apply le_trans _ (Transfer.raised hB hg (Density.int g) hm hc
    (le_add_of_nonneg_left zero_le_one) hw hw')
  apply pow_le_pow_left₀ (abs_nonneg _)
  exact abs_integral_le_integral_abs.trans_eq (integral_congr_ae
    (ae_of_all _ fun y => by dsimp only; rw [abs_mul,abs_of_nonneg (hB.2.1 _ _)]; rfl))

lemma action_lp (hB : IsStationaryBackground P B) (hm : 0 < m)
    (hi : ∀ᵐ x : ℝ, Integrable (fun ω => B ω x ^ m) P)
    {x : ℝ} (hx : RateTime P B x) (F : Operator) :
    MemLp (fun ω => action B F ω x) m P :=
  ((rate_lp hB hm hi hx).const_mul _).add (test_lp hB hm hi (pin F.toProd.2 x))

lemma inc_lp (hB : IsStationaryBackground P B) (hm : 0 < m)
    (hi : ∀ᵐ x : ℝ, Integrable (fun ω => B ω x ^ m) P)
    (r : Resolvent h R) {F : Operator} {t x : ℝ} (hf : Ready P B F t x) :
    MemLp (inc B r F t x) m P := by
  rcases hf with hf|⟨hx,hy⟩
  · unfold inc
    simp only [action,Unitization.fst_mul,hf,zero_mul,zero_add]
    exact (test_lp hB hm hi (pin (F * S r).toProd.2 (x+t))).sub (test_lp hB hm hi (pin (F * S r).toProd.2 x))
  exact (action_lp hB hm hi hy _).sub (action_lp hB hm hi hx _)

omit [IsProbabilityMeasure P] in
lemma intensity_nn (hB : IsStationaryBackground P B) (r : Resolvent h R) (ω : Ω) (x : ℝ) :
    0 ≤ intensity r B ω x :=
  add_nonneg (hB.2.1 _ _) (integral_nonneg fun _ => mul_nonneg (hB.2.1 _ _) (r.nn _))

omit [IsProbabilityMeasure P] in
lemma intensity_meas (hB : IsStationaryBackground P B) (r : Resolvent h R) :
    Measurable (Function.uncurry (intensity r B)) :=
  hB.1.add (smooth_meas hB (echo r))

lemma intensity_lp (hB : IsStationaryBackground P B) (hm : 0 < m)
    (hi : ∀ᵐ x : ℝ, Integrable (fun ω => B ω x ^ m) P)
    {x : ℝ} (hx : RateTime P B x) (r : Resolvent h R) :
    MemLp (fun ω => intensity r B ω x) m P := by
  rw [intensity_eq]
  exact action_lp hB hm hi hx _

lemma Density.lp (f : Density) : MemLp f.val 2 volume := by
  rw [memLp_two_iff_integrable_sq (meas f).aestronglyMeasurable]
  simp_rw [sq]
  exact (int f).mul_bdd (c := (bounded f).choose) (meas f).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact (bounded f).choose_spec x)

end Filters

namespace Filters

variable {R : ℝ → ℝ} {b : ℝ}

structure Mean (P : Measure Ω) (B : Ω → ℝ → ℝ) (X : Ω → ℝ → ℝ) (b : ℝ) : Prop where
  pos : 0 < b
  endpoint : ∀ x, RateTime P B x →
    Integrable (fun ω => X ω x) P ∧ (∫ ω, X ω x ∂P) = b
  test : ∀ f : Density, Integrable (pairing X f.val) P ∧
    (∫ ω, pairing X f.val ω ∂P) = b * ∫ y, f.val y
  paths : ∀ f : Density, ∀ᵐ ω ∂P, Integrable (fun y => X ω y * f.val y) volume

variable [IsProbabilityMeasure P]

lemma mean_of_rate {X : Ω → ℝ → ℝ} (hB : IsStationaryBackground P B)
    (hm : Measurable (Function.uncurry X)) (hn : ∀ ω x, 0 ≤ X ω x)
    (hb : 0 < b) (he : ∀ x, RateTime P B x →
      Integrable (fun ω => X ω x) P ∧ (∫ ω, X ω x ∂P) = b) : Mean P B X b := by
  have hi (f : Density) : Integrable (fun p : Ω × ℝ => X p.1 p.2 * f.val p.2)
      (P.prod volume) := by
    refine (integrable_prod_iff' (hm.mul ((Density.meas f).comp
      measurable_snd)).aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [ae_rate_time hB] with x hx
      exact (he x hx).1.mul_const (f.val x)
    apply ((Density.int f).norm.const_mul b).congr
    filter_upwards [ae_rate_time hB] with x hx
    change b * ‖f.val x‖ = ∫ ω, ‖X ω x * f.val x‖ ∂P
    simp_rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hn _ x),integral_mul_const,(he x hx).2]
  refine ⟨hb,he,fun f => ⟨(hi f).integral_prod_left,?_⟩,fun f => (hi f).prod_right_ae⟩
  unfold pairing
  rw [integral_integral_swap (f := fun ω x => X ω x * f.val x) (hi f),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_rate_time hB] with x hx
  rw [integral_mul_const,(he x hx).2]

lemma background_mean (hB : IsStationaryBackground P B) : ∃ b, Mean P B B b := by
  obtain ⟨b,hb,ha⟩ := hB.2.2.1
  obtain ⟨y,hy,hj,he⟩ := ((ae_rate_time hB).and ha).exists
  refine ⟨b,mean_of_rate hB hB.1 hB.2.1 hb ?_⟩
  intro x hx
  have hf := (rate_meas hB x).aemeasurable (μ := P)
  have hg := (rate_meas hB y).aemeasurable (μ := P)
  have hk := Transfer.rate_shift hB hy hx
  have h := (integrable_map_measure (g := fun z : ℝ => z)
    measurable_id.aestronglyMeasurable hg).mpr hj
  rw [hk] at h
  refine ⟨(integrable_map_measure measurable_id.aestronglyMeasurable hf).mp h,?_⟩
  rw [← integral_map hf (f := fun z : ℝ => z) measurable_id.aestronglyMeasurable,
    ← hk,integral_map hg (f := fun z : ℝ => z) measurable_id.aestronglyMeasurable,he]

lemma intensity_mean (hB : IsStationaryBackground P B) (r : Resolvent h R)
    (hβ : Mean P B B b) : Mean P B (intensity r B) (b/(1-area h)) := by
  have hd := sub_pos.mpr r.curve.subcrit
  refine mean_of_rate hB (intensity_meas hB r) (intensity_nn hB r)
    (div_pos hβ.pos hd) (fun x hx => ?_)
  obtain ⟨hi,he⟩ := hβ.endpoint x hx
  obtain ⟨hj,hf⟩ := hβ.test (pin (echo r) x)
  refine ⟨hi.add hj,?_⟩
  unfold intensity smooth
  rw [integral_add hi hj,he,hf]
  change b + b * (∫ y, R (x-y)) = _
  rw [integral_sub_left_eq_self,r.mass]
  field_simp
  ring

end Filters

namespace Filters.Ray
open Atoms

variable {R : ℝ → ℝ} {s e u v b : ℝ} {t : ℕ → ℝ}

def Z (B : Ω → ℝ → ℝ) (w : Solution h (fun _ => 1) s e u v) (ω : Ω) :=
  B ω 0 * w.a + B ω s * w.b + pairing B w.v ω

def linear (X : Ω → ℝ → ℝ) (s u v : ℝ) (ω : Ω) :=
  X ω 0 * u + X ω s * v

lemma measurable_Z (hB : IsStationaryBackground P B) (w : Solution h (fun _ => 1) s e u v) :
    Measurable (Z B w) :=
  (((rate_meas hB 0).mul measurable_const).add ((rate_meas hB s).mul
    measurable_const)).add (pair_meas hB w.resp.box.meas)

lemma nn_Z (hB : IsStationaryBackground P B) (w : Solution h (fun _ => 1) s e u v) (ω : Ω) :
    0 ≤ Z B w ω :=
  add_nonneg (add_nonneg (mul_nonneg (hB.2.1 _ _) w.first) (mul_nonneg (hB.2.1 _ _) w.second))
    (w.resp.source.pair_nn hB ω)

lemma res_eq (hh : IsCurve h) (w : Solution h (fun _ => 1) s e u v) (x : ℝ) :
    w.v x - (force hh w).val x = -remainder ((force hh w).val x) := by
  change (residual hh w).val x = _
  simpa only [sub_self,zero_mul,zero_sub] using residual_val w hh x

variable [IsProbabilityMeasure P]

lemma exponent_cap (hB : IsStationaryBackground P B) (r : Resolvent h R)
    (hs : 0 ≤ s) (he : 0 < e) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (w : Solution h (fun _ => 1) s e u v) :
    ∀ᵐ ω ∂P, Z B w ω ≤ linear (intensity r B) s u v ω := by
  filter_upwards [exponent hB r w] with ω hω
  rw [Z,hω]
  obtain ⟨ha,hb,_⟩ := caps r hs he hu hv w
  apply add_le_of_le_of_nonpos
  · exact add_le_add (mul_le_mul_of_nonneg_left ha (intensity_nn hB r _ _))
      (mul_le_mul_of_nonneg_left hb (intensity_nn hB r _ _))
  apply integral_nonpos
  intro x
  apply mul_nonpos_of_nonneg_of_nonpos (intensity_nn hB r _ _)
  exact (res_eq r.curve w x).trans_le (neg_nonpos.mpr (rem_bound (force_nn w r.curve x)).1)

lemma exponent_slope (hB : IsStationaryBackground P B) (r : Resolvent h R)
    (hs : 0 ≤ s) (he : 0 < e) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : ∀ n, 0 < t n) (ht : Tendsto t atTop (𝓝 0)) (w : Path h s e u v t) :
    ∀ᵐ ω ∂P, Tendsto (fun n => Z B (w n) ω / t n) atTop
      (𝓝 (linear (intensity r B) s u v ω)) := by
  have h1 := force_small r hs he hu hv hp ht w
  have ha := amp_first he hu hp ht (fun n => force_nn (w n) r.curve 0)
    (h1 0) (a := fun n => (w n).a) (fun n => force_early (w n) r.curve)
  have hb := amp_first he hv hp ht (fun n => force_nn (w n) r.curve s)
    (h1 s) (a := fun n => (w n).b) (fun n => force_late (w n) r.curve hs)
  let f := points (echo r) s u v
  filter_upwards [pair_ae hB (Density.meas f) (Density.int f),
    pair_add hB (u • pin (echo r) 0) (v • pin (echo r) s)] with ω hw heq
  have hl : Tendsto (fun n => pairing B (w n).v ω / t n) atTop (𝓝 (pairing B f.val ω)) := by
    unfold pairing
    simp_rw [← integral_div]
    refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) hw (fun n => ?_) ?_
    · exact (((hB.1.comp (measurable_const.prodMk measurable_id)).mul
        (w n).resp.box.meas).div_const _).aestronglyMeasurable
    · refine ae_of_all _ fun x => ?_
      have hn := hp n
      have hc := (caps r hs he (mul_nonneg hn.le hu) (mul_nonneg hn.le hv) (w n)).2.2 x
      rw [field_scale] at hc
      have hle : (w n).v x ≤ t n * f.val x :=
        (sub_nonpos.mp ((res_eq r.curve (w n) x).trans_le
          (neg_nonpos.mpr (rem_bound (force_nn (w n) r.curve x)).1))).trans hc
      rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg
        (mul_nonneg (hB.2.1 _ _) ((w n).resp.box.nn _)) hn.le),div_le_iff₀ hn,mul_assoc,mul_comm (f.val _)]
      exact mul_le_mul_of_nonneg_left hle (hB.2.1 _ _)
    · refine ae_of_all _ fun x => ?_
      have hh := force_slope r hs he hu hv hp ht w x
      have hh' := hh.sub ((rem_limit hp ht hh).mul ht)
      rw [mul_zero,sub_zero] at hh'
      apply (hh'.const_mul (B ω x)).congr
      intro n
      have := hp n
      rw [show (w n).v x = _ from sub_eq_iff_eq_add.mp (res_eq r.curve (w n) x)]
      field_simp
      ring
  have hl' := ((ha.const_mul (B ω 0)).add (hb.const_mul (B ω s))).add hl
  rw [show B ω 0 * u + B ω s * v + pairing B f.val ω =
      linear (intensity r B) s u v ω by
    unfold f points
    rw [heq,pair_scale,pair_scale]
    unfold linear intensity smooth
    ring] at hl'
  apply hl'.congr
  intro n
  unfold Z
  ring

lemma average_exact (hB : IsStationaryBackground P B) (r : Resolvent h R)
    (hm : Mean P B (intensity r B) b) (h0 : RateTime P B 0) (hs : RateTime P B s)
    (w : Solution h (fun _ => 1) s e u v) :
    w.value P B = 1 - b * (w.a + w.b) +
      b * (∫ x, remainder ((force r.curve w).val x)) + ∫ ω, remainder (Z B w ω) ∂P := by
  let f := residual r.curve w
  obtain ⟨hi,hx⟩ := hm.endpoint 0 h0
  obtain ⟨hj,hy⟩ := hm.endpoint s hs
  obtain ⟨hk,hz⟩ := hm.test f
  have hi' : Integrable (fun ω => intensity r B ω 0 * w.a + intensity r B ω s * w.b) P := (hi.mul_const w.a).add (hj.mul_const w.b)
  have hiZ : Integrable (Z B w) P :=
    (hi'.add hk).congr ((exponent hB r w).mono fun _ h => h.symm)
  have he : Integrable (fun ω => Real.exp (-Z B w ω)) P := by
    apply (integrable_const (μ := P) (1 : ℝ)).mono'
      (Real.measurable_exp.comp (measurable_Z hB w).neg).aestronglyMeasurable
    exact ae_of_all _ fun ω => by
      dsimp only [Function.comp_apply,Pi.neg_apply]
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (nn_Z hB w _))
  have heZ : (∫ ω, Z B w ω ∂P) = b * w.a + b * w.b -
      b * (∫ x, remainder ((force r.curve w).val x)) := by
    unfold Z
    rw [integral_congr_ae (exponent hB r w),integral_add hi' hk,
      integral_add (hi.mul_const _) (hj.mul_const _),integral_mul_const,
      integral_mul_const,hx,hy,hz]
    have hh : f.val = fun x => -remainder ((force r.curve w).val x) :=
      funext fun x => res_eq _ w x
    rw [hh,integral_neg,mul_neg,sub_eq_add_neg]
  change (∫ ω, Real.exp (-Z B w ω) ∂P) = _
  have hr : (∫ ω, remainder (Z B w ω) ∂P) =
      (∫ ω, Z B w ω ∂P) - 1 + ∫ ω, Real.exp (-Z B w ω) ∂P := by
    unfold remainder
    rw [integral_add (f := fun ω => Z B w ω - 1) (hiZ.sub (integrable_const _)) he,
      integral_sub hiZ (integrable_const _),integral_const,probReal_univ,one_smul]
  rw [hr,heZ]
  ring

def quadratic (P : Measure Ω) (X : Ω → ℝ → ℝ) (R : ℝ → ℝ) (s e b u v : ℝ) :=
  b * (u*v*R s + e*(u^2+v^2)/2) +
    b * ((∫ x, field R s u v x ^ 2) / 2) + (∫ ω, linear X s u v ω ^ 2 ∂P) / 2

lemma quadratic_limit (hB : IsStationaryBackground P B) (r : Resolvent h R)
    (hm : Mean P B (intensity r B) b) (h0 : RateTime P B 0) (hs : RateTime P B s)
    (hs' : 0 ≤ s) (he : 0 < e) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : ∀ n, 0 < t n) (ht : Tendsto t atTop (𝓝 0)) (w : Path h s e u v t)
    (hi : MemLp (fun ω => intensity r B ω 0) 2 P)
    (hj : MemLp (fun ω => intensity r B ω s) 2 P) :
    Tendsto (fun n => ((w n).value P B - 1 - t n * (-b * (u+v))) / t n ^ 2) atTop
      (𝓝 (quadratic P (intensity r B) R s e b u v)) := by
  have hf := force_slope r hs' he hu hv hp ht w
  have ha := amp_second he hu hp ht (fun n => force_nn (w n) r.curve 0)
    (hf 0) (a := fun n => (w n).a) (fun n => force_early (w n) r.curve)
  have hb := amp_second he hv hp ht (fun n => force_nn (w n) r.curve s)
    (hf s) (a := fun n => (w n).b) (fun n => force_late (w n) r.curve hs')
  have hi' := Density.lp (points (echo r) s u v)
  have h2 := rem_dominated (P := volume) (M := field R s u v)
    (F := fun n => (force r.curve (w n)).val) hp ht
    (fun n => Density.meas _) ((memLp_two_iff_integrable_sq hi'.aestronglyMeasurable).mp hi')
    (fun n => ae_of_all _ fun x => ⟨force_nn _ _ _,by
      rw [← field_scale]
      exact (caps r hs' he (mul_nonneg (hp n).le hu) (mul_nonneg (hp n).le hv) (w n)).2.2 _⟩)
    (ae_of_all _ hf)
  have hj' : MemLp (linear (intensity r B) s u v) 2 P :=
    (hi.mul_const _).add (hj.mul_const _)
  have h3 := rem_dominated (P := P) (M := linear (intensity r B) s u v)
    (F := fun n => Z B (w n)) hp ht (fun n => measurable_Z hB _)
    ((memLp_two_iff_integrable_sq hj'.aestronglyMeasurable).mp hj') (fun n => by
      filter_upwards [exponent_cap hB r hs' he (mul_nonneg (hp n).le hu)
        (mul_nonneg (hp n).le hv) (w n)] with ω hω
      exact ⟨nn_Z hB _ _,hω.trans_eq (by unfold linear; ring)⟩)
    (exponent_slope hB r hs' he hu hv hp ht w)
  have h1 := (ha.add hb).const_mul (-b)
  rw [show -b * (-u * field R s u v 0 - e*u^2/2 + (-v * field R s u v s - e*v^2/2)) =
    b * (u*v*R s + e*(u^2+v^2)/2) by
      unfold field
      rw [sub_zero,r.off _ le_rfl,sub_zero,r.off _ (sub_nonpos.mpr hs'),sub_self,r.off _ le_rfl]
      ring] at h1
  apply ((h1.add (h2.const_mul b)).add h3).congr
  intro n
  rw [average_exact hB r hm h0 hs]
  ring

end Filters.Ray

namespace Filters.Ray
open Atoms

variable {R Q : ℝ → ℝ} {s e e' b b' u v : ℝ}

structure PairData (P : Measure Ω) (B : Ω → ℝ → ℝ) {h R : ℝ → ℝ}
    (r : Resolvent h R) (e b s : ℝ) : Prop where
  bg : IsStationaryBackground P B
  height : 0 < e
  initial : Tendsto h (𝓝[>] 0) (𝓝 e)
  mean : Mean P B (intensity r B) b
  start : RateTime P B 0
  finish : RateTime P B s
  left : MemLp (fun ω => intensity r B ω 0) 2 P
  right : MemLp (fun ω => intensity r B ω s) 2 P

def pairValue (P : Measure Ω) (X : Ω → ℝ → ℝ) (R : ℝ → ℝ) (s b : ℝ) :=
  (∫ ω, X ω 0 * X ω s ∂P) + b * (R s + ∫ x, R x * R (x+s))

variable {r : Resolvent h R} {q : Resolvent g Q}

lemma polar {X Y : Ω → ℝ} (hx : MemLp X 2 P) (hy : MemLp Y 2 P) :
    (∫ ω, (X ω + Y ω)^2 ∂P) =
      (∫ ω, X ω ^ 2 ∂P) + (∫ ω, Y ω ^ 2 ∂P) + 2*(∫ ω, X ω * Y ω ∂P) := by
  have hi := (memLp_two_iff_integrable_sq hx.aestronglyMeasurable).mp hx
  have hj := (memLp_two_iff_integrable_sq hy.aestronglyMeasurable).mp hy
  have hk : Integrable (fun ω => X ω * Y ω) P := hx.integrable_mul hy
  rw [← integral_const_mul,← integral_add hi hj,
    ← integral_add (f := fun x => X x ^ 2 + Y x ^ 2) (hi.add hj) (hk.const_mul _)]
  exact integral_congr_ae (ae_of_all _ fun ω => by dsimp only; ring)

lemma mixed (d : PairData P B r e b s) :
    quadratic P (intensity r B) R s e b 1 1 -
      quadratic P (intensity r B) R s e b 1 0 -
      quadratic P (intensity r B) R s e b 0 1 = pairValue P (intensity r B) R s b := by
  have hp := polar (X := fun x => R (0-x)) (Y := fun x => R (s-x))
    (Density.lp (pin (echo r) 0)) (Density.lp (pin (echo r) s))
  have he : (∫ x, R (0-x) * R (s-x)) = ∫ x, R x * R (x+s) := by
    rw [← integral_neg_eq_self]
    exact integral_congr_ae (ae_of_all _ fun x => by simp [add_comm])
  simp only [quadratic,field,linear,one_mul,mul_one,zero_mul,mul_zero,zero_add,add_zero,
    hp,he,polar d.left d.right,pairValue]
  ring

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma quadratic_compare (d : PairData P B r e b s) (d' : PairData P' B' q e' b' s)
    (hlaw : SameTiming P B h P' B' g) (hs : 0 < s) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    -b * (u+v) = -b' * (u+v) ∧
    quadratic P (intensity r B) R s e b u v =
      quadratic P' (intensity q B') Q s e' b' u v := by
  have hp (n) : 0 < Signed.width n := by unfold Signed.width; positivity
  have ht : Tendsto Signed.width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hz : Inside.Base (fun _ => 1) :=
    ⟨⟨measurable_const,fun _ => zero_le_one,fun _ => le_rfl⟩,by unfold complTest; simp⟩
  choose w w' hw using fun n => two_atom_identity d.bg d'.bg r.curve q.curve hlaw
    d.start d.finish d'.start d'.finish d.height d'.height d.initial d'.initial hz hs
    (mul_nonneg (hp n).le hu) (mul_nonneg (hp n).le hv)
  have ha := quadratic_limit d.bg r d.mean d.start d.finish hs.le d.height hu hv hp ht w
    d.left d.right
  have hb := quadratic_limit d'.bg q d'.mean d'.start d'.finish hs.le d'.height hu hv hp ht w'
    d'.left d'.right
  simp_rw [hw] at ha
  have he := tendsto_nhds_unique
    (divided (a := fun n => (w' n).value P' B' - 1) hp ht ha)
    (divided (a := fun n => (w' n).value P' B' - 1) hp ht hb)
  simp_rw [he] at ha
  exact ⟨he,tendsto_nhds_unique ha hb⟩

/-- Equality of means and of the second-order pair quantities at regular times. -/
theorem pair_identity (d : PairData P B r e b s) (d' : PairData P' B' q e' b' s)
    (hlaw : SameTiming P B h P' B' g) (hs : 0 < s) :
    b = b' ∧ pairValue P (intensity r B) R s b = pairValue P' (intensity q B') Q s b' := by
  have h1 := quadratic_compare d d' hlaw hs zero_le_one zero_le_one
  have h2 := quadratic_compare d d' hlaw hs zero_le_one le_rfl
  have h3 := quadratic_compare d d' hlaw hs le_rfl zero_le_one
  refine ⟨by linarith [h1.1],?_⟩
  rw [← mixed d,← mixed d',h1.2,h2.2,h3.2]

end Filters.Ray

namespace Filters

variable [IsProbabilityMeasure P]
variable {F : Operator} {x y a : ℝ} {R : ℝ → ℝ} {m : ℕ}

lemma shift_pair (hB : IsStationaryBackground P B)
    (hx : RateTime P B x) (hy : RateTime P B y)
    (hx' : RateTime P B (x+a)) (hy' : RateTime P B (y+a))
    (F G : Operator) {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) :
    (∫ ω, f (action B F ω x) (action B G ω y) ∂P) =
      ∫ ω, f (action B F ω (x+a)) (action B G ω (y+a)) ∂P := by
  let Y (C : Ω → ℝ → ℝ) (ω : Ω) : Fin 2 → ℝ :=
    ![action C F ω x, action C G ω y]
  have hc := hB.translate_by a
  have hh : SameBackground P B P (translate B a) := fun _ _ _ => (translate_law hB a _ _ _).symm
  have hl (i : Fin 2) : Common P B P (translate B a) (fun ω => Y B ω i)
      (fun ω => Y (translate B a) ω i) := by
    fin_cases i
    · exact Common.filtered hB hc hx hx'.shift F
    · exact Common.filtered hB hc hy hy'.shift G
  have h := Common.law hB hc hh hl
  have h1 : Measurable (Y B) := Measurable.of_eval fun i => (hl i).left
  have h2 : Measurable (Y (translate B a)) := Measurable.of_eval fun i => (hl i).right
  have hm : Measurable (fun p : Fin 2 → ℝ => f (p 0) (p 1)) :=
    by
      change Measurable (Function.uncurry f ∘ fun p : Fin 2 → ℝ => (p 0,p 1))
      exact hf.comp (by fun_prop)
  have he := integral_map (μ := P) h1.aemeasurable hm.aestronglyMeasurable
  rw [h,integral_map h2.aemeasurable hm.aestronglyMeasurable] at he
  simp only [Y,Matrix.cons_val_zero,Matrix.cons_val_one,translate_action] at he
  exact he.symm

lemma shift_mu (hB : IsStationaryBackground P B) (r : Resolvent h R)
    (hx : RateTime P B x) (hy : RateTime P B y)
    (hx' : RateTime P B (x+a)) (hy' : RateTime P B (y+a))
    {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) :
    (∫ ω, f (intensity r B ω x) (intensity r B ω y) ∂P) =
      ∫ ω, f (intensity r B ω (x+a)) (intensity r B ω (y+a)) ∂P := by
  rw [intensity_eq]
  exact shift_pair hB hx hy hx' hy' _ _ hf

lemma intensity_uniform (hB : IsStationaryBackground P B) (r : Resolvent h R)
    (hm : 0 < m) (hi : ∀ᵐ x : ℝ, Integrable (fun ω => B ω x ^ m) P) :
    ∃ M : ℝ, ∀ x, RateTime P B x → Integrable (fun ω => intensity r B ω x ^ m) P ∧
      (∫ ω, intensity r B ω x ^ m ∂P) = M := by
  obtain ⟨y,hy⟩ := (ae_rate_time hB).exists
  refine ⟨∫ ω, intensity r B ω y ^ m ∂P,fun x hx => ⟨?_,?_⟩⟩
  · have h := (intensity_lp hB hm hi hx r).integrable_norm_pow hm.ne'
    simpa only [Real.norm_eq_abs,abs_of_nonneg (intensity_nn hB r _ _)] using h
  have hy' : RateTime P B (x+(y-x)) := by rwa [add_sub_cancel]
  simpa only [add_sub_cancel] using shift_mu hB r hx hx hy' hy'
    (f := fun u _ => u^m) (measurable_fst.pow_const _)

lemma move_norm {s : ℕ → ℝ} {F : ℝ × Ω → ℝ} (hi : Integrable F (volume.prod P))
    (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => ∫ p, ‖F (s n+p.1,p.2) - F p‖ ∂volume.prod P) atTop (𝓝 0) := by
  let D (n : ℕ) := (fun p : ℝ × Ω => F (s n+p.1,p.2)) - F
  have hd (n) : Integrable (D n) (volume.prod P) := by
    have hm := (measurePreserving_add_left volume (s n)).prod (MeasurePreserving.id P)
    exact ((hm.integrable_comp hi.aestronglyMeasurable).mpr hi).sub hi
  have hlim : Tendsto (fun n => ∫ p, ‖D n p‖ ∂volume.prod P) atTop (𝓝 0) := by
    simp_rw [fun n => integral_prod_symm _ (hd n).norm]
    rw [← integral_zero Ω ℝ (μ := P)]
    apply tendsto_integral_of_dominated_convergence (fun ω => 2 * ∫ x, ‖F (x,ω)‖)
      (fun n => (hd n).integral_norm_prod_right.aestronglyMeasurable)
      (hi.integral_norm_prod_right.const_mul _)
    · intro n
      filter_upwards [hi.prod_left_ae] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun x => norm_nonneg _))]
      have hi' := hω.comp_add_left (s n)
      have hb := integral_mono (hi'.sub hω).norm (hi'.norm.add hω.norm)
        (fun x => norm_sub_le _ _)
      simp only [Pi.add_apply] at hb
      rw [integral_add hi'.norm hω.norm] at hb
      exact hb.trans_eq (by
        rw [integral_add_left_eq_self (fun x => ‖F (x,ω)‖), two_mul])
    · filter_upwards [hi.prod_left_ae] with ω hω
      exact translation_l1 hω hs
  exact hlim

lemma sub_power {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hm : 0 < m) :
    |u-v|^m ≤ ‖u^m-v^m‖ := by
  have key {a b : ℝ} (hb : 0 ≤ b) (h : b ≤ a) : |a-b|^m ≤ |a^m-b^m| := by
    rw [abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hb h m))]
    induction m,hm using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      have ha := hb.trans h
      rw [pow_succ,pow_succ,pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_right ih ha,
        mul_le_mul_of_nonneg_left h (pow_nonneg hb m),
        mul_nonneg (pow_nonneg (sub_nonneg.mpr h) m) hb]
  rw [Real.norm_eq_abs]
  rcases le_total v u with h|h
  · exact key hv h
  rw [abs_sub_comm,abs_sub_comm (u^m)]
  exact key hu h

lemma intensity_shift (hB : IsStationaryBackground P B) (r : Resolvent h R)
    (hm : 0 < m) (hi : ∀ᵐ x : ℝ, Integrable (fun ω => B ω x ^ m) P)
    (h0 : RateTime P B 0) {s : ℕ → ℝ} (hs : ∀ n, RateTime P B (s n))
    (ht : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, |intensity r B ω (s n) - intensity r B ω 0| ^ m ∂P) atTop (𝓝 0) := by
  let X := intensity r B
  let F (p : ℝ × Ω) := X p.2 p.1 ^ m * segment (-1) 2 p.1
  obtain ⟨M,hM⟩ := intensity_uniform hB r hm hi
  have hiF : Integrable F (volume.prod P) := by
    have hme : Measurable F := (((intensity_meas hB r).comp measurable_swap).pow_const m).mul
      ((segment_box _ _).meas.comp measurable_fst)
    rw [integrable_prod_iff hme.aestronglyMeasurable]
    constructor
    · filter_upwards [ae_rate_time hB] with x hx
      exact (hM x hx).1.mul_const (segment (-1) 2 x)
    apply ((segment_int (-1) 2).norm.const_mul M).congr
    filter_upwards [ae_rate_time hB] with x hx
    dsimp only [F,X]
    simp_rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (intensity_nn hB r _ x) m),
      integral_mul_const,(hM x hx).2]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (move_norm hiF ht)
    (Eventually.of_forall fun n => integral_nonneg fun _ => by positivity) ?_
  filter_upwards [ht.eventually (Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0)
    (by norm_num : (0:ℝ) < 1))] with n hn
  let D (p : ℝ × Ω) := ‖F (s n+p.1,p.2) - F p‖
  have hD : Integrable D (volume.prod P) := by
    have h := (measurePreserving_add_left volume (s n)).prod (MeasurePreserving.id P)
    exact (((h.integrable_comp hiF.aestronglyMeasurable).mpr hiF).sub hiF).norm
  rw [integral_prod D hD]
  apply le_trans _ (setIntegral_le_integral (s := Set.Ioc (0:ℝ) 1)
    hD.integral_prod_left (ae_of_all _ fun x => integral_nonneg fun _ => norm_nonneg _))
  let A := ∫ ω, |X ω (s n) - X ω 0|^m ∂P
  have he : A = ∫ _x in Set.Ioc (0:ℝ) 1, A := by simp [Real.volume_real_Ioc]
  apply he.le.trans
  apply integral_mono_ae (integrableOn_const measure_Ioc_lt_top.ne) hD.integral_prod_left.restrict
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (ae_rate_time hB),
    ae_restrict_of_ae ((measurePreserving_add_left volume (s n)).quasiMeasurePreserving.ae
      (ae_rate_time hB)),ae_restrict_of_ae hD.prod_right_ae] with x hx hx' hxs hDx
  have h0' : RateTime P B (0+x) := by rwa [zero_add]
  have hl := shift_mu hB r (hs n) h0 (a := x) hxs h0'
    (f := fun a b => |a-b|^m) (by unfold Function.uncurry; fun_prop)
  rw [zero_add] at hl
  apply hl.le.trans
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity) hDx
  refine ae_of_all _ fun ω => ?_
  have hx1 : x ∈ Set.Ioc (-1 : ℝ) 2 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hx2 : s n+x ∈ Set.Ioc (-1 : ℝ) 2 :=
    ⟨by linarith [hn.1,hx.1],by linarith [hn.2,hx.2]⟩
  simp only [D,F,X,QuakeTiming.segment,Set.indicator_of_mem hx1,Set.indicator_of_mem hx2,mul_one]
  exact sub_power (intensity_nn hB r _ _) (intensity_nn hB r _ _) hm

end Filters

def RateMoment (P : Measure Ω) (B : Ω → ℝ → ℝ) : Prop :=
  ∀ᵐ s ∂(volume : Measure ℝ), Integrable (fun ω => (B ω s) ^ (256 : ℕ)) P


namespace Filters

def Density.shift (f : Density) (s : ℝ) : Density :=
  ⟨fun x => f.val (x+s),(meas f).comp (measurable_id.add_const s), (int f).comp_add_right s,(bounded f).choose,fun _ => (bounded f).choose_spec _⟩

def square (P : Measure Ω) (X : Ω → ℝ) := ∫ ω, X ω ^ 2 ∂P
def changeSq (R : ℝ → ℝ) (s : ℝ) := ∫ x, (R (x+s) - R x)^2

lemma square_sub {X Y : Ω → ℝ} (hx : MemLp X 2 P) (hy : MemLp Y 2 P) :
    (∫ ω, (Y ω - X ω)^2 ∂P) = square P X + square P Y - 2 * (∫ ω, X ω * Y ω ∂P) := by
  have h := Ray.polar hx hy.neg
  simp only [Pi.neg_apply,neg_sq,mul_neg,integral_neg,← sub_eq_add_neg] at h
  rw [show (fun ω => (Y ω - X ω)^2) = fun ω => (X ω - Y ω)^2 from
    funext fun _ => (sub_sq_comm _ _)]
  exact h.trans (by unfold square; ring)

variable {R Q : ℝ → ℝ} {s e e' b p : ℝ} {t : ℕ → ℝ}

lemma changeSq_eq (r : Resolvent h R) (s : ℝ) :
    changeSq R s = 2 * (square volume R - ∫ x, R x * R (x+s)) := by
  have h := square_sub (X := R) (Y := fun x => R (x+s))
    (Density.lp (echo r)) (Density.lp (Density.shift (echo r) s))
  unfold square at *
  rw [integral_add_right_eq_self (fun x => R x ^ 2)] at h
  exact h.trans (by ring)

lemma changeSq_limit (r : Resolvent h R) (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => changeSq R (t n)) atTop (𝓝 0) := by
  have hi : Integrable (fun x => R x ^ 2) volume :=
    (memLp_two_iff_integrable_sq r.meas.aestronglyMeasurable).mp (Density.lp (echo r))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (translation_l1 hi ht) (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_)
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (((hi.comp_add_left (t n)).sub hi).norm)
  refine ae_of_all _ fun x => ?_
  simp only [Pi.sub_apply,add_comm (t n) x,← sq_abs (R (x+t n)-R x)]
  exact sub_power (r.nn _) (r.nn _) (by decide)

structure Model (P : Measure Ω) (B : Ω → ℝ → ℝ) {h R : ℝ → ℝ}
    (r : Resolvent h R) (e b : ℝ) : Prop where
  bg : IsBackground P B
  moment : RateMoment P B
  height : 0 < e
  initial : Tendsto h (𝓝[>] 0) (𝓝 e)
  mean : Mean P B (intensity r B) b
  start : RateTime P B 0

def delta (X : Ω → ℝ → ℝ) (s : ℝ) (ω : Ω) := X ω s - X ω 0

def energy (P : Measure Ω) (X : Ω → ℝ → ℝ) (R : ℝ → ℝ) (b s : ℝ) :=
  square P (delta X s) + b * changeSq R s

variable {r : Resolvent h R} {q : Resolvent g Q}

namespace Model
variable [IsProbabilityMeasure P] (d : Model P B r e b)
include d

lemma lp256 (hx : RateTime P B s) : MemLp (fun ω => intensity r B ω s) 256 P := by
  simpa using intensity_lp d.bg.1 (by decide : 0 < 256) d.moment hx r

lemma lp (hx : RateTime P B s) : MemLp (fun ω => intensity r B ω s) 2 P :=
  (d.lp256 hx).mono_exponent (by norm_num)

lemma increment_lp (hx : RateTime P B s) : MemLp (delta (intensity r B) s) 256 P :=
  (d.lp256 hx).sub (d.lp256 d.start)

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

omit [IsProbabilityMeasure P] in
lemma energy_nn (s : ℝ) : 0 ≤ energy P (intensity r B) R b s :=
  add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (mul_nonneg d.mean.pos.le (integral_nonneg fun _ => sq_nonneg _))

lemma energy_limit (hs : ∀ n, RateTime P B (t n)) (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => energy P (intensity r B) R b (t n)) atTop (𝓝 0) := by
  have hi : ∀ᵐ x : ℝ, Integrable (fun ω => B ω x ^ 2) P := by
    filter_upwards [ae_rate_time d.bg.1] with x hx
    exact (memLp_two_iff_integrable_sq (rate_meas d.bg.1 x).aestronglyMeasurable).mp
      ((rate_lp d.bg.1 (by decide : 0 < 256) d.moment hx).mono_exponent (by norm_num))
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

end Model
end Filters

namespace Filters

def Good (P : Measure Ω) (B : Ω → ℝ → ℝ) (x : ℝ) :=
  RateTime P B x ∧ RateTime P (reversed B) (-x)

lemma Good.shift {a x : ℝ} (ha : Good P B (x+a)) : Good P (translate B a) x := by
  refine ⟨ha.1.shift,?_⟩
  have he : reversed (translate B a) = translate (reversed B) (-a) := by
    funext ω y
    simp [reversed,QuakeTiming.translate,flipTime,add_comm]
  rw [he]
  apply RateTime.shift
  rw [← neg_add]
  exact ha.2

lemma Good.back_ready {s : ℝ} (h0 : Good P B 0) (hs : Good P B s) (F : Operator) :
    Ready P (back B s) F s 0 := by
  right
  constructor
  · apply RateTime.shift
    rw [zero_add]
    exact hs.2
  apply RateTime.shift
  rw [zero_add,add_neg_cancel]
  exact neg_zero (G := ℝ) ▸ h0.2

lemma moment_shift (hm : RateMoment P B) (a : ℝ) : RateMoment P (translate B a) :=
  (measurePreserving_add_right volume a).quasiMeasurePreserving.ae hm

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma good_ae (hB : IsBackground P B) : ∀ᵐ x : ℝ, Good P B x :=
  (ae_rate_time hB.1).and
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
      (ae_rate_time hB.reversed))

lemma good_origin (hB : IsBackground P B) (hB' : IsBackground P' B') (t : ℕ → ℝ) :
    ∃ x, (Good P (translate B x) 0 ∧ Good P' (translate B' x) 0) ∧
      ∀ n, Good P (translate B x) (t n) ∧ Good P' (translate B' x) (t n) := by
  have h := (good_ae hB).and (good_ae hB')
  have h' := ae_all_iff.mpr fun n =>
    (measurePreserving_add_left volume (t n)).quasiMeasurePreserving.ae h
  obtain ⟨x,hx,hy⟩ := (h.and h').exists
  refine ⟨x,⟨Good.shift ?_,Good.shift ?_⟩,fun n =>
    ⟨Good.shift (hy n).1,Good.shift (hy n).2⟩⟩
  · rw [zero_add]; exact hx.1
  · rw [zero_add]; exact hx.2

variable {R Q : ℝ → ℝ} {s e e' b p : ℝ} {t : ℕ → ℝ}

lemma make_model (hB : IsBackground P B) (hm : RateMoment P B)
    (hh : IsCurve h) (he : 0 < e) (ht : Tendsto h (𝓝[>] 0) (𝓝 e))
    (h0 : RateTime P B 0) : ∃ R, ∃ r : Resolvent h R, ∃ b, Model P B r e b := by
  obtain ⟨R,r⟩ := Resolvent.exists_density hh
  obtain ⟨β,hβ⟩ := background_mean hB.1
  exact ⟨R,r,_,hB,hm,he,ht,intensity_mean hB.1 r hβ,h0⟩

variable {r : Resolvent h R} {q : Resolvent g Q}

structure Match (P : Measure Ω) (B : Ω → ℝ → ℝ) (P' : Measure Ω') (B' : Ω' → ℝ → ℝ)
    {h R g Q : ℝ → ℝ} (r : Resolvent h R) (q : Resolvent g Q) (p e b : ℝ)
    (t : ℕ → ℝ) : Prop where
  larger : Model P B r e b
  smaller : Model P' B' q (p*e) b
  positive : 0 < p
  less : p < 1
  factor : ∀ x, 0 < x → g x = p*h x
  law : SameTiming P B h P' B' g
  origin : Good P B 0 ∧ Good P' B' 0
  ends : ∀ n, Good P B (t n) ∧ Good P' B' (t n)
  delays : ∀ n, 0 < t n
  limit : Tendsto t atTop (𝓝 0)

lemma make_match (hB : IsBackground P B) (hB' : IsBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g) (hlaw : SameTiming P B h P' B' g)
    (hm : RateMoment P B) (hm' : RateMoment P' B')
    (hp : 0 < p) (hp' : p < 1) (heq : ∀ x, 0 < x → g x = p*h x)
    (he : 0 < e) (ht : Tendsto h (𝓝[>] 0) (𝓝 e))
    (hd : ∀ n, 0 < t n) (hl : Tendsto t atTop (𝓝 0)) :
    ∃ a R Q, ∃ r : Resolvent h R, ∃ q : Resolvent g Q, ∃ b,
      Match P (translate B a) P' (translate B' a) r q p e b t := by
  obtain ⟨a,h0,hs⟩ := good_origin hB hB' t
  have hg' : Tendsto g (𝓝[>] 0) (𝓝 (p*e)) :=
    (ht.const_mul p).congr' (eventually_mem_nhdsWithin.mono fun x hx => (heq x hx).symm)
  obtain ⟨R,r,b,d⟩ := make_model (hB.translate_by a) (moment_shift hm _) hh he ht h0.1.1
  obtain ⟨Q,q,b',d'⟩ := make_model (hB'.translate_by a) (moment_shift hm' _) hg
    (mul_pos hp he) hg' h0.2.1
  have he' := (Ray.pair_identity (d.data (hs 0).1.1) (d'.data (hs 0).2.1)
    (hlaw.translate_by a) (hd 0)).1
  subst b'
  exact ⟨a,R,Q,r,q,b,d,d',hp,hp',heq,hlaw.translate_by a,h0,hs,hd,hl⟩

end Filters

namespace Filters

variable {R Q : ℝ → ℝ} {s e b p : ℝ} {t : ℕ → ℝ}
variable {r : Resolvent h R} {q : Resolvent g Q}

def total (P : Measure Ω) (B : Ω → ℝ → ℝ) (P' : Measure Ω') (B' : Ω' → ℝ → ℝ)
    {h R g Q : ℝ → ℝ} (r : Resolvent h R) (q : Resolvent g Q) (b s : ℝ) :=
  s + (energy P (intensity r B) R b s + energy P' (intensity q B') Q b s)

namespace Match

variable (d : Match P B P' B' r q p e b t)
include d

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

end Match
end Filters

namespace Filters

lemma cauchy {X Y : Ω → ℝ} (hx : MemLp X 2 P) (hy : MemLp Y 2 P) :
    |∫ ω, X ω * Y ω ∂P| ≤ √(square P X) * √(square P Y) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) Real.HolderConjugate.two_two
    (f := fun ω => |X ω|) (g := fun ω => |Y ω|)
    (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ => abs_nonneg _)
    (by simpa [Real.norm_eq_abs] using hx.norm) (by simpa [Real.norm_eq_abs] using hy.norm)
  apply abs_integral_le_integral_abs.trans
  simpa only [abs_mul,Real.rpow_two,sq_abs,square,Real.sqrt_eq_rpow] using h

lemma corr_change {X Y Z : Ω → ℝ} (hx : MemLp X 2 P) (hy : MemLp Y 2 P)
    (hz : MemLp Z 2 P) :
    |(∫ ω, X ω * Z ω ∂P) - (∫ ω, X ω * Y ω ∂P)| ≤
      √(square P X) * √(square P (fun ω => Z ω - Y ω)) := by
  have hi : Integrable (fun ω => X ω * Z ω) P := hx.integrable_mul hz
  have hj : Integrable (fun ω => X ω * Y ω) P := hx.integrable_mul hy
  rw [← integral_sub hi hj]
  simp_rw [← mul_sub]
  exact cauchy hx (hz.sub hy)

variable {R Q : ℝ → ℝ} {x s e b p : ℝ} {t : ℕ → ℝ}
variable {r : Resolvent h R} {q : Resolvent g Q}

lemma spatial_corr (r : Resolvent h R) (x s : ℝ) :
    |(∫ y, R y * R (y+(x+s))) - (∫ y, R y * R (y+x))| ≤
      √(square volume R) * √(changeSq R s) := by
  have h := corr_change (X := R) (Y := fun y => R (y+x)) (Z := fun y => R (y+(x+s)))
    (Density.lp (echo r)) (Density.lp (Density.shift (echo r) x))
    (Density.lp (Density.shift (echo r) (x+s)))
  have he : square volume (fun y => R (y+(x+s)) - R (y+x)) = changeSq R s := by
    simp only [square,changeSq,← add_assoc]
    exact integral_add_right_eq_self (fun y => (R (y+s) - R y)^2) x
  rwa [he] at h

variable [IsProbabilityMeasure P]

lemma Model.corr (d : Model P B r e b)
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

def bound (P : Measure Ω) (X : Ω → ℝ → ℝ) (R : ℝ → ℝ) (b : ℝ) :=
  √(square P (fun ω => X ω 0)) + √b * √(square volume R)

lemma Model.pair_change (d : Model P B r e b)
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

lemma Match.diff_bound (d : Match P B P' B' r q p e b t) (n : ℕ) (hx : 0 < x) :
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

end Filters

namespace Filters

variable {R Q : ℝ → ℝ} {x s e b p : ℝ} {t : ℕ → ℝ}
variable {r : Resolvent h R} {q : Resolvent g Q}

lemma conv_change (f g : Density) (x s : ℝ) :
    |(f*g).val (x+s) - (f*g).val x| ≤
      √(square volume f.val) * √(changeSq g.val s) := by
  have hh := corr_change (Density.lp f) (Density.lp (pin g x)) (Density.lp (pin g (x+s)))
  have he : square volume (fun y => (pin g (x+s)).val y - (pin g x).val y) = changeSq g.val s := by
    change (∫ y, (g.val (x+s-y) - g.val (x-y))^2) = _
    simp_rw [show ∀ y, x+s-y = x-y+s by intro y; ring]
    exact integral_sub_left_eq_self (fun y => (g.val (y+s) - g.val y)^2) volume x
  rw [he] at hh
  exact hh

lemma recover_echo (r : Resolvent h R) (q : Resolvent g Q) (he : ∀ x, 0 < x → g x = p*h x) :
    (1-p) • echo r = echo r - echo q - (curve q.curve * echo r - curve q.curve * echo q) := by
  have hi := congrArg (fun F : Operator => F.toProd.2) (recover_larger r q he)
  simp [A,S,sub_mul,mul_sub] at hi
  exact hi.symm.trans (by abel)

lemma mod_recover (r : Resolvent h R) (q : Resolvent g Q)
    (he : ∀ x, 0 < x → g x = p*h x) (x s : ℝ) :
    |1-p| * |R (x+s) - R x| ≤
      |(R (x+s)-R x) - (Q (x+s)-Q x)| +
      √(square volume g) * (√(changeSq R s) + √(changeSq Q s)) := by
  let f := curve q.curve
  have h1 y : (1-p)*R y = R y - Q y - ((f*echo r).val y - (f*echo q).val y) :=
    congrArg (fun d : Density => d.val y) (recover_echo r q he)
  rw [← abs_mul,mul_sub,h1,h1,sub_sub_sub_comm,sub_sub_sub_comm (R _),
    sub_sub_sub_comm ((f*echo r).val _),mul_add]
  exact (abs_sub _ _).trans (add_le_add le_rfl
    ((abs_sub _ _).trans (add_le_add (conv_change f (echo r) x s)
      (conv_change f (echo q) x s))))

lemma mod_curve (r : Resolvent h R) (x s : ℝ) :
    |h (x+s)-h x| ≤ |R (x+s)-R x| + √(square volume h)*√(changeSq R s) := by
  have h1 y : h y = R y - (curve r.curve * echo r).val y :=
    (eq_sub_iff_add_eq.mpr (congrArg (fun d : Density => d.val y) (density_identity r)).symm)
  rw [h1 (x+s),h1 x,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add le_rfl (conv_change _ _ _ _))

namespace Match

variable (d : Match P B P' B' r q p e b t)
include d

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

end Match
end Filters

namespace Filters

def applyD (F : Operator) (f : Density) : Density := F.toProd.1 • f + F.toProd.2 * f

lemma embedded (F : Operator) (f : Density) : (applyD F f : Operator) = F * f := by
  apply Unitization.ext <;> simp [applyD]

lemma applyD_mul (F G : Operator) (f : Density) :
    applyD (F*G) f = applyD F (applyD G f) := by
  apply Unitization.inr_injective (R := ℝ)
  rw [embedded,embedded,embedded,mul_assoc]

lemma applyD_add (F : Operator) (f g : Density) :
    applyD F (f+g) = applyD F f + applyD F g := by
  simp only [applyD,smul_add,mul_add]
  abel

lemma applyD_sub (F : Operator) (f g : Density) :
    applyD F (f-g) = applyD F f - applyD F g := by
  simp only [applyD,smul_sub,mul_sub]
  abel

lemma autocorr (f : Density) (x : ℝ) :
    (star f*f).val x = ∫ y, f.val (y-x)*f.val y := adjoint_formula _ _ _

lemma square_eq (f : Density) : square volume f.val = (star f * f).val 0 := by
  simp only [square,autocorr,sub_zero,sq]

lemma autocorr_bound (f : Density) (x : ℝ) :
    |(star f*f).val x| ≤ square volume f.val := by
  have h : MemLp (fun y => f.val (y-x)) 2 volume :=
    (Density.lp f).comp_measurePreserving (measurePreserving_sub_right volume x)
  have he : square volume (fun y => f.val (y-x)) = square volume f.val :=
    integral_sub_right_eq_self (fun y => f.val y ^ 2) x
  rw [autocorr]
  apply (cauchy h (Density.lp f)).trans_eq
  rw [he,Real.mul_self_sqrt (show 0 ≤ square volume f.val from
    integral_nonneg fun _ => sq_nonneg _)]

def IsPhase (F : Operator) := star F * F = 1

lemma spatial_isometry {F : Operator} (hu : IsPhase F) (f : Density) :
    square volume (applyD F f).val = square volume f.val := by
  have h : star (applyD F f) * applyD F f = star f * f := by
    apply Unitization.inr_injective (R := ℝ)
    rw [Unitization.inr_mul,Unitization.inr_star,embedded,star_mul,
      Unitization.inr_mul,Unitization.inr_star]
    unfold IsPhase at hu
    linear_combination (star (f : Operator) * f) * hu
  rw [square_eq,square_eq,h]

lemma Density.shift_mul (f g : Density) (s : ℝ) : shift (f*g) s = f * shift g s := by
  ext x
  change (f*g).val (x+s) = _
  rw [mul_apply,mul_apply]
  exact integral_congr_ae (ae_of_all _ fun y => by
    change f.val y * g.val (x+s-y) = f.val y * g.val (x-y+s)
    rw [show x+s-y = x-y+s by ring])

lemma applyD_shift (F : Operator) (f : Density) (s : ℝ) :
    Density.shift (applyD F f) s = applyD F (Density.shift f s) := by
  change F.toProd.1 • Density.shift f s + Density.shift (F.toProd.2*f) s = _
  rw [Density.shift_mul]; rfl

lemma shift_isometry {F : Operator} (hu : IsPhase F) (f : Density) (s : ℝ) :
    changeSq (applyD F f).val s = changeSq f.val s := by
  change square volume (Density.shift (applyD F f) s - applyD F f).val = _
  rw [applyD_shift,← applyD_sub,spatial_isometry hu]
  rfl

lemma IsPhase.mul {F G : Operator} (hf : IsPhase F) (hg : IsPhase G) : IsPhase (F*G) := by
  unfold IsPhase at *
  rw [star_mul,mul_comm F G,mul_mul_mul_comm,hg,hf,mul_one]

lemma IsPhase.of_unit {u : Operatorˣ} (hu : star u = u⁻¹) : IsPhase u.val := by
  have hh : star u * u = 1 := by rw [hu,inv_mul_cancel]
  exact congrArg Units.val hh

lemma IsPhase.pow {u : Operatorˣ} (hu : star u = u⁻¹) (i : ℤ) : IsPhase (u^i).val :=
  of_unit (by rw [star_zpow,hu,inv_zpow])

end Filters

namespace Filters

lemma measurable_action (hB : IsStationaryBackground P B) (F : Operator) :
    Measurable (Function.uncurry (action B F)) :=
  (measurable_const.mul hB.1).add (smooth_meas hB _)

lemma measurable_at (hB : IsStationaryBackground P B) (F : Operator) (x : ℝ) :
    Measurable (fun ω => action B F ω x) :=
  (measurable_action hB F).comp (measurable_id.prodMk measurable_const)

variable [IsProbabilityMeasure P] {x y : ℝ}

lemma applied (hB : IsStationaryBackground P B) (F G : Operator) (x : ℝ) :
    ∀ᵐ ω ∂P, action B (F*G) ω x = F.toProd.1 * action B G ω x +
      pairing (action B G) (pin F.toProd.2 x).val ω := by
  let f := F.toProd.2
  let g := G.toProd.2
  have he : pin (F*G).toProd.2 x = F.toProd.1 • pin g x +
      (G.toProd.1 • pin f x + star g * pin f x) := by
    rw [← pin_mul,mul_comm g f,Unitization.snd_mul,add_assoc]; rfl
  filter_upwards [action_dual hB G (pin f x),
    pair_add hB (F.toProd.1 • pin g x) (G.toProd.1 • pin f x + star g * pin f x)] with ω h1 h2
  rw [action,Unitization.fst_mul,smooth,he,h2,pair_scale,← h1.2]
  unfold action smooth g
  ring

omit [MeasurableSpace Ω] in
lemma action_one (B : Ω → ℝ → ℝ) (ω : Ω) (x : ℝ) : action B 1 ω x = B ω x := by
  simp [action,smooth,pairing,pin]

lemma action_sum (hB : IsStationaryBackground P B) (F G : Operator) (x : ℝ) :
    ∀ᵐ ω ∂P, action B (F+G) ω x = action B F ω x + action B G ω x := by
  filter_upwards [pair_add hB (pin F.toProd.2 x) (pin G.toProd.2 x)] with ω hω
  simp only [action,smooth,Unitization.fst_add,Unitization.snd_add,pin_add,hω]
  ring

lemma action_sq (hB : IsStationaryBackground P B) (hm : RateMoment P B)
    (hx : RateTime P B x) (F : Operator) : MemLp (fun ω => action B F ω x) 2 P :=
  (action_lp hB (by decide : 0 < 256) hm hx F).mono_exponent (by norm_num)

lemma action_variance (hB : IsStationaryBackground P B) (F : Operator)
    (hx : RateTime P B x) (hy : RateTime P B y) :
    square P (fun ω => action B F ω x) = square P (fun ω => action B F ω y) := by
  have hz : RateTime P B (x+(y-x)) := by rwa [add_sub_cancel]
  simpa only [square,add_sub_cancel] using
    shift_pair hB hx hx hz hz F F (f := fun u _ => u^2) (measurable_fst.pow_const _)

def corr (P : Measure Ω) (B : Ω → ℝ → ℝ) (F G : Operator) (x y : ℝ) :=
  ∫ ω, action B F ω x * action B G ω y ∂P

lemma corr_swap (P : Measure Ω) (B : Ω → ℝ → ℝ) (F G : Operator) (x y : ℝ) :
    corr P B F G x y = corr P B G F y x := by
  unfold corr
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

lemma integrable_corr (hB : IsStationaryBackground P B) (hm : RateMoment P B)
    (F G : Operator) (hy : RateTime P B y) (f : Density) :
    Integrable (fun p : Ω × ℝ => action B F p.1 p.2 * f.val p.2 * action B G p.1 y)
      (P.prod volume) := by
  have hme : Measurable (fun p : Ω × ℝ =>
      action B F p.1 p.2 * f.val p.2 * action B G p.1 y) :=
    ((measurable_action hB F).mul ((Density.meas f).comp measurable_snd)).mul
      ((measurable_at hB G y).comp measurable_fst)
  have hG := action_sq hB hm hy G
  rw [integrable_prod_iff' hme.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_rate_time hB] with z hz
    exact ((action_sq hB hm hz F).mul_const (f.val z)).integrable_mul hG
  let C := √(square P (fun ω => action B F ω y)) * √(square P (fun ω => action B G ω y))
  apply ((Density.int f).abs.mul_const C).mono' hme.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
  filter_upwards [ae_rate_time hB] with z hz
  have h := cauchy (action_sq hB hm hz F).norm hG.norm
  simp only [Real.norm_eq_abs,square,sq_abs] at h
  have hh : (∫ ω, |action B F ω z| * |action B G ω y| ∂P) ≤ C := by
    unfold C
    rw [← action_variance hB F hz hy]
    exact (le_abs_self _).trans h
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [Real.norm_eq_abs,abs_mul]
  simp_rw [mul_comm _ |f.val z|,mul_assoc,integral_const_mul]
  exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)

lemma corr_mul (hB : IsStationaryBackground P B) (hm : RateMoment P B)
    (F G H : Operator) (hx : RateTime P B x) (hy : RateTime P B y) :
    corr P B (F*G) H x y = F.toProd.1 * corr P B G H x y +
      ∫ z, corr P B G H z y * F.toProd.2.val (x-z) := by
  let f := pin F.toProd.2 x
  have hi := integrable_corr hB hm G H hy f
  have hj : Integrable (fun ω => action B G ω x * action B H ω y) P :=
    (action_sq hB hm hx _).integrable_mul (action_sq hB hm hy _)
  have he : (fun ω => action B (F*G) ω x * action B H ω y) =ᵐ[P]
      (fun ω => F.toProd.1 * (action B G ω x * action B H ω y) +
        ∫ z, action B G ω z * f.val z * action B H ω y) := by
    filter_upwards [applied hB F G x] with ω hω
    rw [hω,add_mul,mul_assoc,integral_mul_const]
    rfl
  unfold corr
  rw [integral_congr_ae he,integral_add (hj.const_mul _) hi.integral_prod_left,
    integral_const_mul,integral_integral_swap (f := fun ω z =>
      action B G ω z * f.val z * action B H ω y) hi]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  dsimp only
  rw [← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun ω => mul_right_comm _ _ _)

lemma corr_adjoint (hB : IsStationaryBackground P B) (hm : RateMoment P B)
    (F G H : Operator) (hx : RateTime P B x) (hy : RateTime P B y) :
    corr P B (F*G) H x y = corr P B G (star F * H) x y := by
  rw [corr_mul hB hm F G H hx hy,corr_swap _ _ G (star F * H),corr_mul hB hm (star F) H G hy hx,
    Unitization.fst_star,star_trivial F.toProd.1,corr_swap _ _ H G,Unitization.snd_star]
  congr 1
  rw [← integral_sub_left_eq_self (fun z => corr P B H G z x * (star F.toProd.2).val (y-z))
    volume (x+y)]
  apply integral_congr_ae
  filter_upwards [ae_rate_time hB,
    (Measure.measurePreserving_sub_left volume (x+y)).quasiMeasurePreserving.ae
      (ae_rate_time hB)] with z hz hz'
  have hx' : RateTime P B (z+(x-z)) := by rwa [add_sub_cancel]
  have hy' : RateTime P B (y+(x-z)) := by rw [show y+(x-z) = x+y-z by ring]; exact hz'
  have hh := shift_pair hB hz hy hx' hy' G H (f := fun u v => u*v)
    (measurable_fst.mul measurable_snd)
  rw [add_sub_cancel,show y+(x-z) = x+y-z by ring] at hh
  change corr P B G H z y * _ = _
  rw [corr_swap _ _ H G,reflect,show -(y-(x+y-z)) = x-z by ring]
  exact congrArg (· * _) hh

lemma corr_isometry (hB : IsStationaryBackground P B) (hm : RateMoment P B)
    {F : Operator} (hf : IsPhase F) (G H : Operator)
    (hx : RateTime P B x) (hy : RateTime P B y) :
    corr P B (F*G) (F*H) x y = corr P B G H x y := by
  unfold IsPhase at hf
  rw [corr_adjoint hB hm F G (F*H) hx hy,← mul_assoc,hf,one_mul]

lemma point_isometry (hB : IsStationaryBackground P B) (hm : RateMoment P B)
    {F : Operator} (hf : IsPhase F) (G : Operator) (hx : RateTime P B x) :
    square P (fun ω => action B (F*G) ω x) = square P (fun ω => action B G ω x) := by
  simp only [square,sq]
  exact corr_isometry hB hm hf _ _ hx hx

lemma inc_isometry (hB : IsStationaryBackground P B) (hm : RateMoment P B)
    {R : ℝ → ℝ} (r : Resolvent h R) {F : Operator} (hf : IsPhase F)
    {s : ℝ} (h0 : RateTime P B 0) (hs : RateTime P B s) (hx : RateTime P B x) (hy : RateTime P B (x+s)) :
    square P (inc B r F s x) = square P (delta (intensity r B) s) := by
  have h1 : square P (inc B r F s x) =
      ∫ ω, (action B (S r) ω (x+s) - action B (S r) ω x)^2 ∂P := by
    change (∫ ω, (action B (F*S r) ω (x+s) - action B (F*S r) ω x)^2 ∂P) = _
    rw [square_sub (action_sq hB hm hx _) (action_sq hB hm hy _),
      square_sub (action_sq hB hm hx _) (action_sq hB hm hy _),
      point_isometry hB hm hf _ hx,point_isometry hB hm hf _ hy]
    exact congrArg (fun z => _ - 2 * z) (corr_isometry hB hm hf (S r) (S r) hx hy)
  rw [h1,intensity_eq]
  have hx' : RateTime P B (0+x) := by rwa [zero_add]
  have hy' : RateTime P B (s+x) := by rwa [add_comm]
  have hh := shift_pair hB h0 hs hx' hy' (S r) (S r)
    (f := fun a b => (b-a)^2) (by unfold Function.uncurry; fun_prop)
  rw [zero_add,add_comm s x] at hh
  exact hh.symm

end Filters

namespace Filters
namespace Density

def mass (f : Density) := ∫ x, |f.val x|
def size (f : Density) := √(square volume f.val)
def diff (f : Density) (s : ℝ) := shift f s - f

lemma size_nn (f : Density) : 0 ≤ size f := Real.sqrt_nonneg _

lemma size_sq (f : Density) : size f ^ 2 = square volume f.val :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

lemma mass_nn (f : Density) : 0 ≤ mass f := integral_nonneg fun _ => abs_nonneg _

lemma mass_star (f : Density) : mass (star f) = mass f :=
  integral_neg_eq_self (fun x => |f.val x|) volume

lemma zero_size : size 0 = 0 := by simp [size,square]

lemma size_star (f : Density) : size (star f) = size f := by
  simp only [size,square_eq,star_star,mul_comm f]

lemma size_neg (f : Density) : size (-f) = size f := by simp [size,square]

lemma triangle (f g : Density) : size (f+g) ≤ size f + size g := by
  apply le_of_sq_le_sq _ (add_nonneg (size_nn _) (size_nn _))
  rw [add_sq,size_sq,size_sq,size_sq]
  have h := Ray.polar (lp f) (lp g)
  have hh := (le_abs_self _).trans (cauchy (lp f) (lp g))
  change (∫ ω, (f.val ω + g.val ω)^2) ≤ _
  rw [h]
  unfold size square at *
  linarith

lemma triangle_sub (f g : Density) : size (f-g) ≤ size f + size g := by
  simpa [sub_eq_add_neg,size_neg] using triangle f (-g)

lemma conv_sup (f g : Density) {M : ℝ} (hg : ∀ x, |g.val x| ≤ M) (x : ℝ) :
    |(f*g).val x| ≤ mass f * M := by
  unfold mass
  rw [mul_apply,← integral_mul_const]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) ((int f).abs.mul_const _)
  exact ae_of_all _ fun y => by
    dsimp only
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hg _) (abs_nonneg _)

lemma young (f g : Density) : size (f*g) ≤ mass f * size g := by
  apply le_of_sq_le_sq _ (mul_nonneg (mass_nn _) (size_nn _))
  rw [size_sq,mul_pow,size_sq,square_eq (f*g),star_mul,
    show star g * star f * (f*g) = star f * (f * (star g * g)) by ac_rfl]
  apply (le_abs_self _).trans
  apply (conv_sup (star f) _ (conv_sup f _ (autocorr_bound g)) _).trans_eq
  rw [mass_star,sq,mul_assoc]

lemma shift_size (f : Density) (s : ℝ) : size (shift f s) = size f :=
  congrArg Real.sqrt (integral_add_right_eq_self (fun x => f.val x ^ 2) s)

lemma diff_val (f : Density) (s x : ℝ) : (diff f s).val x = f.val (x+s) - f.val x := rfl

lemma diff_mul (f g : Density) (s : ℝ) : diff (f*g) s = f * diff g s := by
  rw [diff,diff,shift_mul,mul_sub]

lemma diff_sub (f g : Density) (s : ℝ) : diff (f-g) s = diff f s - diff g s := by
  ext x
  simp only [diff_val,Submodule.coe_sub,Pi.sub_apply]
  ring

lemma diff_add (f g : Density) (s : ℝ) : diff (f+g) s = diff f s + diff g s := by
  ext x
  simp only [diff_val,Submodule.coe_add,Pi.add_apply]
  ring

lemma diff_star (f : Density) (s : ℝ) :
    diff (star f) s = -shift (star (diff f s)) s := by
  ext x
  change f.val (-(x+s)) - f.val (-x) = -(f.val (-(x+s)+s)-f.val (-(x+s)))
  rw [show -(x+s)+s = -x by ring,neg_sub]

lemma diff_apply (F : Operator) (f : Density) (s : ℝ) :
    diff (applyD F f) s = applyD F (diff f s) := by
  rw [diff,diff,applyD_shift,applyD_sub]

lemma size_diff (f : Density) (s : ℝ) : size (diff f s) = √(changeSq f.val s) := rfl

lemma mul_bound (f g : Density) (x : ℝ) : |(f*g).val x| ≤ size f * size g := by
  have h := cauchy (lp f) (lp (pin g x))
  have he : square volume (pin g x).val = square volume g.val :=
    integral_sub_left_eq_self (fun y => g.val y ^ 2) volume x
  rw [he] at h
  exact h

end Density

lemma curve_change {R : ℝ → ℝ} (r : Resolvent h R) (s : ℝ) :
    √(changeSq h s) ≤ 2 * √(changeSq R s) := by
  have he : curve r.curve = echo r - curve r.curve * echo r :=
    eq_sub_iff_add_eq.mpr (density_identity r).symm
  have hm : Density.mass (curve r.curve) = area h := by
    change (∫ x, |h x|) = _
    simp_rw [abs_of_nonneg (r.curve.nn _),PastMap.curve_total r.curve]
  change Density.size (Density.diff (curve r.curve) s) ≤ 2 * Density.size (Density.diff (echo r) s)
  rw [he,Density.diff_sub,Density.diff_mul,two_mul]
  apply (Density.triangle_sub _ _).trans
  apply add_le_add le_rfl
  exact (Density.young _ _).trans (mul_le_of_le_one_left (Density.size_nn _)
    (hm.trans_le r.curve.subcrit.le))

end Filters

namespace Filters
open Density

/-- Phase filters whose density has a small full-line increment. -/
structure Controlled (s K : ℝ) (F : Operator) : Prop where
  phase : IsPhase F
  fst : F.toProd.1 = 1
  inc : size (diff F.toProd.2 s) ≤ K

namespace Controlled
variable {s K L : ℝ} {F G : Operator}

lemma mono (hf : Controlled s K F) (h : K ≤ L) :
    Controlled s L F := ⟨hf.phase,hf.fst,hf.inc.trans h⟩

lemma one (s : ℝ) : Controlled s 0 1 := by
  have he : diff 0 s = 0 := by ext x; simp [diff_val]
  exact ⟨by simp [IsPhase],rfl,by rw [Unitization.snd_one,he,zero_size]⟩

lemma mul (hf : Controlled s K F) (hg : Controlled s L G) :
    Controlled s (K+L) (F*G) := by
  refine ⟨hf.phase.mul hg.phase,by simp [hf.fst,hg.fst],?_⟩
  have he : (F*G).toProd.2 = F.toProd.2 + applyD F G.toProd.2 := by
    rw [Unitization.snd_mul,hg.fst,one_smul,add_comm (_ • _),add_assoc,applyD]
  rw [he,diff_add,diff_apply]
  apply (triangle _ _).trans
  unfold size
  rw [spatial_isometry hf.phase]
  exact add_le_add hf.inc hg.inc

lemma reflect (hf : Controlled s K F) : Controlled s K (star F) := by
  refine ⟨by unfold IsPhase; rw [star_star,mul_comm]; exact hf.phase,
    by rw [Unitization.fst_star,hf.fst,star_one],?_⟩
  rw [Unitization.snd_star,diff_star,size_neg,shift_size,size_star]
  exact hf.inc

lemma pow (hf : Controlled s K F) (n : ℕ) : Controlled s (n*K) (F^n) := by
  induction n with
  | zero => simpa using one s
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul hf

lemma integer {u : Operatorˣ} (hf : Controlled s K u.val)
    (hstar : star u = u⁻¹) (i : ℤ) : Controlled s (i.natAbs*K) (u^i).val := by
  cases i with
  | ofNat n => simpa using hf.pow n
  | negSucc n =>
    have he : star u.val = (u⁻¹).val := congrArg Units.val hstar
    simpa [he,zpow_negSucc,inv_pow] using hf.reflect.pow (n+1)

lemma phase_control {R : ℝ → ℝ} (r : Resolvent h R) (s : ℝ) :
    Controlled s (4 * √(changeSq R s)) (Filters.phase r).val := by
  let f := curve r.curve
  let g := star (echo r)
  have hm : mass f ≤ 1 := by
    change (∫ x, |h x|) ≤ 1
    simp_rw [abs_of_nonneg (r.curve.nn _),PastMap.curve_total r.curve]
    exact r.curve.subcrit.le
  refine ⟨IsPhase.of_unit (phase_reflect r),by simp [phase_form,A,S],?_⟩
  have he : (Filters.phase r).val.toProd.2 = g - f - f*g := by
    rw [phase_form,Unitization.snd_mul]
    simp [A,S,g,f,sub_eq_add_neg]
  have hg : size (diff g s) = √(changeSq R s) := by
    rw [diff_star,size_neg,shift_size,size_star]; rfl
  rw [he,diff_sub,diff_sub,diff_mul]
  apply (triangle_sub _ _).trans
  have hi := (young f (diff g s)).trans (mul_le_of_le_one_left (size_nn _) hm)
  have hc : size (diff f s) ≤ 2 * √(changeSq R s) := curve_change r s
  linarith only [hi,hc,hg,triangle_sub (diff g s) (diff f s)]

end Controlled

variable {R Q : ℝ → ℝ} {r : Resolvent h R} {q : Resolvent g Q}

def basic (r : Resolvent h R) (q : Resolvent g Q) (i : ℤ) (a : Bool) : Operator :=
  ((rotation r q)^i).val * if a then (phase r).val else 1

lemma basic_control (r : Resolvent h R) (q : Resolvent g Q) (s : ℝ) (i : ℤ) (a : Bool) :
    Controlled s ((i.natAbs+1 : ℝ) * (4*(√(changeSq R s)+√(changeSq Q s)))) (basic r q i a) := by
  have hr := Controlled.phase_control r s
  have hq := Controlled.phase_control q s
  have hu : Controlled s (4*(√(changeSq R s)+√(changeSq Q s))) (rotation r q).val := by
    have he : star (phase r).val = ((phase r)⁻¹).val := congrArg Units.val (phase_reflect r)
    rw [rotation,Units.val_mul,← he]
    exact (hq.mul hr.reflect).mono (by linarith)
  rw [basic,add_mul,one_mul]
  apply (hu.integer (rotation_reflect r q) i).mul
  split
  · exact hr.mono (by linarith [Real.sqrt_nonneg (changeSq Q s)])
  · exact (Controlled.one s).mono (by positivity)

lemma Match.basic_bound {p e b : ℝ} {t : ℕ → ℝ} (d : Match P B P' B' r q p e b t)
    (n : ℕ) {L : ℝ} (hL : 1 ≤ L)
    (hs : √(total P B P' B' r q b (t n)) = 1 / L^80)
    {i : ℤ} (hi : i.natAbs ≤ 8 * ⌈L^3⌉₊) (a : Bool) :
    Controlled (t n) (136 * √b⁻¹ / L^77) (basic r q i a) := by
  have hp : 0 < L := by linarith
  have hi' : (i.natAbs : ℝ) ≤ 8 * (⌈L^3⌉₊ : ℝ) := by exact_mod_cast hi
  have ht : (i.natAbs : ℝ)+1 ≤ 17 * L^3 := by
    linarith [one_le_pow₀ hL (n := 3),Nat.ceil_lt_add_one (show 0 ≤ L^3 by positivity)]
  have hv := d.spatial n
  rw [hs] at hv
  apply (basic_control r q _ i a).mono
  calc
    _ ≤ 17 * L^3 * (4 * (2 * √b⁻¹ * (1/L^80))) := by gcongr
    _ = _ := by field_simp; ring

end Filters

namespace Filters
open Density

variable {R Q : ℝ → ℝ} {r : Resolvent h R} {q : Resolvent g Q}

lemma pin_size (f : Density) (x : ℝ) : size (pin f x) = size f :=
  congrArg Real.sqrt (integral_sub_left_eq_self (fun y => f.val y ^ 2) volume x)

lemma size_smul (a : ℝ) (f : Density) : size (a • f) = |a| * size f := by
  change √(∫ y, (a*f.val y)^2) = _
  simp_rw [mul_pow,integral_const_mul,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq_eq_abs]
  rfl

lemma size_sum {ι : Type*} (u : Finset ι) (f : ι → Density) :
    size (∑ i ∈ u, f i) ≤ ∑ i ∈ u, size (f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [zero_size]
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (triangle _ _).trans (add_le_add le_rfl ih)

def probe (F : Operator) (s x : ℝ) := pin (diff F.toProd.2 s) x

lemma probe_eq (F : Operator) (s x : ℝ) :
    probe F s x = pin F.toProd.2 (x+s) - pin F.toProd.2 x := by
  ext y
  change F.toProd.2.val (x-y+s) - F.toProd.2.val (x-y) =
    F.toProd.2.val (x+s-y) - F.toProd.2.val (x-y)
  rw [show x-y+s = x+s-y by ring]

variable [IsProbabilityMeasure P]

lemma intensity_add (hB : IsStationaryBackground P B) (r : Resolvent h R)
    (f g : Density) :
    ∀ᵐ ω ∂P, pairing (intensity r B) (f+g).val ω =
      pairing (intensity r B) f.val ω + pairing (intensity r B) g.val ω := by
  rw [intensity_eq]
  filter_upwards [action_dual hB (S r) f,action_dual hB (S r) g] with ω hf hg
  unfold pairing
  rw [← integral_add hf.1 hg.1]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_add _ _ _)

lemma intensity_sub (hB : IsStationaryBackground P B) (r : Resolvent h R)
    (f g : Density) :
    ∀ᵐ ω ∂P, pairing (intensity r B) (f-g).val ω =
      pairing (intensity r B) f.val ω - pairing (intensity r B) g.val ω := by
  filter_upwards [intensity_add hB r (f-g) g] with ω hh
  rw [sub_add_cancel] at hh
  exact eq_sub_iff_add_eq.mpr hh.symm

lemma intensity_sum {ι : Type*} (hB : IsStationaryBackground P B) (r : Resolvent h R)
    (u : Finset ι) (f : ι → Density) :
    ∀ᵐ ω ∂P, pairing (intensity r B) (∑ i ∈ u, f i).val ω =
      ∑ i ∈ u, pairing (intensity r B) (f i).val ω := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [pairing]
  | @insert i u hi ih =>
    filter_upwards [ih,intensity_add hB r (f i) (∑ j ∈ u, f j)] with ω he ha
    rw [Finset.sum_insert hi,Finset.sum_insert hi,ha,he]

lemma probe_inc (hB : IsStationaryBackground P B) (r : Resolvent h R)
    (F : Operator) (s x : ℝ) :
    ∀ᵐ ω ∂P, inc B r F s x ω = F.toProd.1 * (intensity r B ω (x+s) - intensity r B ω x)
      + pairing (intensity r B) (probe F s x).val ω := by
  filter_upwards [applied hB F (S r) (x+s),applied hB F (S r) x,
    intensity_sub hB r (pin F.toProd.2 (x+s)) (pin F.toProd.2 x)] with ω ha hb hc
  rw [inc,ha,hb,probe_eq,hc,intensity_eq]
  ring

lemma probe_sub (hB : IsStationaryBackground P B) (r : Resolvent h R)
    {F G : Operator} (ha : F.toProd.1 = G.toProd.1) (s x : ℝ) :
    ∀ᵐ ω ∂P, pairing (intensity r B) (probe F s x - probe G s x).val ω =
      inc B r F s x ω - inc B r G s x ω := by
  filter_upwards [probe_inc hB r F s x,probe_inc hB r G s x,
    intensity_sub hB r (probe F s x) (probe G s x)] with ω h1 h2 h3
  rw [h3,h1,h2,ha,add_sub_add_left_eq_sub]

variable {ι : Type*}

/-- A common signed test, valid for the same combination in either model. -/
def commonTest (u : Finset ι) (c x : ι → ℝ) (F G : ι → Operator) (s : ℝ) :=
  ∑ i ∈ u, c i • (probe (F i) s (x i) - probe (G i) s (x i))

lemma commonTest_eq (hB : IsStationaryBackground P B) (r : Resolvent h R)
    (u : Finset ι) (c x : ι → ℝ) (F G : ι → Operator) (s : ℝ)
    (ha : ∀ i ∈ u, (F i).toProd.1 = (G i).toProd.1) :
    ∀ᵐ ω ∂P, pairing (intensity r B) (commonTest u c x F G s).val ω =
      ∑ i ∈ u, c i * (inc B r (F i) s (x i) ω - inc B r (G i) s (x i) ω) := by
  let f i := probe (F i) s (x i) - probe (G i) s (x i)
  have hh : ∀ᵐ ω ∂P, ∀ i ∈ u, pairing (intensity r B) (f i).val ω =
      inc B r (F i) s (x i) ω - inc B r (G i) s (x i) ω :=
    (ae_ball_iff u.countable_toSet).mpr fun i hi => probe_sub hB r (ha i hi) _ _
  filter_upwards [hh,intensity_sum hB r u (fun i => c i • f i)] with ω he hu
  refine hu.trans (Finset.sum_congr rfl fun i hi => ?_)
  rw [pair_scale,he i hi]

omit [IsProbabilityMeasure P] in
lemma commonTest_size (u : Finset ι) (c x : ι → ℝ) (F G : ι → Operator) {s K : ℝ}
    (hF : ∀ i ∈ u, Controlled s K (F i)) (hG : ∀ i ∈ u, Controlled s K (G i)) :
    size (commonTest u c x F G s) ≤ (∑ i ∈ u, |c i|) * (2*K) := by
  rw [commonTest,Finset.sum_mul]
  apply (size_sum _ _).trans
  refine Finset.sum_le_sum fun i hi => ?_
  rw [size_smul,two_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (triangle_sub _ _).trans
  rw [probe,probe,pin_size,pin_size]
  exact add_le_add (hF i hi).inc (hG i hi).inc

end Filters

namespace Filters
open Density

variable {m : ℕ} {M : ℝ}

lemma weighted_power (f : Density) (X : ℝ → ℝ) (hm : 0 < m)
    (ha : Integrable (fun x => |X x| * |f.val x|) volume)
    (hb : Integrable (fun x => |X x| ^ m * |f.val x|) volume) :
    |∫ x, X x * f.val x| ^ m * mass f ≤
      (2*mass f)^m * ∫ x, |X x| ^ m * |f.val x| := by
  let A := ∫ x, |X x| * |f.val x|
  let C := mass f
  have hc := mass_nn f
  have hn : 0 ≤ A := integral_nonneg fun x => by positivity
  have h := integral_mono (ha.const_mul (A^(m-1)*(2*C)))
    (((int f).abs.const_mul (A^m)).add (hb.const_mul ((2*C)^m))) (fun x => by
      have h1 := mul_le_mul_of_nonneg_right
        (Transfer.young hn (mul_nonneg (show 0 ≤ 2*C by unfold C; positivity)
          (abs_nonneg (X x))) hm) (abs_nonneg (f.val x))
      simp only [Pi.add_apply,mul_pow] at *
      linarith only [h1])
  rw [integral_add' ((int f).abs.const_mul _) (hb.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul] at h
  change A^(m-1)*(2*C)*A ≤ A^m * C + _ at h
  rw [mul_right_comm,← pow_succ,Nat.sub_add_cancel hm] at h
  have hle : |∫ x, X x * f.val x| ≤ A := by
    apply abs_integral_le_integral_abs.trans_eq
    simp only [abs_mul,A]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hle m) hc).trans
    (by unfold C at h; linarith only [h])

lemma lp_power {X : Ω → ℝ} (hm : 0 < m) (hx : AEStronglyMeasurable X P) :
    lpNorm X m P ^ m = ∫ ω, |X ω| ^ m ∂P := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp) hx]
  simp only [ENNReal.toReal_natCast,Real.rpow_natCast,Real.norm_eq_abs]
  exact Real.rpow_inv_natCast_pow (integral_nonneg fun _ => by positivity) hm.ne'

variable [IsProbabilityMeasure P] {X : Ω → ℝ → ℝ}

lemma pair_moment (hm : 0 < m) (hx : Measurable (Function.uncurry X))
    (hi : ∀ᵐ x : ℝ, Integrable (fun ω => |X ω x| ^ m) P ∧ (∫ ω, |X ω x| ^ m ∂P) = M)
    (f : Density) :
    (∫ ω, |pairing X f.val ω| ^ m ∂P) ≤ (2 * mass f)^m * M := by
  let Y (p : Ω × ℝ) := |X p.1 p.2| ^ m * |f.val p.2|
  have hY : Integrable Y (P.prod volume) := by
    have hy : Measurable Y := (hx.abs.pow_const m).mul ((meas f).comp measurable_snd).abs
    rw [integrable_prod_iff' hy.aestronglyMeasurable]
    constructor
    · filter_upwards [hi] with x h
      exact h.1.mul_const |f.val x|
    apply ((int f).abs.const_mul M).congr
    filter_upwards [hi] with x h
    change M * |f.val x| = ∫ ω, ‖|X ω x| ^ m * |f.val x|‖ ∂P
    simp_rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_abs,integral_mul_const,h.2]
  have he : (∫ ω, ∫ x, Y (ω,x) ∂volume ∂P) = M * mass f := by
    rw [integral_integral_swap (f := fun ω x => Y (ω,x)) hY,mass,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hi] with x h
    simp only [Y,integral_mul_const,h.2]
  rcases (mass_nn f).eq_or_lt with h|h
  · have hz := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg (f.val x))
      (int f).abs).mp h.symm
    have hz' (ω : Ω) : pairing X f.val ω = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hz] with x hx'
      rw [Pi.zero_apply,abs_eq_zero] at hx'
      simp [hx']
    simp [hz',← h,hm.ne']
  apply le_of_mul_le_mul_right _ h
  have hh : (fun ω => |pairing X f.val ω|^m * mass f) ≤ᵐ[P]
      fun ω => (2 * mass f)^m * ∫ x, Y (ω,x) := by
    filter_upwards [hY.prod_right_ae] with ω hω
    by_cases ha : Integrable (fun x => X ω x * f.val x) volume
    · have hh := ha.abs
      simp only [abs_mul] at hh
      exact weighted_power f (X ω) hm hh hω
    rw [pairing,integral_undef ha,abs_zero,zero_pow hm.ne',zero_mul]
    exact mul_nonneg (by positivity) (integral_nonneg fun x => by unfold Y; positivity)
  have hle := integral_mono_of_nonneg (ae_of_all _ fun ω => by dsimp; positivity)
    (hY.integral_prod_left.const_mul _) hh
  rw [integral_mul_const,integral_const_mul,he,← mul_assoc] at hle
  exact hle

end Filters

namespace Filters
open Density

variable {m : ℕ} {R : ℝ → ℝ} {s x : ℝ} {F G : Operator}

def stream (B : Ω → ℝ → ℝ) (r : Resolvent h R) (F : Operator) (s : ℝ) (ω : Ω) (x : ℝ) :=
  inc B r F s x ω

lemma measurable_stream (hB : IsStationaryBackground P B) (r : Resolvent h R)
    (F : Operator) (s : ℝ) : Measurable (Function.uncurry (stream B r F s)) :=
  ((measurable_action hB (F*S r)).comp
    (measurable_fst.prodMk (measurable_snd.add_const s))).sub (measurable_action hB _)

lemma measurable_inc (hB : IsStationaryBackground P B) (r : Resolvent h R)
    (F : Operator) (s x : ℝ) : Measurable (inc B r F s x) :=
  (measurable_at hB _ _).sub (measurable_at hB _ _)

variable [IsProbabilityMeasure P]

lemma inc_product (hB : IsStationaryBackground P B) (r : Resolvent h R)
    (F G : Operator) (s x : ℝ) :
    ∀ᵐ ω ∂P, inc B r (F*G) s x ω = F.toProd.1 * inc B r G s x ω +
      pairing (stream B r G s) (pin F.toProd.2 x).val ω := by
  let Y := action B (G*S r)
  let f := F.toProd.2
  filter_upwards [applied hB F (G*S r) (x+s),applied hB F (G*S r) x,
    action_dual hB (G*S r) (pin f (x+s)),action_dual hB (G*S r) (pin f x)] with ω h1 h2 h3 h4
  have hi : Integrable (fun y => Y ω (y+s) * f.val (x-y)) volume := by
    apply (h3.1.comp_add_right s).congr
    exact ae_of_all _ fun y => by
      change Y ω (y+s) * f.val (x+s-(y+s)) = _
      rw [add_sub_add_right_eq_sub]
  have he : pairing (stream B r G s) (pin f x).val ω =
      pairing Y (pin f (x+s)).val ω - pairing Y (pin f x).val ω := by
    change (∫ y, (Y ω (y+s)-Y ω y) * f.val (x-y)) = _
    simp_rw [sub_mul]
    have hj : Integrable (fun y => Y ω y * f.val (x-y)) volume := h4.1
    rw [integral_sub hi hj]
    refine congrArg (· - pairing Y (pin f x).val ω) ?_
    rw [pairing,← integral_add_right_eq_self (fun y => Y ω y * (pin f (x+s)).val y) s]
    exact integral_congr_ae (ae_of_all _ fun y => by
      change _ = Y ω (y+s) * f.val (x+s-(y+s))
      rw [add_sub_add_right_eq_sub])
  rw [inc,mul_assoc,h1,h2,he,inc]
  unfold Y f
  ring

lemma inc_stationary (hB : IsStationaryBackground P B) (r : Resolvent h R)
    (hs : Ready P B F s 0) (hx : Ready P B F s x) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ ω, f (inc B r F s x ω) ∂P) = ∫ ω, f (inc B r F s 0 ω) ∂P := by
  have hh : Ready P (translate B x) F s 0 := by
    rcases hx with h|⟨h1,h2⟩
    · exact .inl h
    right
    constructor <;> apply RateTime.shift
    · rwa [zero_add]
    · rwa [zero_add,add_comm]
  have h := filter_stationary hB r (fun _ : Fin 1 => F) s x (fun _ => 0)
    (fun _ => hs) (fun _ => hh)
  simp only [zero_add] at h
  have hm : Measurable (fun v : Fin 1 → ℝ => f (v 0)) := hf.comp (measurable_pi_apply _)
  have hy (a : ℝ) : Measurable (fun ω (_ : Fin 1) => inc B r F s a ω) :=
    Measurable.of_eval fun _ => measurable_inc hB r F s a
  have he := integral_map (μ := P) (hy 0).aemeasurable hm.aestronglyMeasurable
  rw [h,integral_map (hy x).aemeasurable hm.aestronglyMeasurable] at he
  exact he

lemma inc_pair_moment (hB : IsStationaryBackground P B) (r : Resolvent h R) (hm : 0 < m)
    (hi : ∀ᵐ x : ℝ, Integrable (fun ω => B ω x ^ m) P)
    (hs : Ready P B G s 0) (f : Density) :
    (∫ ω, |pairing (stream B r G s) f.val ω| ^ m ∂P) ≤
      (2 * mass f)^m * ∫ ω, |inc B r G s 0 ω| ^ m ∂P := by
  apply pair_moment hm (measurable_stream hB r G s) _ f
  filter_upwards [ae_rate_time hB,(measurePreserving_add_right volume s).quasiMeasurePreserving.ae
    (ae_rate_time hB)] with x hx hy
  have hx' : Ready P B G s x := .inr ⟨hx,hy⟩
  refine ⟨?_,inc_stationary hB r hs hx' (fun u => |u|^m) (by fun_prop)⟩
  simpa only [Real.norm_eq_abs,stream] using (inc_lp hB hm hi r hx').integrable_norm_pow hm.ne'

end Filters

namespace Filters
open Density

variable {m : ℕ} {R Q : ℝ → ℝ} {s x e b p : ℝ} {F G : Operator}
variable {r : Resolvent h R} {q : Resolvent g Q}

def cost (F : Operator) := |F.toProd.1| + 2 * mass F.toProd.2

lemma cost_nn (F : Operator) : 0 ≤ cost F :=
  add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (mass_nn _))

lemma norm_congr {X Y : Ω → ℝ} (h : X =ᵐ[P] Y) (p : ENNReal) :
    lpNorm X p P = lpNorm Y p P := congrArg ENNReal.toReal (eLpNorm_congr_ae h)

lemma norm_scale (X : Ω → ℝ) (a : ℝ) (p : ENNReal) (P : Measure Ω) :
    lpNorm (fun ω => a * X ω) p P = |a| * lpNorm X p P := by
  change lpNorm (a • X) p P = _
  rw [lpNorm_const_smul]
  rfl

variable [IsProbabilityMeasure P]

lemma fixed_norm (hB : IsStationaryBackground P B) (r : Resolvent h R) (hm : 0 < m)
    (hi : ∀ᵐ x : ℝ, Integrable (fun ω => B ω x ^ m) P)
    (hs : Ready P B G s 0) (F : Operator) :
    lpNorm (inc B r (F*G) s 0) m P ≤ cost F * lpNorm (inc B r G s 0) m P := by
  let f := pin F.toProd.2 0
  let Y := pairing (stream B r G s) f.val
  let X := inc B r G s 0
  have hx := inc_lp hB hm hi r hs
  have he : inc B r (F*G) s 0 =ᵐ[P] ((fun ω => F.toProd.1 * X ω) + Y) :=
    inc_product hB r F G s 0
  have hy : AEStronglyMeasurable Y P := by
    apply ((measurable_inc hB r (F*G) s 0).aestronglyMeasurable.sub
      (hx.const_mul F.toProd.1).aestronglyMeasurable).congr
    filter_upwards [he] with ω hω
    rw [Pi.sub_apply,hω,Pi.add_apply,add_sub_cancel_left]
  have hM : mass f = mass F.toProd.2 :=
    integral_sub_left_eq_self (fun y => |F.toProd.2.val y|) volume 0
  rw [norm_congr he,cost,add_mul]
  apply (lpNorm_add_le (hx.const_mul _) (by exact_mod_cast hm : 1 ≤ (m : ENNReal))).trans
  rw [norm_scale,← hM]
  apply add_le_add le_rfl
  apply le_of_pow_le_pow_left₀ hm.ne'
    (mul_nonneg (mul_nonneg (by norm_num) (mass_nn _)) lpNorm_nonneg)
  rw [lp_power hm hy,mul_pow,lp_power hm hx.aestronglyMeasurable]
  exact inc_pair_moment hB r hm hi hs f

omit [MeasurableSpace Ω] in
lemma inc_scaled (B : Ω → ℝ → ℝ) (r : Resolvent h R) (F : Operator) (s x a : ℝ) (ω : Ω) :
    inc B r (a • F) s x ω = a * inc B r F s x ω := by
  have he y : action B (a • (F*S r)) ω y = a * action B (F*S r) ω y := by
    change a * (F*S r).toProd.1 * B ω y +
      pairing B (a • pin (F*S r).toProd.2 y).val ω = _
    rw [pair_scale,action,smooth,mul_add,mul_assoc]
  rw [inc,smul_mul_assoc,he,he,← mul_sub]
  rfl

lemma phase_norm (hB : IsStationaryBackground P B) (r : Resolvent h R)
    (q : Resolvent g Q) (he : ∀ x, 0 < x → g x = p*h x) (hm : 0 < m)
    (hi : ∀ᵐ x : ℝ, Integrable (fun ω => B ω x ^ m) P) (s : ℝ) :
    lpNorm (inc B q (1 - (phase q).val) s 0) m P ≤
      (|p| * cost (star (A r.curve) * star (S q))) *
        lpNorm (inc B q (1 - (phase r).val) s 0) m P := by
  have hs : Ready P B (1 - (phase r).val) s 0 := .inl (by simp [phase_form,A,S])
  let H := star (A r.curve) * star (S q)
  let G := 1 - (phase r).val
  have hh : inc B q (1 - (phase q).val) s 0 = (fun ω => p * inc B q (H*G) s 0 ω) := by
    rw [phase_transfer r q he]
    exact funext (inc_scaled B q (H*G) s 0 p)
  rw [hh,norm_scale,mul_assoc |p|]
  exact mul_le_mul_of_nonneg_left (fixed_norm hB q hm hi hs H) (abs_nonneg p)

end Filters

namespace Filters

variable {R Q : ℝ → ℝ} {s e b p L K : ℝ} {F G : Operator} {j : ℕ}
variable {r : Resolvent h R} {q : Resolvent g Q}

omit [MeasurableSpace Ω] in
lemma inc_one (B : Ω → ℝ → ℝ) (r : Resolvent h R) (s : ℝ) :
    inc B r 1 s 0 = delta (intensity r B) s := by
  funext ω; simp [inc,delta,intensity_eq]

variable [IsProbabilityMeasure P]

lemma inc_sub (hB : IsStationaryBackground P B) (r : Resolvent h R)
    (F G : Operator) (s x : ℝ) :
    ∀ᵐ ω ∂P, inc B r (F-G) s x ω = inc B r F s x ω - inc B r G s x ω := by
  have he y : ∀ᵐ ω ∂P, action B (F*S r) ω y =
      action B ((F-G)*S r) ω y + action B (G*S r) ω y := by
    simpa only [← add_mul,sub_add_cancel] using action_sum hB ((F-G)*S r) (G*S r) y
  filter_upwards [he (x+s),he x] with ω ha hb
  simp only [inc,ha,hb]
  ring

lemma reflect_delta (hB : IsBackground P B) (r : Resolvent h R)
    (h0 : Good P B 0) (hs : Good P B s) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ ω, f (-inc B r (phase r).val s 0 ω) ∂P) =
      ∫ ω, f (delta (intensity r B) s ω) ∂P := by
  have hr : Ready P B 1 s 0 := .inr ⟨h0.1,by rw [zero_add]; exact hs.1⟩
  have h := filter_reflection hB r (fun _ : Fin 1 => 1) s (fun _ => 0)
    (fun _ => hr) (fun _ => h0.back_ready hs _)
  simp only [star_one,mul_one,neg_zero] at h
  have hm : Measurable (fun v : Fin 1 → ℝ => f (v 0)) := hf.comp (measurable_pi_apply _)
  have hx : Measurable (fun ω (_ : Fin 1) => inc B r 1 s 0 ω) :=
    Measurable.of_eval fun _ => measurable_inc hB.1 r 1 s 0
  have hy : Measurable (fun ω (_ : Fin 1) => -inc B r (phase r).val s 0 ω) :=
    Measurable.of_eval fun _ => (measurable_inc hB.1 r _ s 0).neg
  have he := integral_map (μ := P) hx.aemeasurable hm.aestronglyMeasurable
  rw [h,integral_map hy.aemeasurable hm.aestronglyMeasurable,inc_one] at he
  exact he

lemma power_integrable {X : Ω → ℝ} (hx : MemLp X 256 P) (hj : j ≤ 256) :
    Integrable (fun ω => X ω ^ j) P := by
  have hi := hx.mono_exponent (p := (j : ENNReal)) (by exact_mod_cast hj)
  exact hi.integrable_norm_pow'.mono' (hx.aestronglyMeasurable.pow _) (ae_of_all _ fun _ =>
    (norm_pow _ _).le)

def fourthMoment (P : Measure Ω) (B : Ω → ℝ → ℝ) (r : Resolvent h R)
    (F : Operator) (s : ℝ) := ∫ ω, inc B r (1-F) s 0 ω ^ 4 ∂P

omit [IsProbabilityMeasure P] in
lemma fourth_norm (hB : IsStationaryBackground P B) (r : Resolvent h R)
    (F : Operator) (s : ℝ) :
    fourthMoment P B r F s = lpNorm (inc B r (1-F) s 0) 4 P ^ 4 := by
  simpa only [fourthMoment,Nat.cast_ofNat,Even.pow_abs (by decide : Even 4)] using
    (lp_power (by decide : 0 < 4) (P := P)
      (measurable_inc hB r (1-F) s 0).aestronglyMeasurable).symm

lemma Model.fourth_transfer (d : Model P B q e b) (r : Resolvent h R)
    (he : ∀ x, 0 < x → g x = p*h x) (s : ℝ) :
    fourthMoment P B q (phase q).val s ≤
      (|p| * cost (star (A r.curve) * star (S q)))^4 * fourthMoment P B q (phase r).val s := by
  have hi : ∀ᵐ x : ℝ, Integrable (fun ω => B ω x ^ 4) P := by
    filter_upwards [ae_rate_time d.bg.1] with x hx
    apply power_integrable _ (by decide)
    simpa using rate_lp d.bg.1 (by decide : 0 < 256) d.moment hx
  have hh := phase_norm d.bg.1 r q he (by decide : 0 < 4) hi s
  rw [fourth_norm d.bg.1,fourth_norm d.bg.1,← mul_pow]
  exact pow_le_pow_left₀ lpNorm_nonneg (by simpa using hh) 4

end Filters

namespace Filters
variable {R : ℝ → ℝ} {s e b L K : ℝ} {j : ℕ}
variable {r : Resolvent h R}
variable [IsProbabilityMeasure P]

lemma Model.high_bound (d : Model P B r e b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s, RateTime P B s →
      (∫ ω, |delta (intensity r B) s ω| ^ 256 ∂P) ≤ M := by
  let X := intensity r B
  let A := lpNorm (fun ω => X ω 0) 256 P
  have ha : 0 ≤ A := lpNorm_nonneg
  refine ⟨(A+A)^256,by positivity,fun s hs => ?_⟩
  have hl (f : Ω → ℝ) (hf : MemLp f 256 P) :
      lpNorm f 256 P ^ 256 = ∫ ω, |f ω| ^ 256 ∂P := by
    simpa using lp_power (by decide : 0 < 256) hf.aestronglyMeasurable
  have he : lpNorm (fun ω => X ω s) 256 P ≤ A := by
    apply le_of_pow_le_pow_left₀ (by decide : (256 : ℕ) ≠ 0) ha
    unfold A X
    rw [hl _ (d.lp256 hs),hl _ (d.lp256 d.start)]
    have ht : RateTime P B (0+s) := by rwa [zero_add]
    simpa only [zero_add] using (shift_mu d.bg.1 r d.start d.start ht ht
      (f := fun x _ => |x|^256) (measurable_fst.abs.pow_const _)).symm.le
  rw [← hl _ (d.increment_lp hs)]
  apply pow_le_pow_left₀ lpNorm_nonneg
  exact (lpNorm_sub_le (g := fun ω => X ω 0) (d.lp256 hs) (by norm_num)).trans
    (add_le_add he le_rfl)

lemma Model.odd_estimate (d : Model P B r e b) (h0 : Good P B 0) (hs : Good P B s)
    (hL : 1 ≤ L) (hj : 3 ≤ j) (hk : j ≤ 11) (ho : Odd j) :
    2 * L^161 * |∫ ω, delta (intensity r B) s ω ^ j ∂P| ≤
      22 * L^160 * square P (delta (intensity r B) s) +
      11 * L^198 * fourthMoment P B r (phase r).val s +
      4 * (∫ ω, |delta (intensity r B) s ω| ^ 256 ∂P) := by
  let X := delta (intensity r B) s
  let Y := inc B r (phase r).val s 0
  have hx : MemLp X 256 P := d.increment_lp hs.1
  have hy : MemLp Y 256 P := by
    have hr : Ready P B (phase r).val s 0 := .inr ⟨h0.1,by rw [zero_add]; exact hs.1⟩
    simpa only [Nat.cast_ofNat] using inc_lp d.bg.1 (by decide : 0 < 256) d.moment r hr
  have hodd : (∫ ω, Y ω ^ j ∂P) = -(∫ ω, X ω ^ j ∂P) := by
    have hh := reflect_delta d.bg r h0 hs (fun u => u^j) (by fun_prop)
    simp only [ho.neg_pow, integral_neg] at hh
    exact neg_eq_iff_eq_neg.mp hh
  have hv : fourthMoment P B r (phase r).val s = ∫ ω, (X ω - Y ω)^4 ∂P := by
    unfold fourthMoment
    apply integral_congr_ae
    filter_upwards [inc_sub d.bg.1 r 1 (phase r).val s 0] with ω he
    rw [he,inc_one]
  have h2 : (∫ ω, Y ω ^ 2 ∂P) = ∫ ω, X ω ^ 2 ∂P := by
    refine Eq.trans ?_ (reflect_delta d.bg r h0 hs (fun u => u^2) (by fun_prop))
    exact integral_congr_ae (ae_of_all _ fun ω => (neg_sq (Y ω)).symm)
  have h256 : (∫ ω, |Y ω| ^ 256 ∂P) = ∫ ω, |X ω| ^ 256 ∂P := by
    simpa only [abs_neg] using reflect_delta d.bg r h0 hs (fun u => |u|^256) (by fun_prop)
  have habs {Z : Ω → ℝ} (hz : MemLp Z 256 P) : Integrable (fun ω => |Z ω| ^ 256) P := by
    simp only [Even.pow_abs (by decide : Even 256)]
    exact power_integrable hz le_rfl
  have h := Cutoff.odd_increment hL hj hk (power_integrable hx (by omega))
    (power_integrable hy (by omega)) (power_integrable hx (by decide))
    (power_integrable hy (by decide)) (power_integrable (hx.sub hy) (by decide))
    (habs hx) (habs hy) hodd
  rw [h2,h256] at h
  rw [hv,square]
  exact h.trans_eq (by simp only [X]; ring)

end Filters

namespace Filters

def cutoff (u : ℝ) := u⁻¹ ^ (160 : ℝ)⁻¹

lemma cutoff_pos {u : ℝ} (h : 0 < u) : 0 < cutoff u := by
  unfold cutoff; positivity

lemma cutoff_eq {u : ℝ} (h : 0 < u) : cutoff u ^ 160 = u⁻¹ := by
  unfold cutoff
  exact_mod_cast Real.rpow_inv_natCast_pow (inv_nonneg.mpr h.le) (by decide : (160:ℕ) ≠ 0)

lemma cutoff_sqrt {u : ℝ} (h : 0 < u) : √u = 1 / cutoff u ^ 80 := by
  have hp := cutoff_pos h
  rw [Real.sqrt_eq_iff_eq_sq h.le (by positivity),div_pow,one_pow,← pow_mul,
    show 80*2 = 160 by rfl,cutoff_eq h,one_div,inv_inv]

lemma cutoff_tendsto {T : ℕ → ℝ} (hp : ∀ n, 0 < T n) (ht : Tendsto T atTop (𝓝 0)) :
    Tendsto (fun n => cutoff (T n)) atTop atTop := by
  have h : Tendsto T atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hp⟩
  exact (tendsto_rpow_atTop (by positivity : 0 < (160 : ℝ)⁻¹)).comp h.inv_tendsto_nhdsGT_zero

def FourthDecay (P : Measure Ω) (B : Ω → ℝ → ℝ) {R : ℝ → ℝ}
    (r : Resolvent h R) (F : Operator) (t T : ℕ → ℝ) : Prop :=
  ∃ K : ℝ, ∀ᶠ n in atTop, fourthMoment P B r F (t n) ≤ K / cutoff (T n)^213

def OddDecay (P : Measure Ω) (X : Ω → ℝ → ℝ) (t T : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, 3 ≤ j → j ≤ 11 → Odd j →
    Tendsto (fun n => (∫ ω, delta X (t n) ω ^ j ∂P) / T n) atTop (𝓝 0)

variable {R Q : ℝ → ℝ} {e b p : ℝ} {t T : ℕ → ℝ}
variable {r : Resolvent h R} {q : Resolvent g Q}
variable [IsProbabilityMeasure P]

lemma Model.transfer_decay (d : Model P B q e b) (he : ∀ x, 0 < x → g x = p*h x)
    (hv : FourthDecay P B q (phase r).val t T) :
    FourthDecay P B q (phase q).val t T := by
  obtain ⟨K,hK⟩ := hv
  let C := (|p| * cost (star (A r.curve) * star (S q)))^4
  refine ⟨C*K,?_⟩
  filter_upwards [hK] with n hn
  rw [mul_div_assoc]
  exact (d.fourth_transfer r he (t n)).trans (mul_le_mul_of_nonneg_left hn (by positivity))

lemma Model.odd_limit (d : Model P B r e b) (h0 : Good P B 0)
    (hs : ∀ n, Good P B (t n)) (hp : ∀ n, 0 < T n) (ht : Tendsto T atTop (𝓝 0))
    (hb : ∀ n, square P (delta (intensity r B) (t n)) ≤ T n)
    (hv : FourthDecay P B r (phase r).val t T) :
    OddDecay P (intensity r B) t T := by
  intro j hj hk ho
  obtain ⟨K,hK⟩ := hv
  obtain ⟨M,hM,hm⟩ := d.high_bound
  have hl := cutoff_tendsto hp ht
  let C := 22 + 11*|K| + 4*M
  have hu := (tendsto_inv_atTop_zero.comp hl).const_mul C
  rw [mul_zero] at hu
  apply squeeze_zero_norm' _ hu
  filter_upwards [hK,hl.eventually (eventually_ge_atTop 1)] with n hn hL
  let L := cutoff (T n)
  have hpos : 0 < L := cutoff_pos (hp n)
  have hs' := d.odd_estimate h0 (hs n) hL hj hk ho
  have h1 : L^160 * square P (delta (intensity r B) (t n)) ≤ 1 := by
    rw [cutoff_eq (hp n),inv_mul_le_iff₀ (hp n),mul_one]
    exact hb n
  have h2 : L^198 * fourthMoment P B r (phase r).val (t n) ≤ |K| := by
    rw [mul_comm,← le_div_iff₀ (by positivity)]
    exact hn.trans ((div_le_div_of_nonneg_right (le_abs_self K) (by positivity)).trans
      (div_le_div_of_nonneg_left (abs_nonneg K) (by positivity) (pow_le_pow_right₀ hL (by decide))))
  let A := ∫ ω, delta (intensity r B) (t n) ω ^ j ∂P
  have h3 : L^161 * |A| ≤ C := by
    unfold C
    change 2 * L^161 * |A| ≤ 22 * L^160 * _ + 11 * L^198 * _ + _ at hs'
    linarith only [h1,h2,hs',hm _ (hs n).1,mul_nonneg (pow_nonneg hpos.le 161) (abs_nonneg A)]
  change ‖A / T n‖ ≤ C * L⁻¹
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (hp n),div_eq_mul_inv,← cutoff_eq (hp n),
    ← div_eq_mul_inv,le_div_iff₀ hpos,mul_assoc,← pow_succ,mul_comm]
  exact h3

end Filters

namespace Filters
open Density

variable {R Q : ℝ → ℝ} {s x e b C : ℝ} {r : Resolvent h R} {q : Resolvent g Q}
variable {Y : Ω → ℝ} {F G : Operator}

def Regular (P : Measure Ω) (B : Ω → ℝ → ℝ) (s x : ℝ) :=
  RateTime P B x ∧ RateTime P B (x+s)

lemma regular_ae [IsProbabilityMeasure P] (hB : IsStationaryBackground P B) (s : ℝ) :
    ∀ᵐ x : ℝ, Regular P B s x :=
  (ae_rate_time hB).and ((measurePreserving_add_right volume s).quasiMeasurePreserving.ae
    (ae_rate_time hB))

def momentAt (P : Measure Ω) (B : Ω → ℝ → ℝ) (r : Resolvent h R) (s : ℝ)
    (Y : Ω → ℝ) (F : Operator) (x : ℝ) := ∫ ω, inc B r F s x ω * Y ω ∂P

variable [IsProbabilityMeasure P]

lemma inc_sq (hB : IsStationaryBackground P B) (hm : RateMoment P B)
    (r : Resolvent h R) (F : Operator) (hx : Regular P B s x) :
    MemLp (inc B r F s x) 2 P :=
  (inc_lp hB (by decide : 0 < 256) hm r (.inr hx)).mono_exponent (by norm_num)

lemma inc_uniform (hB : IsStationaryBackground P B) (r : Resolvent h R)
    (F : Operator) (h0 : Regular P B s 0) (hx : Regular P B s x) :
    square P (inc B r F s x) = square P (inc B r F s 0) :=
  inc_stationary hB r (.inr h0) (.inr hx) (fun x => x^2) (by fun_prop)

lemma inc_integrable (hB : IsStationaryBackground P B) (hm : RateMoment P B)
    (r : Resolvent h R) (F : Operator) (h0 : Regular P B s 0)
    (hy : Measurable Y) (hi : MemLp Y 2 P) (f : Density) :
    Integrable (fun p : Ω × ℝ => inc B r F s p.2 p.1 * f.val p.2 * Y p.1)
      (P.prod volume) := by
  have hme : Measurable (fun p : Ω × ℝ =>
      inc B r F s p.2 p.1 * f.val p.2 * Y p.1) :=
    ((measurable_stream hB r F s).mul ((meas f).comp measurable_snd)).mul
      (hy.comp measurable_fst)
  rw [integrable_prod_iff' hme.aestronglyMeasurable]
  constructor
  · filter_upwards [regular_ae hB s] with z hz
    exact ((inc_sq hB hm r F hz).mul_const (f.val z)).integrable_mul hi
  let C := √(square P (inc B r F s 0)) * √(square P Y)
  apply ((int f).abs.mul_const C).mono' hme.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
  filter_upwards [regular_ae hB s] with z hz
  have h := cauchy (inc_sq hB hm r F hz).norm hi.norm
  simp only [Real.norm_eq_abs,square,sq_abs] at h
  have hh : (∫ ω, |inc B r F s z ω| * |Y ω| ∂P) ≤ C := by
    unfold C
    rw [← inc_uniform hB r F h0 hz]
    exact (le_abs_self _).trans h
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [Real.norm_eq_abs,abs_mul]
  simp_rw [mul_comm _ |f.val z|,mul_assoc,integral_const_mul]
  exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)

lemma moment_mul (hB : IsStationaryBackground P B) (hm : RateMoment P B)
    (r : Resolvent h R) (h0 : Regular P B s 0) (hx : Regular P B s x)
    (hy : Measurable Y) (hi : MemLp Y 2 P) (F G : Operator) :
    momentAt P B r s Y (F*G) x = F.toProd.1 * momentAt P B r s Y G x +
      ∫ z, momentAt P B r s Y G z * F.toProd.2.val (x-z) := by
  let f := pin F.toProd.2 x
  have ht := inc_integrable hB hm r G h0 hy hi f
  have hj : Integrable (fun ω => inc B r G s x ω * Y ω) P :=
    (inc_sq hB hm r G hx).integrable_mul hi
  have he : (fun ω => inc B r (F*G) s x ω * Y ω) =ᵐ[P]
      (fun ω => F.toProd.1 * (inc B r G s x ω * Y ω) +
        ∫ z, inc B r G s z ω * f.val z * Y ω) := by
    filter_upwards [inc_product hB r F G s x] with ω hω
    rw [hω,add_mul,mul_assoc,integral_mul_const]
    rfl
  unfold momentAt
  rw [integral_congr_ae he,integral_add (hj.const_mul _) ht.integral_prod_left,
    integral_const_mul,integral_integral_swap (f := fun ω z =>
      inc B r G s z ω * f.val z * Y ω) ht]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  dsimp only
  rw [← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun ω => mul_right_comm _ _ _)

lemma moment_bound (hB : IsStationaryBackground P B) (hm : RateMoment P B)
    (r : Resolvent h R) (h0 : Regular P B s 0) (hx : Regular P B s x)
    (hy : Measurable Y) (hi : MemLp Y 2 P) (F : Operator)
    (hG : ∀ z, Regular P B s z → |momentAt P B r s Y G z| ≤ C) :
    |momentAt P B r s Y (F*G) x| ≤ (|F.toProd.1| + mass F.toProd.2) * C := by
  rw [moment_mul hB hm r h0 hx hy hi,add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (hG x hx) (abs_nonneg _)) ?_
  have he : mass F.toProd.2 = ∫ z, |(pin F.toProd.2 x).val z| :=
    (integral_sub_left_eq_self (fun y => |F.toProd.2.val y|) volume x).symm
  rw [he,← integral_mul_const]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    ((int _).abs.mul_const _)
  filter_upwards [regular_ae hB s] with z hz
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (hG z hz) (abs_nonneg _)

end Filters

namespace Filters
open Density

variable {R Q : ℝ → ℝ} {s x e b C : ℝ} {r : Resolvent h R} {q : Resolvent g Q}
variable {Y : Ω → ℝ} {F G : Operator}

lemma curve_mass (hh : IsCurve h) : mass (curve hh) = area h := by
  change (∫ x, |h x|) = area h
  simp_rw [abs_of_nonneg (hh.nn _),PastMap.curve_total hh]

def inverseCost (_hh : IsCurve h) := (1+area h)/(2*(1-area h))

lemma inverseCost_pos (hh : IsCurve h) : 0 < inverseCost hh :=
  div_pos (add_pos_of_pos_of_nonneg one_pos hh.area_nn) (mul_pos (by norm_num) (sub_pos.mpr hh.subcrit))

variable [IsProbabilityMeasure P]

lemma moment_sub (hB : IsStationaryBackground P B) (hm : RateMoment P B)
    (r : Resolvent h R) (hx : Regular P B s x) (hi : MemLp Y 2 P) (F G : Operator) :
    momentAt P B r s Y (F-G) x = momentAt P B r s Y F x - momentAt P B r s Y G x := by
  have hi' (H) : Integrable (fun ω => inc B r H s x ω * Y ω) P :=
    (inc_sq hB hm r H hx).integrable_mul hi
  rw [momentAt,momentAt,momentAt,← integral_sub (hi' F) (hi' G)]
  apply integral_congr_ae
  filter_upwards [inc_sub hB r F G s x] with ω hω
  rw [hω,sub_mul]

lemma moment_add (hB : IsStationaryBackground P B) (hm : RateMoment P B)
    (r : Resolvent h R) (hx : Regular P B s x) (hi : MemLp Y 2 P) (F G : Operator) :
    momentAt P B r s Y (F+G) x = momentAt P B r s Y F x + momentAt P B r s Y G x := by
  have h := moment_sub hB hm r hx hi (F+G) G
  rw [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

lemma moment_inverse (hB : IsStationaryBackground P B) (hm : RateMoment P B)
    (r : Resolvent h R) (q : Resolvent g Q) (h0 : Regular P B s 0)
    (hy : Measurable Y) (hi : MemLp Y 2 P)
    (ha : ∀ z, Regular P B s z → |momentAt P B r s Y (1+(phase q).val) z| ≤ C) :
    |momentAt P B r s Y 1 0| ≤ inverseCost q.curve * C := by
  let J := momentAt P B r s Y
  let U := {a : ℝ | ∃ z, Regular P B s z ∧ a = |J 1 z|}
  have hu : U.Nonempty := ⟨_,0,h0,rfl⟩
  have hb : BddAbove U := by
    refine ⟨√(square P (inc B r 1 s 0)) * √(square P Y),?_⟩
    rintro a ⟨z,hz,rfl⟩
    rw [← inc_uniform hB r 1 h0 hz]
    exact cauchy (inc_sq hB hm r 1 hz) hi
  have hJ (z : ℝ) (hz : Regular P B s z) : |J 1 z| ≤ sSup U :=
    le_csSup hb ⟨z,hz,rfl⟩
  refine (hJ 0 h0).trans ?_
  let f := curve q.curve
  have hh : sSup U ≤ ((1+area g)*C+2*area g*sSup U)/2 := by
    apply csSup_le hu
    rintro a ⟨z,hz,rfl⟩
    have h1 := moment_bound hB hm r h0 hz hy hi (star (A q.curve)) ha
    have h2 := moment_bound hB hm r h0 hz hy hi (f : Operator) hJ
    have h3 := moment_bound hB hm r h0 hz hy hi (star (f : Operator)) hJ
    rw [mul_comm,phase_sum,moment_sub hB hm r hz hi,show (2:Operator) = 1+1 by norm_num,
        moment_add hB hm r hz hi,moment_add hB hm r hz hi] at h1
    have hA : |(star (A q.curve)).toProd.1| + mass (star (A q.curve)).toProd.2 =
        1+area g := by
      rw [Unitization.snd_star,mass_star]
      have he : (A q.curve).toProd.2 = -f := by simp [A,f]
      have hn : mass (-f) = mass f := by simp [mass]
      rw [he,hn,curve_mass]
      simp [A]
    rw [hA] at h1
    rw [mul_one,Unitization.fst_inr,Unitization.snd_inr,abs_zero,zero_add,curve_mass] at h2
    rw [mul_one,Unitization.fst_star,Unitization.snd_star,mass_star,
      Unitization.fst_inr,Unitization.snd_inr,star_zero,abs_zero,zero_add,curve_mass] at h3
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),← abs_of_pos (by norm_num : (0:ℝ) < 2),← abs_mul]
    rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
    apply abs_le.mpr
    unfold J f at *
    constructor <;> linarith only [(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,
      (abs_le.mp h2).2,(abs_le.mp h3).1,(abs_le.mp h3).2]
  rw [inverseCost,div_mul_eq_mul_div,le_div_iff₀ (by linarith [q.curve.subcrit])]
  linarith

end Filters

namespace Filters
open Density
variable {R Q : ℝ → ℝ} {s x z e b C : ℝ} {r : Resolvent h R} {q : Resolvent g Q}
variable {F G : Operator}
variable [IsProbabilityMeasure P]

lemma shift_inc_pair (hB : IsStationaryBackground P B) (r : Resolvent h R)
    (h0 : Regular P B s 0) (hz : Regular P B s z) (F : Operator)
    (hg : G.toProd.1 = 0) (x : ℝ) (f : ℝ → ℝ → ℝ) (hf : Measurable (Function.uncurry f)) :
    (∫ ω, f (inc B r F s z ω) (inc B r G s x ω) ∂P) =
      ∫ ω, f (inc B r F s 0 ω) (inc B r G s (x-z) ω) ∂P := by
  have ha : Ready P (translate B z) F s 0 := by
    refine .inr ⟨RateTime.shift ?_, RateTime.shift ?_⟩
    · rw [zero_add]; exact hz.1
    · rw [zero_add,add_comm]; exact hz.2
  let H : Fin 2 → Operator := ![F,G]
  let a : Fin 2 → ℝ := ![0,x-z]
  have hh : ∀ i, Ready P B (H i) s (a i) := by
    intro i
    fin_cases i
    · exact .inr h0
    · exact .inl hg
  have hh' : ∀ i, Ready P (translate B z) (H i) s (a i) := by
    intro i
    fin_cases i
    · exact ha
    · exact .inl hg
  have he := filter_stationary hB r H s z a hh hh'
  have hm : Measurable (fun p : Fin 2 → ℝ => f (p 0) (p 1)) :=
    hf.comp (show Measurable (fun p : Fin 2 → ℝ => (p 0,p 1)) from by fun_prop)
  have hm' (v : Fin 2 → ℝ) : Measurable (fun ω i => inc B r (H i) s (v i) ω) :=
    Measurable.of_eval fun _ => measurable_inc hB r _ _ _
  have h := integral_map (μ := P) (hm' a).aemeasurable hm.aestronglyMeasurable
  rw [he,integral_map (hm' (fun i => a i+z)).aemeasurable hm.aestronglyMeasurable] at h
  simpa only [H,a,Matrix.cons_val_zero,Matrix.cons_val_one,zero_add,sub_add_cancel] using h

lemma inc_power_sq (hB : IsStationaryBackground P B) (hm : RateMoment P B)
    (r : Resolvent h R) (hg : G.toProd.1 = 0) (s x : ℝ) :
    MemLp (fun ω => inc B r G s x ω ^ 2) 2 P := by
  have hh : MemLp (inc B r G s x) 256 P := by
    simpa using inc_lp hB (by decide : 0 < 256) hm r (F := G) (t := s) (x := x) (.inl hg)
  rw [memLp_two_iff_integrable_sq ((measurable_inc hB r G s x).pow_const _).aestronglyMeasurable]
  simp_rw [← pow_mul]
  exact power_integrable hh (by decide)

def squares (B : Ω → ℝ → ℝ) (r : Resolvent h R) (G : ℤ → Operator)
    (s x a c : ℝ) (m : ℕ) (ω : Ω) :=
  ∑ i ∈ Orbit.band m, Orbit.w a i * c * inc B r (G i) s x ω ^ 2

def triple (P : Measure Ω) (B : Ω → ℝ → ℝ) (r : Resolvent h R)
    (F G : Operator) (s x c : ℝ) :=
  c * ∫ ω, inc B r F s 0 ω * inc B r G s x ω ^ 2 ∂P

lemma squares_moment (hB : IsStationaryBackground P B) (hm : RateMoment P B)
    (r : Resolvent h R) (h0 : Regular P B s 0) (hz : Regular P B s z)
    (G : ℤ → Operator) (hg : ∀ i, (G i).toProd.1 = 0) (F : Operator)
    (x a c : ℝ) (m : ℕ) :
    momentAt P B r s (squares B r G s x a c m) F z =
      Orbit.total m a (fun i => triple P B r F (G i) s (x-z) c) := by
  let f (i : ℤ) (ω : Ω) := inc B r F s z ω * (Orbit.w a i * c * inc B r (G i) s x ω ^ 2)
  have hi (i) : Integrable (f i) P :=
    (inc_sq hB hm r F hz).integrable_mul ((inc_power_sq hB hm r (hg i) s x).const_mul _)
  simp only [momentAt,squares,Finset.mul_sum,Orbit.total]
  rw [integral_finsetSum (f := f) _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  have hh := shift_inc_pair hB r h0 hz F (hg i) x (fun u v => u*v^2)
    (measurable_fst.mul (measurable_snd.pow_const 2))
  rw [triple,← hh,← integral_const_mul,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ω => by dsimp [f]; ring)

/-- Uniform inversion after summing the translated quadratic factors. -/
lemma orbit_inverse (hB : IsStationaryBackground P B) (hm : RateMoment P B)
    (r : Resolvent h R) (q : Resolvent g Q) (h0 : Regular P B s 0)
    (G : ℤ → Operator) (hg : ∀ i, (G i).toProd.1 = 0) (a c : ℝ) (m : ℕ)
    (ha : ∀ x, |Orbit.total m a (fun i =>
      triple P B r (1+(phase q).val) (G i) s x c)| ≤ C) (x : ℝ) :
    |Orbit.total m a (fun i => triple P B r 1 (G i) s x c)| ≤ inverseCost q.curve * C := by
  have hy : Measurable (squares B r G s x a c m) :=
    Finset.measurable_fun_sum _ fun i _ =>
      measurable_const.mul ((measurable_inc hB r (G i) s x).pow_const _)
  have hi : MemLp (squares B r G s x a c m) 2 P :=
    memLp_finsetSum (Orbit.band m) (f := fun i ω => Orbit.w a i * c * inc B r (G i) s x ω ^ 2)
      (fun i _ => (inc_power_sq hB hm r (hg i) s x).const_mul _)
  have he := squares_moment hB hm r h0 h0 G hg 1 x a c m
  rw [sub_zero] at he
  rw [← he]
  apply moment_inverse hB hm r q h0 hy hi
  intro z hz
  rw [squares_moment hB hm r h0 hz G hg]
  exact ha _

end Filters

namespace Filters
namespace Cycle

def turn (l : Operatorˣ) (F : Operator) := l.val * star F

def spin (u : Operatorˣ) (i : ℤ) : Operator := (u^i).val

def blend (l : Operatorˣ) (F : Operator) := (2:ℝ)⁻¹ • (F + turn l F)

def weightSum (m : ℕ) (a : ℝ) := ∑ i ∈ Orbit.band m, Orbit.w a i

def center (l u : Operatorˣ) (m : ℕ) (a : ℝ) :=
  blend l ((weightSum m a)⁻¹ • ∑ i ∈ Orbit.band m, Orbit.w a i • spin u (-i))

def difference (l : Operatorˣ) := 1 - l.val

variable {l u : Operatorˣ}

lemma weightSum_pos (m : ℕ) (a : ℝ) : 0 < weightSum m a :=
  Finset.sum_pos (fun _ _ => Orbit.weight_pos _ _) ⟨0,by simp [Orbit.band]⟩

lemma involution (hl : star l = l⁻¹) (F : Operator) : turn l (turn l F) = F := by
  have he : star l.val = (l⁻¹).val := congrArg Units.val hl
  rw [turn,turn,star_mul,star_star,he,mul_left_comm,← Units.val_mul,mul_inv_cancel,Units.val_one, mul_one]

lemma turn_add (l : Operatorˣ) (F G : Operator) :
    turn l (F+G) = turn l F + turn l G := by simp [turn,mul_add]

lemma turn_sub (l : Operatorˣ) (F G : Operator) :
    turn l (F-G) = turn l F - turn l G := by simp [turn,mul_sub]

lemma turn_scale (l : Operatorˣ) (c : ℝ) (F : Operator) :
    turn l (c • F) = c • turn l F := by rw [turn,star_smul,star_trivial c,mul_smul_comm,turn]

lemma symmetric (hl : star l = l⁻¹) (F : Operator) : turn l (blend l F) = blend l F := by
  rw [blend,turn_scale,turn_add,involution hl,add_comm]

lemma antisymmetric (hl : star l = l⁻¹) (F : Operator) :
    turn l (F-blend l F) = -(F-blend l F) := by
  rw [turn_sub,symmetric hl,blend]
  module

lemma difference_turn (hl : star l = l⁻¹) : turn l (difference l) = -difference l := by
  have he : star l.val = (l⁻¹).val := congrArg Units.val hl
  rw [difference,turn_sub,turn,turn,he,star_one,mul_one,← Units.val_mul,mul_inv_cancel,Units.val_one,neg_sub]

lemma turn_mul_spin (hu : star u = u⁻¹) (l : Operatorˣ) (i : ℤ) (F : Operator) :
    turn l (spin u i * F) = spin u (-i) * turn l F := by
  have h : star (spin u i) = spin u (-i) := by
    have he : star (u^i) = u^(-i) := by rw [star_zpow,hu,inv_zpow,zpow_neg]
    exact congrArg Units.val he
  rw [turn,turn,star_mul,h]
  ac_rfl

lemma turn_mul_next (hu : star u = u⁻¹) (l : Operatorˣ) (i : ℤ) (F : Operator) :
    turn (u*l) (spin u i * F) = spin u (1-i) * turn l F := by
  rw [show turn (u*l) (spin u i * F) = u.val * turn l (spin u i * F) by
    rw [turn,turn,Units.val_mul,mul_assoc],turn_mul_spin hu,← mul_assoc,
    show spin u (1-i) = u.val * spin u (-i) by rw [spin,spin,sub_eq_add_neg,zpow_add,zpow_one,Units.val_mul]]

lemma spin_difference_fst (hl : l.val.toProd.1 = 1) (u : Operatorˣ) (i : ℤ) :
    (spin u i * difference l).toProd.1 = 0 := by simp [difference,hl]

def bracket (l u : Operatorˣ) (m : ℕ) (a : ℝ) :=
  ∑ i ∈ Orbit.band m, Orbit.w a i • (spin u (-i) - center l u m a)

lemma bracket_turn (hl : star l = l⁻¹) (u : Operatorˣ) (m : ℕ) (a : ℝ) :
    turn l (bracket l u m a) = -bracket l u m a := by
  let W := weightSum m a
  let Z := W⁻¹ • ∑ i ∈ Orbit.band m, Orbit.w a i • spin u (-i)
  have hw : W ≠ 0 := (weightSum_pos _ _).ne'
  have he : bracket l u m a = W • (Z - blend l Z) := by
    rw [bracket,smul_sub]
    have h1 : W • Z = ∑ i ∈ Orbit.band m, Orbit.w a i • spin u (-i) := smul_inv_smul₀ hw _
    rw [h1]
    simp_rw [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul]
    rfl
  rw [he,turn_scale,antisymmetric hl,smul_neg]

end Cycle
end Filters

namespace Filters
open QuakeMoments.Filters.Cycle
variable {R : ℝ → ℝ} {r : Resolvent h R} {s x e b : ℝ} {Y : Ω → ℝ}
variable [IsProbabilityMeasure P]

lemma moment_linear (hB : IsStationaryBackground P B) (hm : RateMoment P B)
    (r : Resolvent h R) (hx : Regular P B s x) (hi : MemLp Y 2 P)
    {ι : Type*} (u : Finset ι) (w : ι → ℝ) (G : ι → Operator) :
    momentAt P B r s Y (∑ i ∈ u, w i • G i) x =
      ∑ i ∈ u, w i * momentAt P B r s Y (G i) x := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    have h := moment_sub hB hm r hx hi 1 1
    simpa using h
  | @insert i u hu ih =>
    rw [Finset.sum_insert hu,Finset.sum_insert hu,moment_add hB hm r hx hi,ih]
    congr 1
    simp only [momentAt,inc_scaled,mul_assoc,integral_const_mul]

lemma triple_reflect (hB : IsBackground P B) (r : Resolvent h R)
    (h0 : Good P B 0) (hs : Good P B s) (F G H : Operator)
    (hH : H.toProd.1 = 0) (x : ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (hf : Measurable (fun v : Fin 3 → ℝ => f (v 0) (v 1) (v 2))) :
    (∫ ω, f (inc B r F s 0 ω) (inc B r G s 0 ω) (inc B r H s x ω) ∂P) =
      ∫ ω, f (-inc B r (turn (phase r) F) s 0 ω)
        (-inc B r (turn (phase r) G) s 0 ω) (-inc B r (turn (phase r) H) s (-x) ω) ∂P := by
  let J : Fin 3 → Operator := ![F,G,H]
  let a : Fin 3 → ℝ := ![0,0,x]
  have ha : ∀ i, Ready P B (J i) s (a i) := by
    have hr : Regular P B s 0 := ⟨h0.1,by rw [zero_add]; exact hs.1⟩
    intro i
    fin_cases i
    · exact .inr hr
    · exact .inr hr
    · exact .inl hH
  have hb : ∀ i, Ready P (back B s) (J i) s (a i) := by
    intro i
    fin_cases i
    · exact h0.back_ready hs F
    · exact h0.back_ready hs G
    · exact .inl hH
  have he := filter_reflection hB r J s a ha hb
  have hy : Measurable (fun ω i => inc B r (J i) s (a i) ω) :=
    Measurable.of_eval fun _ => measurable_inc hB.1 r _ _ _
  have hz : Measurable (fun ω i => -inc B r ((phase r).val * star (J i)) s (-a i) ω) :=
    Measurable.of_eval fun _ => (measurable_inc hB.1 r _ _ _).neg
  have hm := integral_map (μ := P) hy.aemeasurable hf.aestronglyMeasurable
  rw [he,integral_map hz.aemeasurable hf.aestronglyMeasurable] at hm
  simpa [J,a,turn] using hm.symm

omit [MeasurableSpace Ω] in
lemma inc_neg (B : Ω → ℝ → ℝ) (r : Resolvent h R) (F : Operator) (s x : ℝ) (ω : Ω) :
    inc B r (-F) s x ω = -inc B r F s x ω := by
  simpa only [neg_one_smul,neg_one_mul] using inc_scaled B r F s x (-1) ω

lemma mixed_square_lp (hB : IsStationaryBackground P B) (hm : RateMoment P B)
    (r : Resolvent h R) (h0 : Regular P B s 0) (G H : Operator)
    (hH : H.toProd.1 = 0) (x : ℝ) :
    MemLp (fun ω => inc B r G s 0 ω * inc B r H s x ω ^ 2) 2 P := by
  have hl : MemLp (inc B r G s 0) 4 P :=
    (inc_lp hB (by decide : 0 < 256) hm r (.inr h0)).mono_exponent (by norm_num)
  have hr : MemLp (inc B r H s x) 8 P :=
    (inc_lp hB (by decide : 0 < 256) hm r (.inl hH)).mono_exponent (by norm_num)
  have h1 : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num⟩
  have h2 : ENNReal.HolderTriple 8 8 4 := ⟨by
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num⟩
  simp_rw [sq]
  exact hl.fun_mul (hr.fun_mul hr (r := 4))

end Filters

namespace Filters
open QuakeMoments.Filters.Cycle
variable {R : ℝ → ℝ} {s x e b : ℝ} {r : Resolvent h R} {l u : Operatorˣ}
variable [IsProbabilityMeasure P]

def mixedAt (P : Measure Ω) (B : Ω → ℝ → ℝ) (r : Resolvent h R)
    (F G H : Operator) (s x c : ℝ) :=
  c * momentAt P B r s (fun ω => inc B r G s 0 ω * inc B r H s x ω ^ 2) F 0

lemma mixed_flip (hB : IsBackground P B) (r : Resolvent h R)
    (h0 : Good P B 0) (hs : Good P B s) (F G H : Operator)
    (hH : H.toProd.1 = 0) (x c : ℝ)
    (hF : turn (phase r) F = -F) (hG : turn (phase r) G = G)
    (hV : turn (phase r) H = -H) :
    mixedAt P B r F G H s x c = -mixedAt P B r F G H s (-x) c := by
  have he := triple_reflect hB r h0 hs F G H hH x (fun a b v => a * (b * v^2)) (by fun_prop)
  simp only [hF,hG,hV,inc_neg,neg_neg,neg_mul,mul_neg,integral_neg] at he
  rw [mixedAt,mixedAt,momentAt,momentAt,he,mul_neg]

lemma mixed_sum (hB : IsStationaryBackground P B) (hm : RateMoment P B)
    (r : Resolvent h R) (h0 : Regular P B s 0) (l u : Operatorˣ) (m : ℕ)
    (a : ℝ) (G H : Operator) (hH : H.toProd.1 = 0) (x c : ℝ) :
    Orbit.total m a (fun i =>
      mixedAt P B r (spin u (-i)-center l u m a) G H s x c) =
      mixedAt P B r (bracket l u m a) G H s x c := by
  have hi := mixed_square_lp hB hm r h0 G H hH x
  simp only [Orbit.total,mixedAt,bracket,moment_linear hB hm r h0 hi,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma orbit_cancel (hB : IsBackground P B) (hm : RateMoment P B)
    (r : Resolvent h R) (h0 : Good P B 0) (hs : Good P B s)
    (u : Operatorˣ) (m : ℕ) (a x c : ℝ) :
    let l := phase r
    let J := fun y i => mixedAt P B r (spin u (-i)-center l u m a)
      (center l u m a) (difference l) s y c
    Orbit.total m a (J x) + Orbit.total m a (J (-x)) = 0 := by
  have hr : Regular P B s 0 := ⟨h0.1,by rw [zero_add]; exact hs.1⟩
  have he : (difference (phase r)).toProd.1 = 0 := by simp [difference,phase_form,A,S]
  have hh y := mixed_sum hB.1 hm r hr (phase r) u m a (center (phase r) u m a)
    (difference (phase r)) he y c
  dsimp only
  rw [hh,hh,← eq_neg_iff_add_eq_zero]
  exact mixed_flip hB r h0 hs _ _ _ he _ _ (bracket_turn (phase_reflect r) u m a)
    (symmetric (phase_reflect r) _) (difference_turn (phase_reflect r))

end Filters

namespace Certificate

def scale (t : ℝ) (v u : ℕ → ℝ) := t + (v 2 + u 2)

lemma signs_normalized {t : ℝ} {v u : ℕ → ℝ}
    (ht : 0 < t) (hv : 0 ≤ v 2) (hu : 0 ≤ u 2) (hpos : Positive v) :
    Signs (t / scale t v u) (fun j => v j / scale t v u) (fun j => u j / scale t v u) := by
  have hs : 0 < scale t v u := add_pos_of_pos_of_nonneg ht (add_nonneg hv hu)
  refine ⟨?_, div_nonneg hv hs.le, div_nonneg hu hs.le, hpos.div hs⟩
  rw [← add_div, ← add_div]
  exact div_self hs.ne'

end Certificate

namespace Filters

variable {R Q : ℝ → ℝ} {s e b p : ℝ} {t : ℕ → ℝ}
variable {r : Resolvent h R} {q : Resolvent g Q}

def crossing (R : ℝ → ℝ) (s : ℝ) :=
  ∫ x in Set.Ioc (-s) 0, R (x+s)^2

def pastSq (R : ℝ → ℝ) (s : ℝ) :=
  ∫ x in Set.Ioi (0:ℝ), (R (x+s) - R x)^2

lemma full_change (r : Resolvent h R) (s : ℝ) :
    changeSq R s = pastSq R s + crossing R s := by
  have hi : MemLp (fun x => R (x+s) - R x) 2 volume :=
    (Density.lp (Density.shift (echo r) s)).sub (Density.lp (echo r))
  have hj := (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mp hi
  unfold changeSq pastSq crossing
  rw [← integral_add_compl measurableSet_Ioi hj,Set.compl_Ioi]
  congr 1
  rw [← integral_indicator measurableSet_Iic,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  by_cases hx : x ≤ 0
  · rw [Set.indicator_of_mem (show x ∈ Set.Iic 0 from hx),r.off x hx,sub_zero]
    rcases lt_or_ge (-s) x with h1|h1
    · rw [Set.indicator_of_mem (show x ∈ Set.Ioc (-s) 0 from ⟨h1,hx⟩)]
    rw [Set.indicator_of_notMem (show x ∉ Set.Ioc (-s) 0 from fun h => h1.not_gt h.1),
      r.off _ (by linarith),zero_pow (by decide : 2 ≠ 0)]
  rw [Set.indicator_of_notMem (show x ∉ Set.Iic 0 from hx),
    Set.indicator_of_notMem (show x ∉ Set.Ioc (-s) 0 from fun h => hx h.2)]

lemma cross_limit (r : Resolvent h R) (ht : Tendsto h (𝓝[>] 0) (𝓝 e)) :
    Tendsto (fun s => crossing R s / s) (𝓝[>] 0) (𝓝 (e^2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hl := ((r.initial ht).pow 2).eventually (Metric.ball_mem_nhds _ (half_pos hε))
  obtain ⟨δ,hδ,hsmall⟩ := Metric.mem_nhdsWithin_iff.mp hl
  filter_upwards [eventually_mem_nhdsWithin,(gt_mem_nhds hδ).filter_mono
    nhdsWithin_le_nhds] with s hs hd
  change 0 < s at hs
  change s < δ at hd
  have hb x (hx : x ∈ Set.Ioc (-s) 0) : ‖R (x+s)^2 - e^2‖ ≤ ε/2 := by
    have h1 : 0 < x+s := by linarith [hx.1]
    have h2 : x+s ∈ Metric.ball (0:ℝ) δ := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos h1]
      linarith [hx.2]
    exact le_of_lt (by simpa only [Set.mem_ofPred_eq,dist_eq_norm] using hsmall (show x+s ∈ Metric.ball (0:ℝ) δ ∩ Set.Ioi 0 from ⟨h2,h1⟩))
  have hi : MemLp (fun x => R (x+s)) 2 volume := Density.lp (Density.shift (echo r) s)
  have hk := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (f := fun x => R (x+s)^2 - e^2) measure_Ioc_lt_top hb
  rw [integral_sub ((memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mp hi).restrict
    (integrableOn_const measure_Ioc_lt_top.ne),setIntegral_const,Real.volume_real_Ioc,
    zero_sub,neg_neg,max_eq_left hs.le,smul_eq_mul,Real.norm_eq_abs] at hk
  rw [Real.dist_eq,crossing,div_sub' hs.ne',abs_div,abs_of_pos hs,div_lt_iff₀ hs]
  linarith [mul_pos hs hε]

def D (X : Ω → ℝ → ℝ) (e s : ℝ) (ω : Ω) := delta X s ω / e

def profile (P : Measure Ω) (X : Ω → ℝ → ℝ) (R : ℝ → ℝ) (b e s : ℝ) :=
  Certificate.moments P (D X e s) (pastSq R s / e^2) b

lemma profile_nn (P : Measure Ω) (X : Ω → ℝ → ℝ) (R : ℝ → ℝ) (hb : 0 < b) (e s : ℝ) :
    0 ≤ profile P X R b e s 2 :=
  Certificate.moments_two _ (div_nonneg (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)) hb

lemma profile_energy (r : Resolvent h R) (P : Measure Ω) (X : Ω → ℝ → ℝ)
    (hb : 0 < b) (he : 0 < e) (s : ℝ) :
    energy P X R b s = b * (e^2 * profile P X R b e s 2 + crossing R s) := by
  simp only [energy,square,full_change r,profile,Certificate.moments,D,div_pow,
    integral_div,ite_true]
  field_simp
  ring

lemma Model.profile_positive [IsProbabilityMeasure P] (d : Model P B r e b)
    (hs : RateTime P B s) :
    Certificate.Positive (profile P (intensity r B) R b e s) := by
  apply Certificate.moments_positive
    (div_nonneg (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)) d.mean.pos
  intro j hj
  have hi : MemLp (D (intensity r B) e s) 256 P := by
    unfold D
    simp only [div_eq_mul_inv]
    exact (d.increment_lp hs).mul_const _
  have hh := hi.mono_exponent (p := (j : ENNReal)) (by
    exact_mod_cast (show j ≤ 256 by omega))
  apply hh.integrable_norm_pow'.mono' ((hi.aestronglyMeasurable.aemeasurable.pow_const j).aestronglyMeasurable)
  exact ae_of_all _ fun _ => (norm_pow _ _).le

end Filters

namespace Certificate

lemma residual_div {i : ℕ} (hi : 2 ≤ i) (hj : i ≤ 11) (p t d s : ℝ) (v u : ℕ → ℝ) :
    residual p (t/s) (d/s) (fun j => v j/s) (fun j => u j/s) i =
      residual p t d v u i / s := by
  interval_cases i <;> simp only [Certificate.residual] <;> ring

end Certificate

namespace Filters
open Certificate

variable {R Q : ℝ → ℝ} {s e b p : ℝ} {t : ℕ → ℝ}
variable {r : Resolvent h R} {q : Resolvent g Q}

def discrepancy (p e : ℝ) (h : ℝ → ℝ) (V U : ℝ → ℕ → ℝ) (s : ℝ) (i : ℕ) :=
  residual p s ((1-h s/e)/e) (V s) (U s) i / scale s (V s) (U s)

lemma second_algebra {s e b p h R Q c f : ℝ} {V U : ℕ → ℝ}
    (hs : 0 < s) (he : 0 < e) (hb : 0 < b)
    (ha : 2*b * (R-Q-(1-p)*e) = b*(e^2*V 2+c) - b*(e^2*U 2+f)) :
    residual p s ((1-h/e)/e) V U 2 / s =
      (-1+p^2) + (2 * ((R-h)/s - (Q-p*h)/s) - (c/s - f/s)) / e^2 := by
  have hh := mul_left_cancel₀ hb.ne' (show b * (2*(R-Q-(1-p)*e)) =
      b * (e^2*V 2+c - (e^2*U 2+f)) by linarith)
  simp only [Certificate.residual]
  field_simp
  linarith

namespace Match

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']
variable (d : Match P B P' B' r q p e b t)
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

end Match
end Filters

namespace Certificate

/-- Evaluate the falling factorial of -X with step k against the moment
sequence v, multiplied by X^j. -/
def falling (k : ℝ) (v : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => v j
  | i+1, j => -falling k v i (j+1) - (i:ℝ)*k*falling k v i j

def higherMoments (v : ℕ → ℝ) (j : ℕ) := if 2 ≤ j then v j else 0

def evenMoments (v : ℕ → ℝ) (j : ℕ) := if 2 ≤ j ∧ j % 2 = 0 then v j else 0

def linearLog (i : ℕ) : ℝ := (-1 : ℝ)^(i-1) * (i-1).factorial

/-- The coefficient multiplied by i! after subtracting the constant and
the mean of the increment. The time and height corrections are separate. -/
def pulse (k t d : ℝ) (v : ℕ → ℝ) (i : ℕ) :=
  k^i * linearLog i * t + i * k^(i-1) * linearLog (i-1) * d +
    falling k v i 0

set_option maxHeartbeats 4000000 in
lemma residual_eq {i : ℕ} (hi : 2 ≤ i) (hj : i ≤ 11) (p t d : ℝ) (v u : ℕ → ℝ) :
    residual p t d v u i =
      pulse 1 t d (evenMoments v) i - pulse p t d (evenMoments u) i := by
  interval_cases i <;>
    norm_num [pulse,falling,linearLog,evenMoments,residual,Nat.factorial] <;> ring

lemma falling_monomial (k X : ℝ) (i j : ℕ) :
    falling k (fun j => X^j) i j =
      X^j * ∏ a ∈ Finset.range i, (-X - a*k) := by
  induction i generalizing j with
  | zero => simp [falling]
  | succ i ih =>
    rw [falling,ih,ih,Finset.prod_range_succ,pow_succ]
    ring

lemma Vanishes.sub {ι : Type*} {l : Filter ι} {f g : ι → ℝ}
    (hf : Vanishes l f) (hg : Vanishes l g) : Vanishes l (fun x => f x - g x) := by
  simpa only [Vanishes,sub_zero] using Tendsto.sub hf hg

lemma falling_limit {v u : ℕ → ℕ → ℝ} {T : ℕ → ℝ} (k : ℝ) (i j : ℕ)
    (hv : ∀ l, j ≤ l → l ≤ j+i → Vanishes atTop (fun n => (v n l - u n l) / T n)) :
    Vanishes atTop (fun n => (falling k (v n) i j - falling k (u n) i j) / T n) := by
  induction i generalizing j with
  | zero => exact hv j le_rfl le_rfl
  | succ i ih =>
    have h := ((ih (j+1) (fun l hl hh => hv l (by omega) (by omega))).scale (-1)).sub
      ((ih j (fun l hl hh => hv l hl (by omega))).scale (i*k))
    apply Tendsto.congr _ h
    intro n
    simp only [falling]
    ring

end Certificate

namespace Filters
open Certificate

variable {R Q : ℝ → ℝ} {e b p : ℝ} {t T : ℕ → ℝ}
variable {r : Resolvent h R} {q : Resolvent g Q}

lemma OddDecay.project {X : Ω → ℝ → ℝ} (hv : OddDecay P X t T)
    (R : ℝ → ℝ) (b e k : ℝ) (d : ℕ → ℝ) {i : ℕ} (hi : i ≤ 11) :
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

lemma crossing_upper (r : Resolvent h R) {s : ℝ} (hs : 0 < s) :
    crossing R s ≤ r.box.choose ^ 2 * s := by
  have h := r.box.choose_spec
  have hi : MemLp (fun x => R (x+s)) 2 volume := Density.lp (Density.shift (echo r) s)
  apply (integral_mono ((memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mp hi).restrict
    (integrableOn_const (μ := volume) (s := Set.Ioc (-s) 0) (C := r.box.choose ^ 2)
      measure_Ioc_lt_top.ne) (fun x => pow_le_pow_left₀ (r.nn _) (h.ub _) 2)).trans_eq
  rw [setIntegral_const,Real.volume_real_Ioc,zero_sub,neg_neg,max_eq_left hs.le,
    smul_eq_mul,mul_comm]

namespace Match

variable (d : Match P B P' B' r q p e b t)
include d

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

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma odd_limits
    (h1 : FourthDecay P B r (phase r).val t (fun n => total P B P' B' r q b (t n)))
    (h2 : FourthDecay P' B' q (phase r).val t (fun n => total P B P' B' r q b (t n))) :
    OddDecay P (intensity r B) t (fun n => total P B P' B' r q b (t n)) ∧
    OddDecay P' (intensity q B') t (fun n => total P B P' B' r q b (t n)) := by
  have hb := d.larger.mean.pos
  refine ⟨d.larger.odd_limit d.origin.1 (fun n => (d.ends n).1) d.pos d.small ?_ h1,
    d.smaller.odd_limit d.origin.2 (fun n => (d.ends n).2) d.pos d.small ?_
      (d.smaller.transfer_decay d.factor h2)⟩
  · intro n
    have hR : 0 ≤ changeSq R (t n) := integral_nonneg fun _ => sq_nonneg _
    apply le_trans (le_add_of_nonneg_right (mul_nonneg hb.le hR))
    exact le_trans (le_add_of_nonneg_right (d.smaller.energy_nn _))
      (le_add_of_nonneg_left (d.delays n).le)
  intro n
  have hQ : 0 ≤ changeSq Q (t n) := integral_nonneg fun _ => sq_nonneg _
  apply le_trans (le_add_of_nonneg_right (mul_nonneg hb.le hQ))
  exact le_trans (le_add_of_nonneg_left (d.larger.energy_nn _))
    (le_add_of_nonneg_left (d.delays n).le)

end Match
end Filters

namespace Orbit

/-- In addition to the translated arrays, the comparison at the origin
uses two signed mixed moments with a cubic difference factor. -/
def Comparison (q C L K v u : ℝ) : Prop :=
  ∃ (d : Data ⌈L^3⌉₊ (1/L^2) q C L K (K/L^220)) (F G : ℝ),
    |F| ≤ L*d.A 0 0 + K/L^220 ∧ |G| ≤ L*d.B 0 0 + K/L^220 ∧
    |G - F - q*(v/2)| ≤ K/L^220 ∧ |u - v| ≤ K/L^220

def fourthBound (q C K : ℝ) :=
  (2*((20*C+10)*allowance K) + 7*K) / q^2

lemma Comparison.bound {q C L K v u : ℝ} (d : Comparison q C L K v u)
    (hL : 1 ≤ L) (hK : 0 ≤ K) (hC : 0 ≤ C) (hq : 0 < q) (hq' : q ≤ 1)
    (h1 : Real.exp 1 ≤ q*L) (h2 : 6*C*Real.exp 1 ≤ q*L^2) :
    v ≤ fourthBound q C K/L^213 ∧ u ≤ fourthBound q C K/L^213 := by
  obtain ⟨a,F,G,hF,hG,hb,hu⟩ := d
  have hp : 0 < L := by linarith
  have H := fourth a (choose_budget hL hK hC hq hq' h1 h2) hL hF hG hb hu
  have h (x : ℝ) (hx : q^2*x ≤ 2*L*((20*C+10)*(allowance K/L^214)) + 7*(K/L^220)) :
      x ≤ fourthBound q C K/L^213 := by
    rw [fourthBound,div_right_comm,le_div_iff₀ (by positivity),mul_comm x]
    apply hx.trans
    rw [add_div]
    apply add_le_add
    · exact le_of_eq (by field_simp)
    · rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hK (by positivity)
        (pow_le_pow_right₀ hL (by decide))) (by norm_num)
  exact ⟨h v (H.1.trans (by gcongr; norm_num)),h u H.2⟩

lemma Comparison.limits {q C K : ℝ} {v u L : ℕ → ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hq : 0 < q) (hq' : q ≤ 1)
    (hl : Tendsto L atTop atTop)
    (hd : ∀ᶠ n in atTop, Comparison q C (L n) K (v n) (u n)) :
    ∀ᶠ n in atTop, v n ≤ fourthBound q C K/(L n)^213 ∧
      u n ≤ fourthBound q C K/(L n)^213 := by
  filter_upwards [hd,hl.eventually (eventually_ge_atTop 1),
    hl.eventually (eventually_ge_atTop (Real.exp 1/q)),
    hl.eventually (eventually_ge_atTop (6*C*Real.exp 1/q))] with n hn hL h1 h2
  apply hn.bound hL hK hC hq hq'
  · rw [mul_comm]; exact (div_le_iff₀ hq).mp h1
  rw [mul_comm q]
  exact (div_le_iff₀ hq).mp (h2.trans (by nlinarith))

end Orbit

namespace Filters.Match
open Certificate

variable {R Q : ℝ → ℝ} {e b p : ℝ} {t : ℕ → ℝ}
variable {r : Resolvent h R} {q : Resolvent g Q}

def Mixed (P : Measure Ω) (B : Ω → ℝ → ℝ) (P' : Measure Ω') (B' : Ω' → ℝ → ℝ)
    {h R g Q : ℝ → ℝ} (r : Resolvent h R) (q : Resolvent g Q)
    (p e b : ℝ) (t : ℕ → ℝ) : Prop :=
  ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ᶠ n in atTop,
    Orbit.Comparison (1-p) C (cutoff (total P B P' B' r q b (t n))) K
      (fourthMoment P B r (phase r).val (t n) / e^4)
      (fourthMoment P' B' q (phase r).val (t n) / e^4)

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma from_mixed (d : Match P B P' B' r q p e b t) (hm : Mixed P B P' B' r q p e b t) :
    OddDecay P (intensity r B) t (fun n => total P B P' B' r q b (t n)) ∧
    OddDecay P' (intensity q B') t (fun n => total P B P' B' r q b (t n)) := by
  obtain ⟨C,K,hC,hK,ha⟩ := hm
  have hh := Orbit.Comparison.limits (v := fun n => fourthMoment P B r (phase r).val (t n) / e^4)
    (u := fun n => fourthMoment P' B' q (phase r).val (t n) / e^4) hK hC
    (sub_pos.mpr d.less) (sub_le_self 1 d.positive.le) (cutoff_tendsto d.pos d.small) ha
  have he := d.larger.height
  apply d.odd_limits
  · refine ⟨Orbit.fourthBound (1-p) C K * e^4,?_⟩
    filter_upwards [hh] with n hn
    rw [mul_div_right_comm]
    exact (div_le_iff₀ (by positivity)).mp hn.1
  refine ⟨Orbit.fourthBound (1-p) C K * e^4,?_⟩
  filter_upwards [hh] with n hn
  rw [mul_div_right_comm]
  exact (div_le_iff₀ (by positivity)).mp hn.2

end Filters.Match

namespace Filters.Match
open Certificate

variable {R Q : ℝ → ℝ} {e b p : ℝ} {t : ℕ → ℝ}
variable {r : Resolvent h R} {q : Resolvent g Q}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

def Pure (P : Measure Ω) (B : Ω → ℝ → ℝ) (P' : Measure Ω') (B' : Ω' → ℝ → ℝ)
    {h R g Q : ℝ → ℝ} (r : Resolvent h R) (q : Resolvent g Q)
    (p e b : ℝ) (t : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, 3 ≤ i → i ≤ 11 →
    Vanishes atTop (fun n =>
      (pulse 1 (t n) ((1-h (t n)/e)/e)
        (higherMoments (profile P (intensity r B) R b e (t n))) i -
       pulse p (t n) ((1-h (t n)/e)/e)
        (higherMoments (profile P' (intensity q B') Q b e (t n))) i) /
          total P B P' B' r q b (t n))

lemma higher_of_comparisons (d : Match P B P' B' r q p e b t)
    (hm : Mixed P B P' B' r q p e b t) (hp : Pure P B P' B' r q p e b t)
    (i : ℕ) (hi : 3 ≤ i) (hj : i ≤ 11) :
    Vanishes atTop (fun n => discrepancy p e h
      (profile P (intensity r B) R b e) (profile P' (intensity q B') Q b e) (t n) i) := by
  obtain ⟨hv,hu⟩ := d.from_mixed hm
  let D n := (1-h (t n)/e)/e
  have ha := ((hp i hi hj).sub (hv.project R b e 1 D hj)).add (hu.project Q b e p D hj)
  unfold discrepancy
  apply d.scale_transfer
  apply Tendsto.congr _ ha
  intro n
  dsimp only [D]
  rw [residual_eq (by omega : 2 ≤ i) hj]
  ring

end Filters.Match

namespace Filters
open QuakeMoments.Filters.Cycle

variable {R Q : ℝ → ℝ} {s x e b a : ℝ} {r : Resolvent h R} {q : Resolvent g Q}
variable {l u : Operatorˣ} {m : ℕ} {i : ℤ}

def pairPower (P : Measure Ω) (B : Ω → ℝ → ℝ) (r : Resolvent h R)
    (F H : Operator) (s x e : ℝ) (j k : ℕ) :=
  ∫ ω, (inc B r F s 0 ω / e)^j * (inc B r H s x ω / e)^k ∂P

def row (P : Measure Ω) (B : Ω → ℝ → ℝ) (r : Resolvent h R)
    (l u : Operatorˣ) (m : ℕ) (a s e : ℝ) (j : ℕ) (x : ℝ) (i : ℤ) :=
  pairPower P B r (spin u i * center l u m a) (spin u i * difference l) s x e j 2

lemma row_nn (P : Measure Ω) (B : Ω → ℝ → ℝ) (r : Resolvent h R)
    (l u : Operatorˣ) (m : ℕ) (a s e x : ℝ) (i : ℤ) :
    0 ≤ row P B r l u m a s e 2 x i :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

lemma phase_fst (r : Resolvent h R) : (phase r).val.toProd.1 = 1 := by
  simp [phase_form,A,S]

variable [IsProbabilityMeasure P]

lemma row_reflection (hB : IsBackground P B) (r : Resolvent h R)
    (h0 : Good P B 0) (hs : Good P B s) (hl : l.val.toProd.1 = 1) (m : ℕ)
    (a e x : ℝ) (i j : ℤ)
    (hC : turn (phase r) (spin u i * center l u m a) = spin u j * center l u m a)
    (hV : turn (phase r) (spin u i * difference l) = -(spin u j * difference l)) :
    row P B r l u m a s e 2 x i = row P B r l u m a s e 2 (-x) j ∧
    row P B r l u m a s e 3 x i = -row P B r l u m a s e 3 (-x) j := by
  let F := spin u i * center l u m a
  let H := spin u i * difference l
  have he := triple_reflect hB r h0 hs F F H (spin_difference_fst hl u i) x
    (fun y _ z => (y/e)^2 * (z/e)^2) (by fun_prop)
  have ho := triple_reflect hB r h0 hs F F H (spin_difference_fst hl u i) x
    (fun y _ z => (y/e)^3 * (z/e)^2) (by fun_prop)
  unfold F H at he ho
  simp only [hC,hV,inc_neg,neg_neg,neg_div,Even.neg_pow (by decide : Even 2),
    Odd.neg_pow (by decide : Odd 3),neg_mul,integral_neg] at he ho
  exact ⟨he,ho⟩

lemma first_rows (hB : IsBackground P B) (r : Resolvent h R)
    (h0 : Good P B 0) (hs : Good P B s) (hu : star u = u⁻¹)
    (m : ℕ) (a e x : ℝ) (i : ℤ) :
    row P B r (phase r) u m a s e 2 x i = row P B r (phase r) u m a s e 2 (-x) (-i) ∧
    row P B r (phase r) u m a s e 3 x i = -row P B r (phase r) u m a s e 3 (-x) (-i) := by
  apply row_reflection hB r h0 hs (phase_fst r)
  · rw [turn_mul_spin hu,center,symmetric (phase_reflect r)]
  · rw [turn_mul_spin hu,difference_turn (phase_reflect r),mul_neg]

lemma second_rows (hB : IsBackground P B) (q : Resolvent g Q) (r : Resolvent h R)
    (h0 : Good P B 0) (hs : Good P B s) (m : ℕ) (a e x : ℝ) (i : ℤ) :
    let u := rotation r q
    row P B q (phase r) u m a s e 2 x i = row P B q (phase r) u m a s e 2 (-x) (1-i) ∧
    row P B q (phase r) u m a s e 3 x i = -row P B q (phase r) u m a s e 3 (-x) (1-i) := by
  have he : phase q = rotation r q * phase r := by simp [rotation]
  dsimp only
  apply row_reflection hB q h0 hs (phase_fst r)
  · conv_lhs => arg 1; rw [he]
    rw [turn_mul_next (rotation_reflect r q),center,symmetric (phase_reflect r)]
  · conv_lhs => arg 1; rw [he]
    rw [turn_mul_next (rotation_reflect r q),difference_turn (phase_reflect r),mul_neg]

end Filters

namespace Filters
open QuakeMoments.Filters.Cycle

variable {R : ℝ → ℝ} {F H : Operator} {s x e b L K : ℝ} {r : Resolvent h R}

def raisedMoment (P : Measure Ω) (B : Ω → ℝ → ℝ) (r : Resolvent h R)
    (F : Operator) (s x e : ℝ) := ∫ ω, |inc B r F s x ω / e| ^ 256 ∂P

def boundedPair (P : Measure Ω) (B : Ω → ℝ → ℝ) (r : Resolvent h R)
    (F H : Operator) (s x e K : ℝ) :=
  1 + 2 * (raisedMoment P B r F s 0 e + raisedMoment P B r H s x e) ≤ K

lemma pair_four (x y : ℝ) : x^2*y^2 ≤ 1 + (|x|^256 + |y|^256) := by
  let M := max |x| |y|
  have hx : |x| ≤ M := le_max_left _ _
  have hy : |y| ≤ M := le_max_right _ _
  have hp : 0 ≤ M := (abs_nonneg x).trans hx
  calc
    _ ≤ M^2*M^2 := by rw [← sq_abs x,← sq_abs y]; gcongr
    _ = M^4 := by ring
    _ ≤ _ := by
      rcases le_total M 1 with h|h
      · exact le_add_of_le_of_nonneg (pow_le_one₀ hp h) (by positivity)
      exact le_add_of_nonneg_of_le zero_le_one ((pow_le_pow_right₀ h (by decide : 4 ≤ 256)).trans
        (Cutoff.max_pow _ _ _))

variable [IsProbabilityMeasure P]

lemma pair_bounds (hL : 1 ≤ L) {X Y : Ω → ℝ}
    (hx : MemLp X 256 P) (hy : MemLp Y 256 P)
    (hK : 1 + 2 * ((∫ ω, |X ω| ^ 256 ∂P) + ∫ ω, |Y ω| ^ 256 ∂P) ≤ K) :
    let A := ∫ ω, X ω ^ 2 * Y ω ^ 2 ∂P
    let U := ∫ ω, X ω ^ 3 * Y ω ^ 2 ∂P
    A ≤ K ∧ |U| ≤ K ∧ |U| ≤ L*A + K/L^220 ∧
      |∫ ω, X ω ^ 2 * Y ω ^ 3 ∂P| ≤ L*A + K/L^220 := by
  have hpow {Z : Ω → ℝ} (hz : MemLp Z 256 P) := power_integrable hz (by decide : 256 ≤ 256)
  have ha : Integrable (fun ω => |X ω| ^ 256) P := by
    simp only [Even.pow_abs (by decide : Even 256)]; exact hpow hx
  have hb : Integrable (fun ω => |Y ω| ^ 256) P := by
    simp only [Even.pow_abs (by decide : Even 256)]; exact hpow hy
  have hl : Integrable (fun ω => 1 + (|X ω|^256 + |Y ω|^256)) P :=
    (integrable_const _).add (ha.add hb)
  have hi : Integrable (fun ω => X ω^2 * Y ω^2) P := by
    apply hl.mono' ((hx.aestronglyMeasurable.pow _).mul (hy.aestronglyMeasurable.pow _))
    exact ae_of_all _ fun ω => by
      change ‖X ω ^ 2 * Y ω ^ 2‖ ≤ _
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact pair_four _ _
  have hA := integral_mono hi hl (fun ω => pair_four (X ω) (Y ω))
  have hab : Integrable (fun ω => |X ω|^256 + |Y ω|^256) P := ha.add hb
  rw [integral_add (integrable_const _) hab,integral_add ha hb,integral_const,
    probReal_univ,one_smul] at hA
  have h1 := Cutoff.mixed_five (le_refl 1) hi ha hb
  rw [one_mul,one_pow,div_one] at h1
  have h2 := Cutoff.mixed_five hL hi ha hb
  have hj : Integrable (fun ω => Y ω^2 * X ω^2) P := by simpa only [mul_comm] using hi
  have h3 := Cutoff.mixed_five hL hj hb ha
  simp_rw [mul_comm (Y _ ^ 3),mul_comm (Y _ ^ 2),add_comm (∫ ω, |Y ω| ^ 256 ∂P)] at h3
  have hh : 0 ≤ (∫ ω, |X ω| ^ 256 ∂P) + ∫ ω, |Y ω| ^ 256 ∂P :=
    add_nonneg (integral_nonneg fun _ => by positivity) (integral_nonneg fun _ => by positivity)
  have hp : 0 < L := by linarith
  have he := (div_le_div_of_nonneg_left hh (by positivity : 0 < L^220)
    (pow_le_pow_right₀ hL (by decide : 220 ≤ 251))).trans
    (div_le_div_of_nonneg_right (show (∫ ω, |X ω| ^ 256 ∂P) + (∫ ω, |Y ω| ^ 256 ∂P) ≤ K
      by linarith only [hh,hK]) (by positivity))
  exact ⟨by linarith only [hA,hK,hh],by linarith only [h1,hA,hK],
    h2.trans (add_le_add le_rfl he),h3.trans (add_le_add le_rfl he)⟩

lemma boundedPair.estimates (h : boundedPair P B r F H s x e K)
    (hB : IsStationaryBackground P B) (hm : RateMoment P B)
    (h0 : Regular P B s 0) (hv : H.toProd.1 = 0) (hL : 1 ≤ L) :
    pairPower P B r F H s x e 2 2 ≤ K ∧ |pairPower P B r F H s x e 3 2| ≤ K ∧
    |pairPower P B r F H s x e 3 2| ≤ L*pairPower P B r F H s x e 2 2 + K/L^220 ∧
    |pairPower P B r F H s x e 2 3| ≤ L*pairPower P B r F H s x e 2 2 + K/L^220 := by
  have hl {G : Operator} {z : ℝ} (hz : Ready P B G s z) :
      MemLp (fun ω => inc B r G s z ω / e) 256 P := by
    simp only [div_eq_mul_inv]
    apply MemLp.mul_const
    simpa using inc_lp hB (by decide : 0 < 256) hm r hz
  exact pair_bounds hL (hl (G := F) (.inr h0)) (hl (G := H) (z := x) (.inl hv)) h

end Filters

namespace Filters
open QuakeMoments.Filters.Cycle
variable {R : ℝ → ℝ} {s e : ℝ} {r : Resolvent h R}
variable [IsProbabilityMeasure P]

lemma central_fourth (hB : IsBackground P B) (hm : RateMoment P B)
    (r : Resolvent h R) (h0 : Good P B 0) (hs : Good P B s) (e : ℝ) :
    pairPower P B r 1 (difference (phase r)) s 0 e 1 3 =
      fourthMoment P B r (phase r).val s / e^4 / 2 := by
  let V := difference (phase r)
  let X := inc B r 1 s 0
  let Y := inc B r (phase r).val s 0
  let Z := inc B r V s 0
  have hr : Regular P B s 0 := ⟨h0.1,by rw [zero_add]; exact hs.1⟩
  have hv : V.toProd.1 = 0 := by simp [V,difference,phase_fst]
  have hrel : (∫ ω, X ω * Z ω^3 ∂P) = -(∫ ω, Y ω * Z ω^3 ∂P) := by
    have hh := triple_reflect hB r h0 hs 1 1 V hv 0 (fun x _ z => x*z^3) (by fun_prop)
    have h1 : turn (phase r) 1 = (phase r).val := by simp [turn]
    have h2 : turn (phase r) V = -V := difference_turn (phase_reflect r)
    simpa only [h1,h2,neg_zero,inc_neg,neg_neg,neg_mul,integral_neg] using hh
  have hl : MemLp Z 256 P := by
    simpa using inc_lp hB.1 (by decide : 0 < 256) hm r (F := V) (t := s) (x := 0) (.inl hv)
  have hi : MemLp (fun ω => Z ω ^ 3) 2 P := by
    apply (memLp_two_iff_integrable_sq (hl.aestronglyMeasurable.pow (3 : ℕ))).mpr
    change Integrable (fun ω => (Z ω ^ 3) ^ 2) P
    simp_rw [← pow_mul]
    exact power_integrable hl (by decide)
  have hx : Integrable (fun ω => X ω * Z ω^3) P :=
    (inc_sq hB.1 hm r 1 hr).integrable_mul hi
  have hy : Integrable (fun ω => Y ω * Z ω^3) P :=
    (inc_sq hB.1 hm r _ hr).integrable_mul hi
  have he : fourthMoment P B r (phase r).val s = 2 * ∫ ω, X ω * Z ω^3 ∂P := by
    have hah : (∫ ω, Y ω * Z ω^3 ∂P) = -(∫ ω, X ω * Z ω^3 ∂P) := neg_eq_iff_eq_neg.mp hrel.symm
    rw [two_mul,← sub_neg_eq_add,← hah]
    rw [← integral_sub hx hy]
    apply integral_congr_ae
    filter_upwards [inc_sub hB.1 r 1 (phase r).val s 0] with ω hω
    change Z ω ^ 4 = X ω * Z ω ^ 3 - Y ω * Z ω ^ 3
    change Z ω = X ω - Y ω at hω
    rw [← sub_mul,← hω]
    ring
  rw [he,pairPower]
  change (∫ ω, (X ω/e)^1 * (Z ω/e)^3 ∂P) = _
  have hdiv (ω : Ω) : (X ω/e)^1 * (Z ω/e)^3 = X ω * Z ω^3 / e^4 := by
    rw [pow_one,div_pow,div_mul_div_comm,← pow_succ']
  simp_rw [hdiv,integral_div]
  ring

end Filters

namespace Orbit

lemma walk {m : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (f : ℤ → ℝ)
    (hs : ∀ i ∈ band m, i+1 ∈ band m → |f (i+1) - f i| ≤ 2*ε)
    (i : ℤ) (hi : i ∈ band m) :
    |f i - f 0| ≤ count m * ε := by
  have h (j : ℤ) (hj : j ∈ band m) : |f j - f 0| ≤ j.natAbs * (2*ε) := by
    induction j using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have hn : (n:ℤ) ∈ band m := by simp only [band,Finset.mem_Icc] at *; omega
      apply (abs_sub_le _ (f n) _).trans
      apply (add_le_add (hs n hn hj) (ih hn)).trans_eq
      rw [show ((n:ℤ)+1).natAbs = n+1 by omega,Int.natAbs_natCast,Nat.cast_add,Nat.cast_one]
      ring
    | pred n ih =>
      have hn : -(n:ℤ) ∈ band m := by simp only [band,Finset.mem_Icc] at *; omega
      have hk := hs _ hj (by rw [sub_add_cancel]; exact hn)
      rw [sub_add_cancel,abs_sub_comm] at hk
      apply (abs_sub_le _ (f (-n)) _).trans
      apply (add_le_add hk (ih hn)).trans_eq
      rw [show (-(n:ℤ)-1).natAbs = n+1 by omega,Int.natAbs_neg,Int.natAbs_natCast,Nat.cast_add,Nat.cast_one]
      ring
  have hi' : (i.natAbs:ℝ) ≤ (m:ℝ) := by
    exact_mod_cast (show i.natAbs ≤ m by simp only [band,Finset.mem_Icc] at hi; omega)
  rw [count_eq]
  apply (h _ hi).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) hε

end Orbit

end QuakeMoments
