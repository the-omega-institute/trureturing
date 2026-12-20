/- GID: D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel
   generality: G
   mirror-B: D5/B/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Strict positivity of the radial correction and the symmetrized eighth-power kernel. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The paired correction for eighth-power distance potentials

Scalar part of the (p=4) case of Khandhawit, arXiv:2612.17520v1, §1 and
Conjecture 4.3. The dimension can be any real number at least two.
-/

namespace D5.S3.Geometry.Distances.KhandhawitEighthPower.ScalarKernel

noncomputable section

def H1 (u : ℝ) : ℝ := u
def H2 (d u : ℝ) : ℝ := u ^ 2 - 1 / d
def H3 (d u : ℝ) : ℝ := u ^ 3 - 3 * u / (d + 2)
def H4 (d u : ℝ) : ℝ := u ^ 4 - 6 * u ^ 2 / (d + 4) + 3 / ((d + 2) * (d + 4))

def G0 (d t : ℝ) : ℝ := t ^ 4 + 6 * t ^ 2 / d + 3 / (d * (d + 2))
def G1 (d t : ℝ) : ℝ := t ^ 3 + 3 / (d + 2) * t
def G2 (d t : ℝ) : ℝ := t ^ 2 + 1 / (d + 4)
def G3 (t : ℝ) : ℝ := t
def G4 : ℝ := 1

def b1 (d : ℝ) : ℝ := 4 * d / (d + 3)
def b2 (d : ℝ) : ℝ := d * (4 * d + 24 / (d + 4)) / (2 * (d + 3))
def b3 (d : ℝ) : ℝ := 2 * d * (d + 2) / (d + 3)
def b4 (d : ℝ) : ℝ := d * (d + 2) ^ 2 / (2 * (d + 3))

def angularKernel (d u : ℝ) : ℝ := d / (2 * (d + 3)) * ((d + 2) * u ^ 2 + 2 * u - 1) ^ 2

/-- The degree-four instance of equation (2), with the constant coefficient included. -/
theorem distance_expansion {d : ℝ} (hd : 0 < d) (t u : ℝ) :
    (t - u) ^ 4 = G0 d t - 4 * G1 d t * H1 u + 6 * G2 d t * H2 d u -
      4 * G3 t * H3 d u + G4 * H4 d u := by
  have hd0 : 0 < d := hd
  unfold G0 G1 G2 G3 G4 H1 H2 H3 H4
  field_simp
  ring

theorem angular_expansion {d : ℝ} (hd : 2 ≤ d) (u : ℝ) :
    angularKernel d u =
      1 + b1 d * H1 u + b2 d * H2 d u + b3 d * H3 d u + b4 d * H4 d u := by
  have hd0 : 0 < d := by linarith
  unfold angularKernel b1 b2 b3 b4 H1 H2 H3 H4
  field_simp
  ring

theorem angular_diagonal {d : ℝ} (hd : 2 ≤ d) :
    angularKernel d 1 = d * (d + 3) / 2 := by
  have hd0 : 0 < d := by linarith
  unfold angularKernel
  field_simp
  ring

theorem angular_nonneg {d : ℝ} (hd : 2 ≤ d) (u : ℝ) : 0 ≤ angularKernel d u := by
  have hd0 : 0 < d := by linarith
  unfold angularKernel
  positivity

def tau (r : ℝ) : ℝ := (r + r⁻¹) / 2

private def gap (x y : ℝ) : ℝ := (x - y) ^ 2 / (4 * x * y)

private theorem gap_comm (x y : ℝ) : gap x y = gap y x := by
  unfold gap
  rw [show (x - y) ^ 2 = (y - x) ^ 2 by ring, show 4 * x * y = 4 * y * x by ring]

private theorem gap_self (x : ℝ) : gap x x = 0 := by simp [gap]

private theorem gap_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 ≤ gap x y := by
  unfold gap
  positivity

private theorem gap_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    0 < gap x y := by
  unfold gap
  exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by positivity)

theorem tau_ge_one {r : ℝ} (hr : 0 < r) : 1 ≤ tau r := by
  unfold tau
  rw [inv_eq_one_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have h : 0 ≤ (r - 1) ^ 2 / r := by positivity
  have he : (r - 1) ^ 2 / r = r + 1 / r - 2 := by field_simp; ring
  linarith

private theorem tau_ratio_sub_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    tau (x / y) - 1 = 2 * gap x y := by
  unfold tau gap
  field_simp
  ring

private theorem gap_ratio (x : ℝ) {y : ℝ} (hy : 0 < y) :
    gap (x / y) 1 = gap x y := by
  by_cases hx : x = 0
  · simp [hx, gap]
  unfold gap
  field_simp

private theorem gap_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    gap x 1 ≤ gap y 1 := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := hx0.trans_le hxy
  have hxy1 : 1 ≤ x * y := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr (hx.trans hxy))]
  unfold gap
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have h := mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hxy1)
  nlinarith

private theorem gap_pow_two {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    gap (x ^ 2) (y ^ 2) = 4 * gap x y * (1 + gap x y) := by
  unfold gap
  field_simp
  ring

private theorem gap_pow_three {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    gap (x ^ 3) (y ^ 3) = gap x y * (3 + 4 * gap x y) ^ 2 := by
  unfold gap
  field_simp
  ring

private theorem gap_pow_four {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    gap (x ^ 4) (y ^ 4) = 16 * gap x y * (1 + gap x y) * (1 + 2 * gap x y) ^ 2 := by
  unfold gap
  field_simp
  ring

private theorem tau_gap_le {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    gap (tau r) (tau s) ≤ gap r s := by
  have ht : 0 < tau r := lt_of_lt_of_le (by norm_num) (tau_ge_one hr)
  have hw : 0 < tau s := lt_of_lt_of_le (by norm_num) (tau_ge_one hs)
  have he : gap (tau r) (tau s) =
      gap r s * ((r * s - 1) ^ 2 / ((r ^ 2 + 1) * (s ^ 2 + 1))) := by
    unfold gap tau
    have hpr : r + r⁻¹ ≠ 0 := by positivity
    have hps : s + s⁻¹ ≠ 0 := by positivity
    have hr2 : r ^ 2 + 1 ≠ 0 := by positivity
    have hs2 : s ^ 2 + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [he]
  apply mul_le_of_le_one_right (gap_nonneg hr hs)
  apply (div_le_one (by positivity)).2
  nlinarith [sq_nonneg (r + s)]

private theorem tau_gap_four_le {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    gap ((tau r) ^ 4) ((tau s) ^ 4) ≤ gap (r ^ 4) (s ^ 4) := by
  have ht : 0 < tau r := lt_of_lt_of_le (by norm_num) (tau_ge_one hr)
  have hw : 0 < tau s := lt_of_lt_of_le (by norm_num) (tau_ge_one hs)
  rw [gap_pow_four ht hw, gap_pow_four hr hs]
  have h := tau_gap_le hr hs
  have hz := gap_nonneg ht hw
  have hz' := gap_nonneg hr hs
  gcongr

private theorem G1_gap_bounds {d t w : ℝ} (hd : 2 ≤ d) (hw : 1 ≤ w) (hwt : w ≤ t) :
    gap (t ^ 2) (w ^ 2) ≤ gap (G1 d t) (G1 d w) ∧
      gap (G1 d t) (G1 d w) ≤ gap (t ^ 3) (w ^ 3) := by
  have hd0 : 0 < d := by linarith
  have ht := hw.trans hwt
  have hw0 : 0 < w := by linarith
  have ht0 : 0 < t := by linarith
  let a : ℝ := 3 / (d + 2)
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by
    dsimp [a]
    apply (div_le_one (by positivity)).2
    linarith
  have hG : 0 < G1 d w := by change 0 < w ^ 3 + a * w; positivity
  have h2 : t ^ 2 / w ^ 2 ≤ G1 d t / G1 d w := by
    apply (div_le_div_iff₀ (by positivity) hG).2
    change t ^ 2 * (w ^ 3 + a * w) ≤ (t ^ 3 + a * t) * w ^ 2
    have htw : 1 ≤ t * w := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hw)]
    have h := mul_nonneg (mul_nonneg (mul_nonneg ht0.le hw0.le)
      (sub_nonneg.mpr hwt)) (sub_nonneg.mpr (ha1.trans htw))
    linarith only [show (t ^ 3 + a * t) * w ^ 2 - t ^ 2 * (w ^ 3 + a * w) =
      t * w * (t - w) * (t * w - a) by ring, h]
  have h3 : G1 d t / G1 d w ≤ t ^ 3 / w ^ 3 := by
    apply (div_le_div_iff₀ hG (by positivity)).2
    change (t ^ 3 + a * t) * w ^ 3 ≤ t ^ 3 * (w ^ 3 + a * w)
    have hs : w ^ 2 ≤ t ^ 2 := by gcongr
    have h := mul_nonneg (mul_nonneg (mul_nonneg ha.le ht0.le) hw0.le)
      (sub_nonneg.mpr hs)
    linarith only [show t ^ 3 * (w ^ 3 + a * w) - (t ^ 3 + a * t) * w ^ 3 =
      a * t * w * (t ^ 2 - w ^ 2) by ring, h]
  have hone : 1 ≤ t ^ 2 / w ^ 2 := by
    apply (one_le_div (by positivity)).2
    gcongr
  rw [← gap_ratio _ (show 0 < w ^ 2 by positivity), ← gap_ratio _ hG,
    ← gap_ratio _ (show 0 < w ^ 3 by positivity)]
  exact ⟨gap_mono hone h2, gap_mono (hone.trans h2) h3⟩

private theorem G2_gap_bounds {d t w : ℝ} (hd : 2 ≤ d) (ht : 1 ≤ t) (hw : 1 ≤ w) :
    (36 / 49 : ℝ) * gap (t ^ 2) (w ^ 2) ≤ gap (G2 d t) (G2 d w) ∧
      gap (G2 d t) (G2 d w) ≤ gap (t ^ 2) (w ^ 2) := by
  have hd0 : 0 < d := by linarith
  have ht0 : 0 < t := by linarith
  have hw0 : 0 < w := by linarith
  let a : ℝ := 1 / (d + 4)
  have ha : 0 < a := by dsimp [a]; positivity
  have ha6 : a ≤ 1 / 6 := by
    dsimp [a]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hratio {x : ℝ} (hx : 1 ≤ x) :
      (6 / 7 : ℝ) ≤ x ^ 2 / (x ^ 2 + a) ∧ x ^ 2 / (x ^ 2 + a) ≤ 1 := by
    have hx0 : 0 < x := by linarith
    have hx2 : 1 ≤ x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
    constructor
    · apply (le_div_iff₀ (by positivity)).2
      linarith
    · exact (div_le_one (by positivity)).2 (by linarith)
  change _ ≤ gap (t ^ 2 + a) (w ^ 2 + a) ∧ gap (t ^ 2 + a) (w ^ 2 + a) ≤ _
  have he : gap (t ^ 2 + a) (w ^ 2 + a) =
      gap (t ^ 2) (w ^ 2) * (t ^ 2 / (t ^ 2 + a) * (w ^ 2 / (w ^ 2 + a))) := by
    unfold gap
    field_simp
    ring
  rw [he]
  have hg := gap_nonneg (show 0 < t ^ 2 by positivity) (show 0 < w ^ 2 by positivity)
  have hb : (36 / 49 : ℝ) ≤ t ^ 2 / (t ^ 2 + a) * (w ^ 2 / (w ^ 2 + a)) := by
    calc
      (36 / 49 : ℝ) = (6 / 7) * (6 / 7) := by norm_num
      _ ≤ _ := mul_le_mul (hratio ht).1 (hratio hw).1 (by norm_num) (by positivity)
  exact ⟨by rw [mul_comm (36 / 49 : ℝ)]; exact mul_le_mul_of_nonneg_left hb hg,
    mul_le_of_le_one_right hg (by
      have h := mul_le_mul (hratio ht).2 (hratio hw).2 (by positivity) (by norm_num : (0 : ℝ) ≤ 1)
      simpa using h)⟩

private theorem b1_le_four {d : ℝ} (hd : 2 ≤ d) : b1 d ≤ 4 := by
  unfold b1
  apply (div_le_iff₀ (by linarith)).2
  linarith

private theorem b2_div_le_two {d : ℝ} (hd : 2 ≤ d) : b2 d / d ≤ 2 := by
  have hd0 : 0 < d := by linarith
  have hd3 : 0 < d + 3 := by linarith
  have h : 24 / (d + 4) ≤ (12 : ℝ) := by
    apply (div_le_iff₀ (by linarith)).2
    linarith
  unfold b2
  rw [mul_div_assoc, mul_div_cancel_left₀ _ hd0.ne']
  apply (div_le_iff₀ (by positivity)).2
  linarith

private theorem b3_ge_three {d : ℝ} (hd : 2 ≤ d) : 3 ≤ b3 d := by
  unfold b3
  apply (le_div_iff₀ (by linarith)).2
  nlinarith [sq_nonneg (d - 2)]

private theorem b3_linear {d : ℝ} (hd : 2 ≤ d) :
    b3 d * 3 / (d + 2) = 3 / 2 * b1 d := by
  have hd2 : 0 < d + 2 := by linarith
  have hd3 : 0 < d + 3 := by linarith
  unfold b3 b1
  field_simp
  ring

private def P0 (d v : ℝ) : ℝ :=
  16 - 4 * b2 d / d - (15 / 2) * b1 d * v + (4 * (36 / 49) * b2 d - b3 d) * v ^ 2

private def P1 (d v : ℝ) : ℝ :=
  80 - 4 * b2 d / d - 24 * b1 d * v + 4 * (36 / 49) * b2 d * v ^ 2

/-- Complete the square after clearing denominators. The discriminant has strictly
positive coefficients with its sign reversed and the dimension shifted by two. -/
private theorem P0_pos {d : ℝ} (hd : 2 ≤ d) (v : ℝ) : 0 < P0 d v := by
  let x := d - 2
  let C : ℝ := 336 + 112 * x + 8 * x ^ 2
  let L : ℝ := 360 + 240 * x + 30 * x ^ 2
  let Q : ℝ := 5664 + 5480 * x + 1704 * x ^ 2 + 190 * x ^ 3
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hd0 : 0 < d := by linarith
  have hd3 : 0 < d + 3 := by linarith
  have hd4 : 0 < d + 4 := by linarith
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hclear : 49 * (d + 3) * (d + 4) * P0 d v = 49 * C - 49 * L * v + Q * v ^ 2 := by
    dsimp [P0, C, L, Q, x, b1, b2, b3]
    field_simp
    ring
  have hdisc : 4 * C * Q - 49 * L ^ 2 =
      1262016 + 1435392 * x + 1045664 * x ^ 2 + 488512 * x ^ 3 +
        95548 * x ^ 4 + 6080 * x ^ 5 := by dsimp [C, L, Q]; ring
  have hdisc_pos : 0 < 4 * C * Q - 49 * L ^ 2 := by rw [hdisc]; positivity
  have hprod : 0 < 4 * Q * (49 * C - 49 * L * v + Q * v ^ 2) := by
    calc
      0 < 49 * (4 * C * Q - 49 * L ^ 2) + (2 * Q * v - 49 * L) ^ 2 := by positivity
      _ = _ := by ring
  exact pos_of_mul_pos_right (hclear ▸ pos_of_mul_pos_right hprod (by positivity))
    (by positivity)

private theorem P1_pos {d v : ℝ} (hd : 2 ≤ d) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    0 < P1 d v := by
  have h := P0_pos hd v
  have hlin := mul_le_mul_of_nonneg_right (b1_le_four hd) hv
  have hquadr := mul_le_mul_of_nonneg_right (b3_ge_three hd) (sq_nonneg v)
  have hfact := mul_nonneg (sub_nonneg.mpr hv1) (show 0 ≤ 63 - 3 * v by linarith)
  unfold P0 P1 at *
  linarith

/-- A scalar bound for equation (6), with the common factor of two removed. -/
private theorem scalar_pos {d u A B R z : ℝ} (hd : 2 ≤ d)
    (hu0 : -1 ≤ u) (_hu1 : u ≤ 1) (hz : 0 < z)
    (hA0 : 4 * z * (1 + z) ≤ A) (hA1 : A ≤ z * (3 + 4 * z) ^ 2)
    (hB0 : (36 / 49) * (4 * z * (1 + z)) ≤ B) (hB1 : B ≤ 4 * z * (1 + z))
    (hR : 16 * z * (1 + z) * (1 + 2 * z) ^ 2 ≤ R) :
    0 < R + b1 d * A * H1 u + b2 d * B * H2 d u + b3 d * z * H3 d u := by
  have hd0 : 0 < d := by linarith
  have hb1 : 0 < b1 d := by unfold b1; positivity
  have hb2 : 0 < b2 d := by unfold b2; positivity
  have hb3 : 0 < b3 d := by unfold b3; positivity
  have hBd := mul_le_mul_of_nonneg_left hB1 (show 0 ≤ b2 d / d by positivity)
  have hlin :
      b3 d * z * (3 * u / (d + 2)) = (3 / 2) * b1 d * z * u := by
    linear_combination (z * u) * b3_linear hd
  have hnormalize :
      R + b1 d * A * H1 u + b2 d * B * H2 d u + b3 d * z * H3 d u =
        R - (b2 d / d) * B + b1 d * A * u - (3 / 2) * b1 d * z * u +
          b2 d * B * u ^ 2 + b3 d * z * u ^ 3 := by
    unfold H1 H2 H3
    linear_combination -hlin
  rw [hnormalize]
  by_cases hu : 0 ≤ u
  · have hA : (3 / 2) * z ≤ A := by nlinarith [sq_nonneg z]
    have hAB := mul_le_mul_of_nonneg_right hA (show 0 ≤ b1 d * u by positivity)
    have hB : 0 ≤ B := le_trans (by positivity) hB0
    have hR4 : 4 * (4 * z * (1 + z)) ≤ R := by
      calc
        _ ≤ 16 * z * (1 + z) * (1 + 2 * z) ^ 2 := by
          have hone : 1 ≤ (1 + 2 * z) ^ 2 := by nlinarith [sq_nonneg z]
          nlinarith only [mul_le_mul_of_nonneg_left hone
            (show 0 ≤ 16 * z * (1 + z) by positivity)]
        _ ≤ R := hR
    have hb := mul_le_mul_of_nonneg_right (b2_div_le_two hd)
      (show 0 ≤ 4 * z * (1 + z) by positivity)
    have hpos : 0 < 2 * (4 * z * (1 + z)) := by positivity
    have hquad : 0 ≤ b2 d * B * u ^ 2 := by positivity
    have hcub : 0 ≤ b3 d * z * u ^ 3 := by positivity
    linarith only [hBd, hAB, hR4, hb, hpos, hquad, hcub]
  · let v := -u
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have hv1 : v ≤ 1 := by dsimp [v]; linarith
    have he : u = -v := by simp [v]
    rw [he]
    have hA := mul_le_mul_of_nonneg_right hA1 (show 0 ≤ b1 d * v by positivity)
    have hB := mul_le_mul_of_nonneg_right hB0 (show 0 ≤ b2 d * v ^ 2 by positivity)
    have hC : v ^ 3 ≤ v ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_left hv1 (sq_nonneg v)]
    have hcub := mul_le_mul_of_nonneg_left hC (show 0 ≤ b3 d * z by positivity)
    have hP2 : 0 ≤ 128 - 16 * b1 d * v := by
      have h := mul_le_mul (b1_le_four hd) hv1 hv (by norm_num : (0 : ℝ) ≤ 4)
      linarith
    have hcertificate : 0 < z *
        (P0 d v + P1 d v * z + (128 - 16 * b1 d * v) * z ^ 2 + 64 * z ^ 3) := by
      have hp0 := P0_pos hd v
      have hp1 := P1_pos hd hv hv1
      positivity
    have hpoly :
        z * (P0 d v + P1 d v * z + (128 - 16 * b1 d * v) * z ^ 2 + 64 * z ^ 3) =
          16 * z * (1 + z) * (1 + 2 * z) ^ 2 -
            (b2 d / d) * (4 * z * (1 + z)) -
            (z * (3 + 4 * z) ^ 2) * (b1 d * v) + (3 / 2) * b1 d * z * v +
            (36 / 49) * (4 * z * (1 + z)) * (b2 d * v ^ 2) -
            b3 d * z * v ^ 2 := by
      unfold P0 P1
      ring
    rw [hpoly] at hcertificate
    linarith only [hBd, hA, hB, hcub, hR, hcertificate]

private def correctionGap (d r s u : ℝ) : ℝ :=
  gap (r ^ 4) (s ^ 4) +
    b1 d * gap (G1 d (tau r)) (G1 d (tau s)) * H1 u +
    b2 d * gap (G2 d (tau r)) (G2 d (tau s)) * H2 d u +
    b3 d * gap (G3 (tau r)) (G3 (tau s)) * H3 d u

private theorem correctionGap_comm (d r s u : ℝ) :
    correctionGap d r s u = correctionGap d s r u := by
  unfold correctionGap
  rw [gap_comm (r ^ 4), gap_comm (G1 d (tau r)), gap_comm (G2 d (tau r)),
    gap_comm (G3 (tau r))]

private theorem correctionGap_pos_of_tau_lt {d r s u : ℝ} (hd : 2 ≤ d)
    (hr : 0 < r) (hs : 0 < s) (ht : tau s < tau r)
    (hu0 : -1 ≤ u) (hu1 : u ≤ 1) : 0 < correctionGap d r s u := by
  have ht1 := tau_ge_one hr
  have hw1 := tau_ge_one hs
  have ht0 : 0 < tau r := by linarith
  have hw0 : 0 < tau s := by linarith
  have hz := gap_pos ht0 hw0 ht.ne'
  obtain ⟨hA0, hA1⟩ := G1_gap_bounds hd hw1 ht.le
  obtain ⟨hB0, hB1⟩ := G2_gap_bounds hd ht1 hw1
  have hR := tau_gap_four_le hr hs
  rw [gap_pow_two ht0 hw0] at hA0 hB0 hB1
  rw [gap_pow_three ht0 hw0] at hA1
  rw [gap_pow_four ht0 hw0] at hR
  exact scalar_pos hd hu0 hu1 hz hA0 hA1 hB0 hB1 hR

private theorem correctionGap_pos {d r s u : ℝ} (hd : 2 ≤ d)
    (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s)
    (hu0 : -1 ≤ u) (hu1 : u ≤ 1) : 0 < correctionGap d r s u := by
  rcases lt_trichotomy (tau s) (tau r) with ht | ht | ht
  · exact correctionGap_pos_of_tau_lt hd hr hs ht hu0 hu1
  · have hpow : r ^ 4 ≠ s ^ 4 := by
      rcases lt_or_gt_of_ne hrs with h | h
      · exact (pow_lt_pow_left₀ h hr.le (by decide : 4 ≠ 0)).ne
      · exact (pow_lt_pow_left₀ h hs.le (by decide : 4 ≠ 0)).ne'
    have hg := gap_pos (show 0 < r ^ 4 by positivity) (show 0 < s ^ 4 by positivity) hpow
    simpa [correctionGap, ht, gap_self] using hg
  · rw [correctionGap_comm]
    exact correctionGap_pos_of_tau_lt hd hs hr ht hu0 hu1

/-- The factors (A) and (B_ell) in equations (5) and (6). -/
def radialAverage (r s : ℝ) : ℝ := tau (r ^ 4 / s ^ 4)
def harmonicAverage1 (d r s : ℝ) : ℝ := tau (G1 d (tau r) / G1 d (tau s))
def harmonicAverage2 (d r s : ℝ) : ℝ := tau (G2 d (tau r) / G2 d (tau s))
def harmonicAverage3 (r s : ℝ) : ℝ := tau (G3 (tau r) / G3 (tau s))

def correction (d r s u : ℝ) : ℝ :=
  radialAverage r s - 1 +
    b1 d * (harmonicAverage1 d r s - 1) * H1 u +
    b2 d * (harmonicAverage2 d r s - 1) * H2 d u +
    b3 d * (harmonicAverage3 r s - 1) * H3 d u

/-- The correction in the source notation, before division by (A-1). -/
private theorem correction_eq_gap {d r s u : ℝ} (hd : 2 ≤ d) (hr : 0 < r) (hs : 0 < s) :
    correction d r s u = 2 * correctionGap d r s u := by
  have hd0 : 0 < d := by linarith
  have ht : 0 < tau r := by have := tau_ge_one hr; linarith
  have hw : 0 < tau s := by have := tau_ge_one hs; linarith
  have h1t : 0 < G1 d (tau r) := by unfold G1; positivity
  have h1w : 0 < G1 d (tau s) := by unfold G1; positivity
  have h2t : 0 < G2 d (tau r) := by unfold G2; positivity
  have h2w : 0 < G2 d (tau s) := by unfold G2; positivity
  unfold correction correctionGap radialAverage harmonicAverage1 harmonicAverage2 harmonicAverage3
  rw [tau_ratio_sub_one (show 0 < r ^ 4 by positivity) (show 0 < s ^ 4 by positivity),
    tau_ratio_sub_one h1t h1w, tau_ratio_sub_one h2t h2w,
    tau_ratio_sub_one (show 0 < G3 (tau r) from ht) (show 0 < G3 (tau s) from hw)]
  ring

/-- Strict positivity of the unequal-radius correction of (5).
The dimension parameter is real and at least two. -/
theorem unequal_radius_correction_pos {d r s u : ℝ} (hd : 2 ≤ d) (hr : 0 < r)
    (hs : 0 < s) (hrs : r ≠ s) (hu0 : -1 ≤ u) (hu1 : u ≤ 1) :
    0 < correction d r s u := by
  rw [correction_eq_gap hd hr hs]
  have := correctionGap_pos hd hr hs hrs hu0 hu1
  positivity

/-- Equation (6) is positive for all distinct positive radii. -/
def M4 (d r s u : ℝ) : ℝ :=
  1 + b1 d * ((harmonicAverage1 d r s - 1) / (radialAverage r s - 1)) * H1 u +
    b2 d * ((harmonicAverage2 d r s - 1) / (radialAverage r s - 1)) * H2 d u +
    b3 d * ((harmonicAverage3 r s - 1) / (radialAverage r s - 1)) * H3 d u

private theorem radialAverage_sub_one_pos {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r ≠ s) : 0 < radialAverage r s - 1 := by
  have hpow : r ^ 4 ≠ s ^ 4 := by
    rcases lt_or_gt_of_ne hrs with h | h
    · exact (pow_lt_pow_left₀ h hr.le (by decide : 4 ≠ 0)).ne
    · exact (pow_lt_pow_left₀ h hs.le (by decide : 4 ≠ 0)).ne'
  have hg := gap_pos (show 0 < r ^ 4 by positivity) (show 0 < s ^ 4 by positivity) hpow
  unfold radialAverage
  rw [tau_ratio_sub_one (show 0 < r ^ 4 by positivity) (show 0 < s ^ 4 by positivity)]
  positivity

theorem correction_factor {d r s u : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    correction d r s u = (radialAverage r s - 1) * M4 d r s u := by
  have ha := radialAverage_sub_one_pos hr hs hrs
  unfold correction M4
  field_simp

theorem M4_pos {d r s u : ℝ} (hd : 2 ≤ d) (hr : 0 < r) (hs : 0 < s)
    (hrs : r ≠ s) (hu0 : -1 ≤ u) (hu1 : u ≤ 1) : 0 < M4 d r s u := by
  have h := unequal_radius_correction_pos hd hr hs hrs hu0 hu1
  rw [correction_factor hr hs hrs] at h
  exact pos_of_mul_pos_right h (radialAverage_sub_one_pos hr hs hrs).le

/-- The row kernel from §1.3 uses radial weights r^4 times G evaluated at tau r. -/
def f1 (d r : ℝ) : ℝ := r ^ 4 * G1 d (tau r)
def f2 (d r : ℝ) : ℝ := r ^ 4 * G2 d (tau r)
def f3 (r : ℝ) : ℝ := r ^ 4 * G3 (tau r)
def f4 (r : ℝ) : ℝ := r ^ 4 * G4

def rowKernel (d r s u : ℝ) : ℝ :=
  1 + b1 d * (f1 d r / f1 d s) * H1 u +
    b2 d * (f2 d r / f2 d s) * H2 d u +
    b3 d * (f3 r / f3 s) * H3 d u +
    b4 d * (f4 r / f4 s) * H4 d u

def W4 (d r s u : ℝ) : ℝ :=
  s ^ 8 * rowKernel d r s u + r ^ 8 * rowKernel d s r u

private theorem weighted_ratio_eq {r s a b : ℝ} (hr : 0 < r) (hs : 0 < s)
    (ha : 0 < a) (hb : 0 < b) :
    s ^ 8 * (r ^ 4 * a / (s ^ 4 * b)) + r ^ 8 * (s ^ 4 * b / (r ^ 4 * a)) =
      2 * (r * s) ^ 4 * tau (a / b) := by
  unfold tau
  field_simp

theorem W4_normalization {d r s u : ℝ} (hd : 2 ≤ d) (hr : 0 < r) (hs : 0 < s) :
    W4 d r s u = 2 * (r * s) ^ 4 * (angularKernel d u + correction d r s u) := by
  have hd0 : 0 < d := by linarith
  have ht : 0 < tau r := by have := tau_ge_one hr; linarith
  have hw : 0 < tau s := by have := tau_ge_one hs; linarith
  have h1t : 0 < G1 d (tau r) := by unfold G1; positivity
  have h1w : 0 < G1 d (tau s) := by unfold G1; positivity
  have h2t : 0 < G2 d (tau r) := by unfold G2; positivity
  have h2w : 0 < G2 d (tau s) := by unfold G2; positivity
  have h0 : s ^ 8 + r ^ 8 = 2 * (r * s) ^ 4 * radialAverage r s := by
    unfold radialAverage tau
    field_simp
    ring
  have h4 : tau (G4 / G4) = 1 := by norm_num [tau, G4]
  rw [angular_expansion hd]
  unfold W4 rowKernel f1 f2 f3 f4 correction harmonicAverage1 harmonicAverage2 harmonicAverage3
  linear_combination h0 +
    (b1 d * H1 u) * weighted_ratio_eq hr hs h1t h1w +
    (b2 d * H2 d u) * weighted_ratio_eq hr hs h2t h2w +
    (b3 d * H3 d u) * weighted_ratio_eq hr hs (show 0 < G3 (tau r) from ht)
      (show 0 < G3 (tau s) from hw) +
    (b4 d * H4 d u) * weighted_ratio_eq hr hs (show 0 < G4 by norm_num [G4])
      (show 0 < G4 by norm_num [G4]) +
    (2 * (r * s) ^ 4 * b4 d * H4 d u) * h4

theorem W4_pos_of_ne {d r s u : ℝ} (hd : 2 ≤ d) (hr : 0 < r) (hs : 0 < s)
    (hrs : r ≠ s) (hu0 : -1 ≤ u) (hu1 : u ≤ 1) : 0 < W4 d r s u := by
  rw [W4_normalization hd hr hs]
  have h : 0 < correction d r s u := by
    rw [correction_factor hr hs hrs]
    exact mul_pos (radialAverage_sub_one_pos hr hs hrs) (M4_pos hd hr hs hrs hu0 hu1)
  have hk := angular_nonneg hd u
  positivity

theorem W4_self {d r u : ℝ} (hd : 2 ≤ d) (hr : 0 < r) :
    W4 d r r u = 2 * r ^ 8 * angularKernel d u := by
  rw [W4_normalization hd hr hr, correction_eq_gap hd hr hr]
  simp only [correctionGap, gap_self, mul_zero, zero_add]
  ring

theorem W4_nonneg {d r s u : ℝ} (hd : 2 ≤ d) (hr : 0 < r) (hs : 0 < s)
    (hu0 : -1 ≤ u) (hu1 : u ≤ 1) : 0 ≤ W4 d r s u := by
  by_cases h : r = s
  · subst s
    rw [W4_self hd hr]
    have := angular_nonneg hd u
    positivity
  · exact (W4_pos_of_ne hd hr hs h hu0 hu1).le


end
end D5.S3.Geometry.Distances.KhandhawitEighthPower.ScalarKernel
