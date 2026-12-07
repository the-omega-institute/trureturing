/- GID: D5/S3/Quantum/Measurement/UniformCertification/ComplexDistances
   generality: I
   mirror-B: D5/B/S3/Quantum/Measurement/UniformCertification/ComplexDistances
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Nine squared distances determine the five complex singlet coefficients up to a common phase. -/

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Measurement.UniformCertification

open Complex

private def dot (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im

private theorem orthogonal_plane {a u v t : ℂ}
    (ha : dot a u = 0) (hv : dot v u = 0) (ht : dot v t = 0)
    (hat : dot a t = 3) (hu : u ≠ 0) : v = 0 := by
  unfold dot at *
  have hdet : v.re * a.im - v.im * a.re = 0 := by
    by_cases hr : u.re = 0
    · have hi : u.im ≠ 0 := fun h => hu (Complex.ext (by simpa) (by simpa))
      apply (mul_left_inj' hi).mp
      linear_combination v.re * ha - a.re * hv
    · apply (mul_left_inj' hr).mp
      linear_combination a.im * hv - v.im * ha
  apply Complex.ext
  · change v.re = 0
    have h : -(3 * v.re) = 0 := by
      linear_combination v.re * hat - a.re * ht - t.im * hdet
    linarith
  · change v.im = 0
    have h : -(3 * v.im) = 0 := by
      linear_combination v.im * hat - a.im * ht + t.re * hdet
    linarith

private theorem distance_linear {a b c : ℂ} {k : ℝ}
    (h : normSq (a - b) - normSq (a - c) - normSq b + normSq c = 2 * k) :
    dot a (c - b) = k := by
  simp only [dot, normSq_apply, sub_re, sub_im] at *
  linear_combination h / 2

private theorem norm_cancel {z : ℂ} (h : z.re * z.re + z.im * z.im = 0) : z = 0 :=
  normSq_eq_zero.mp (by simpa only [normSq_apply] using h)

/-- The nine cross-distances from three fixed-side vertices, one at zero, to
the other three vertices determine this complex configuration up to phase. -/
theorem complex_distances (a b c d e : ℂ)
    (hb : normSq b = 16) (hc : normSq c = 9) (he : normSq e = 25)
    (hab : normSq (a - b) = 49) (hac : normSq (a - c) = 36) (hae : normSq (a - e) = 64)
    (hdb : normSq (d - b) = 16) (hdc : normSq (d - c) = 25) (hde : normSq (d - e) = 9) :
    ∃ w : ℂ, normSq w = 1 ∧ a = 3 * w ∧ b = -4 * w ∧ c = -3 * w ∧
      d = -8 * w ∧ e = -5 * w := by
  let t := c - b
  let s := e - b
  let u := t + s
  let v := 8 * a + 3 * d
  have hat : dot a t = 3 := distance_linear (by rw [hab, hac, hb, hc]; norm_num)
  have has : dot a s = -3 := distance_linear (by rw [hab, hae, hb, he]; norm_num)
  have hdt : dot d t = -8 := distance_linear (by rw [hdb, hdc, hb, hc]; norm_num)
  have hds : dot d s = 8 := distance_linear (by rw [hdb, hde, hb, he]; norm_num)
  by_cases hu : u = 0
  · have hc' : c = b + t := by dsimp [t]; ring
    have he' : e = b - t := by dsimp [u, t, s] at hu ⊢; linear_combination hu
    rw [hc'] at hc
    rw [he'] at he
    have ht : normSq t = 1 := by
      simp only [normSq_apply, add_re, add_im, sub_re, sub_im] at hb hc he ⊢
      linear_combination (hc + he) / 2 - hb
    have hb' : b = -4 * t := by
      apply sub_eq_zero.mp
      apply norm_cancel
      simp only [normSq_apply, add_re, add_im, sub_re, sub_im] at hb hc he ht
      simp [neg_mul, mul_re, mul_im]
      linear_combination hb + 2 * (hc - he) + 16 * ht
    rw [hb'] at hab hdb
    have ha' : a = 3 * t := by
      apply sub_eq_zero.mp
      apply norm_cancel
      simp [normSq_apply, dot, sub_re, sub_im, neg_mul, mul_re, mul_im] at hab ht hat ⊢
      linear_combination hab - 14 * hat - 7 * ht
    have hd' : d = -8 * t := by
      apply sub_eq_zero.mp
      apply norm_cancel
      simp [normSq_apply, dot, neg_mul, mul_re, mul_im] at hdb ht hdt ⊢
      linear_combination hdb + 8 * hdt + 48 * ht
    exact ⟨t, ht, ha', hb', by rw [hc', hb']; ring, hd', by rw [he', hb']; ring⟩
  · have hau : dot a u = 0 := by
      simp only [dot, u, add_re, add_im] at hat has ⊢
      linear_combination hat + has
    have hvu : dot v u = 0 := by
      simp [dot, v, u, add_re, add_im, mul_re, mul_im] at hat has hdt hds ⊢
      linear_combination 8 * hat + 8 * has + 3 * hdt + 3 * hds
    have hvt : dot v t = 0 := by
      simp [dot, v, add_re, add_im, mul_re, mul_im] at hat hdt ⊢
      linear_combination 8 * hat + 3 * hdt
    have hv := orthogonal_plane hau hvu hvt hat hu
    have hd' : d = (-8 / 3 : ℂ) * a := by
      dsimp [v] at hv
      linear_combination hv / 3
    rw [hd'] at hdb
    have ha : normSq a = 9 := by
      simp [normSq_apply, sub_re, sub_im, neg_div, neg_mul, mul_re, mul_im] at hab hdb hb ⊢
      norm_num at hdb
      linear_combination (3 * hab + (9 / 8 : ℝ) * hdb - (33 / 8 : ℝ) * hb) / 11
    have ha_b : 3 * b = -4 * a := by
      apply sub_eq_zero.mp
      apply norm_cancel
      simp [normSq_apply, sub_re, sub_im, neg_mul, mul_re, mul_im] at ha hb hab ⊢
      linear_combination 28 * ha + 21 * hb - 12 * hab
    have ha_c : c = -a := by
      apply sub_eq_zero.mp
      apply norm_cancel
      simp [normSq_apply, sub_re, sub_im] at ha hc hac ⊢
      linear_combination 2 * ha + 2 * hc - hac
    have ha_e : 3 * e = -5 * a := by
      apply sub_eq_zero.mp
      apply norm_cancel
      simp [normSq_apply, sub_re, sub_im, neg_mul, mul_re, mul_im] at ha he hae ⊢
      linear_combination 40 * ha + 24 * he - 15 * hae
    refine ⟨a / 3, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [div_eq_mul_inv, normSq_mul, map_inv₀, ha]
      norm_num
    · ring
    · linear_combination ha_b / 3
    · rw [ha_c]; ring
    · rw [hd']; ring
    · linear_combination ha_e / 3

end D5.S3.Quantum.Measurement.UniformCertification
