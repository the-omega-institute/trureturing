/- GID: D5/S3/Weil/CayleyLaguerre/PolarDerivativeDegreeCap
   generality: G
   mirror-B: D5/B/S3/Weil/CayleyLaguerre/PolarDerivativeDegreeCap
   mirror-E: none(waiver:polynomial-root-location)
   anchors: []
   utility: none
   digest: Degree-capped polar differentiation preserves closed upper half-plane zeros. -/

import D5.S3.Weil.CayleyLaguerre.PolarDerivativeHalfPlane
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Closed half-plane preservation for polar derivatives with real degree caps. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Weil.CayleyLaguerre.PolarDerivativeDegreeCap

open Polynomial ComplexConjugate
open scoped BigOperators
open D5.S3.Zeros.Jensen.JensenPolynomialObstruction
open D5.S3.Weil.CayleyLaguerre.PolarDerivativeHalfPlane

/-- Polar differentiation with any positive real degree cap and any strictly
lower pole preserves a closed upper-half-plane zero enclosure. -/
theorem polar_derivative_upper (P : ℂ[X]) (a : ℂ) (D : ℝ)
    (hD : 0 < D) (ha : a.im < 0) (hdegree : (P.natDegree : ℝ) ≤ D)
    (hP : ∀ w : ℂ, P.eval w = 0 → 0 ≤ w.im) :
    ∀ z : ℂ, (C (D : ℂ) * P - (X - C a) * P.derivative).eval z = 0 →
      0 ≤ z.im := by
  classical
  intro z hz
  by_contra hn
  have hy : z.im < 0 := lt_of_not_ge hn
  have hpz : P.eval z ≠ 0 := fun he => (not_le_of_gt hy) (hP z he)
  have hP0 : P ≠ 0 := by intro he; exact hpz (by simp [he])
  let s := P.roots.toFinset
  let k : ℂ → ℝ := fun r => P.roots.count r
  let u : ℂ → ℂ := fun r => (z - r)⁻¹
  let S : ℂ := ∑ r ∈ s, (k r : ℂ) * u r
  let Q : ℝ := ∑ r ∈ s, k r * ‖u r‖ ^ 2
  have hk (r : ℂ) : 0 ≤ k r := Nat.cast_nonneg _
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun r _ => mul_nonneg (hk r) (sq_nonneg _)
  have hcount : (∑ r ∈ s, k r) = (P.natDegree : ℝ) := by
    dsimp [s, k]
    rw [← Nat.cast_sum, Multiset.toFinset_sum_count_eq,
      ← (IsAlgClosed.splits P).natDegree_eq_card_roots]
  have hlog : P.derivative.eval z / P.eval z = S := by
    rw [(IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero hpz]
    simpa only [S, s, k, u, nsmul_eq_mul, Complex.ofReal_natCast, one_div] using
      (Finset.sum_multiset_map_count P.roots (fun r => 1 / (z - r)))
  have hnorm : ‖S‖ ≤ ∑ r ∈ s, k r * ‖u r‖ := by
    calc
      ‖S‖ ≤ ∑ r ∈ s, ‖(k r : ℂ) * u r‖ := norm_sum_le _ _
      _ = _ := Finset.sum_congr rfl fun r _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hk r)]
  have hcs : (∑ r ∈ s, k r * ‖u r‖) ^ 2 ≤ (P.natDegree : ℝ) * Q := by
    rw [← hcount]
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (fun r _ => hk r) (fun r _ => mul_nonneg (hk r) (sq_nonneg _))
      (fun r _ => le_of_eq (by ring))
  have hmass : ‖S‖ ^ 2 ≤ D * Q :=
    (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun r _ =>
      mul_nonneg (hk r) (norm_nonneg _))).mpr hnorm |>.trans
        (hcs.trans (mul_le_mul_of_nonneg_right hdegree hQ))
  have him : -z.im * Q ≤ S.im := by
    have hlocal (r : ℂ) (hr : r ∈ s) : -z.im * ‖u r‖ ^ 2 ≤ (u r).im := by
      have hrP : P.eval r = 0 := (mem_roots hP0).mp (Multiset.mem_toFinset.mp hr)
      have hrim := hP r hrP
      dsimp [u]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_inv, Complex.inv_im,
        Complex.sub_im]
      have hnonneg : 0 ≤ (Complex.normSq (z - r))⁻¹ := inv_nonneg.mpr (Complex.normSq_nonneg _)
      rw [div_eq_mul_inv]
      nlinarith only [mul_nonneg hrim hnonneg]
    calc
      -z.im * Q = ∑ r ∈ s, k r * (-z.im * ‖u r‖ ^ 2) := by
        dsimp [Q]; rw [Finset.mul_sum]; congr 1; ext r; ring
      _ ≤ ∑ r ∈ s, k r * (u r).im := Finset.sum_le_sum fun r hr =>
        mul_le_mul_of_nonneg_left (hlocal r hr) (hk r)
      _ = S.im := by simp [S, Complex.im_sum, Complex.mul_im]
  have heq : (z - a) * S = (D : ℂ) := by
    simp only [eval_sub, eval_mul, eval_C, eval_X] at hz
    rw [← hlog, ← mul_div_assoc]
    apply (div_eq_iff hpz).mpr
    linear_combination -hz
  have hS : S ≠ 0 := by
    intro hs
    have he := heq
    rw [hs, mul_zero] at he
    exact (ne_of_gt hD) (Complex.ofReal_injective he.symm)
  have hM : 0 < ‖S‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hS)
  have heqim : (z.im - a.im) * ‖S‖ ^ 2 = -D * S.im := by
    have he := congrArg Complex.im (congrArg (fun v : ℂ => v * conj S) heq)
    rw [mul_assoc, Complex.mul_conj'] at he
    simpa only [← Complex.ofReal_pow, Complex.mul_im, Complex.sub_im, Complex.ofReal_im,
      Complex.ofReal_re, Complex.conj_im, mul_zero, zero_mul, add_zero, zero_add,
      mul_neg, neg_mul] using he
  have hfirst : (z.im - a.im) * ‖S‖ ^ 2 ≤ D * z.im * Q := by
    rw [heqim]
    nlinarith only [mul_le_mul_of_nonneg_left him hD.le]
  have hlast : D * z.im * Q ≤ z.im * ‖S‖ ^ 2 := by
    nlinarith only [mul_le_mul_of_nonpos_left hmass hy.le]
  have hbad := hfirst.trans hlast
  nlinarith only [hbad, mul_pos (neg_pos.mpr ha) hM]

/-- For a cap at least the degree, the normalized true derivative companion
characterizes real-rootedness, including zero caps and deficient degrees. -/
theorem hyperbolic_iff_normalized_polar_upper (p : ℝ[X]) (D : ℝ)
    (hdegree : (p.natDegree : ℝ) ≤ D) :
    PolynomialHyperbolic p ↔
      ∀ z : ℂ, (polarCompanion p (C (D⁻¹) * p.derivative)).eval z = 0 →
        0 ≤ z.im := by
  constructor
  · intro hp z hz
    by_cases hD0 : D = 0
    · simp only [hD0, inv_zero, C_0, zero_mul, polarCompanion,
        Polynomial.map_zero, mul_zero, sub_zero] at hz
      exact (hp z hz).ge
    have hD : 0 < D := lt_of_le_of_ne
      ((Nat.cast_nonneg p.natDegree).trans hdegree) (Ne.symm hD0)
    have hmap : (p.map (algebraMap ℝ ℂ)).natDegree = p.natDegree :=
      natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective p
    apply polar_derivative_upper (p.map (algebraMap ℝ ℂ)) (-Complex.I) D hD
      (by norm_num) (by rwa [hmap]) (fun w hw => (hp w hw).ge) z
    have hDc : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hD)
    simp only [polarCompanion, Polynomial.map_mul, Polynomial.map_C,
      ← derivative_map, eval_sub, eval_mul, eval_add, eval_X, eval_C,
      map_inv₀] at hz
    have hcast : algebraMap ℝ ℂ D = (D : ℂ) := by
      rw [Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]
    rw [hcast] at hz
    simp only [eval_sub, eval_mul, eval_X, eval_C, sub_neg_eq_add]
    have he : (D : ℂ) * (p.map (algebraMap ℝ ℂ)).eval z -
        (z + Complex.I) * (p.map (algebraMap ℝ ℂ)).derivative.eval z =
        (D : ℂ) * ((p.map (algebraMap ℝ ℂ)).eval z -
          (z + Complex.I) * ((D : ℂ)⁻¹ *
            (p.map (algebraMap ℝ ℂ)).derivative.eval z)) := by
      field_simp [hDc] <;> ring
    rw [he, hz, mul_zero]
  · exact polar_companion_hyperbolic p (C (D⁻¹) * p.derivative)

#print axioms polar_derivative_upper
#print axioms hyperbolic_iff_normalized_polar_upper

end D5.S3.Weil.CayleyLaguerre.PolarDerivativeDegreeCap
