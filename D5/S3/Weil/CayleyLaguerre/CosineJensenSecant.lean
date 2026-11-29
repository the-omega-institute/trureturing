/- GID: D5/S3/Weil/CayleyLaguerre/CosineJensenSecant
   generality: G
   mirror-B: D5/B/S3/Weil/CayleyLaguerre/CosineJensenSecant
   mirror-E: none(waiver:polynomial-root-location)
   anchors: []
   utility: none
   digest: Two closed signed bounds classify every positive-degree native cosine Jensen row. -/

import D5.S3.Weil.CayleyLaguerre.PolarDerivativeDegreeCap
import D5.S3.Weil.CayleyLaguerre.CosineJensenHeatObstruction
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A closed half-plane argument for signed cosine Jensen rows. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Weil.CayleyLaguerre.CosineJensenSecant

open Polynomial
open D5.S3.Zeros.Jensen.JensenPolynomialObstruction
open D5.S3.Weil.CayleyLaguerre.PolarDerivativeHalfPlane
open D5.S3.Weil.CayleyLaguerre.PolarDerivativeDegreeCap
open D5.S3.Weil.CayleyLaguerre.CosineJensenHeatObstruction
private theorem negative_power_sector (m : ℕ) (hm : 0 < m)
    (r : ℝ) (hr : 0 < r) (w : ℂ) (hw : w ^ m = -(r : ℂ)) :
    w.re ≤ ‖w‖ * Real.cos (Real.pi / m) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have ha : Complex.arg (w ^ m) = Real.pi := by
    apply Complex.arg_eq_pi_iff.mpr
    simp only [hw, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, neg_zero, and_true]
    exact neg_neg_of_pos hr
  have hc : Real.cos ((m : ℝ) * Complex.arg w) = -1 := by
    have h := congrArg Real.Angle.cos (Complex.arg_pow_coe_angle w m)
    rw [ha, ← Real.Angle.natCast_mul_eq_nsmul] at h
    simpa only [Real.Angle.cos_coe, Real.cos_pi] using h.symm
  have hangle : Real.pi ≤ |(m : ℝ) * Complex.arg w| := by
    by_contra hn
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi
      (abs_nonneg ((m : ℝ) * Complex.arg w)) le_rfl (lt_of_not_ge hn)
    rw [Real.cos_abs, hc, Real.cos_pi] at hlt
    linarith
  have hmin : Real.pi / m ≤ |Complex.arg w| := by
    apply (div_le_iff₀ hmR).mpr
    simpa only [abs_mul, abs_of_pos hmR, mul_comm] using hangle
  have hcos : Real.cos (Complex.arg w) ≤ Real.cos (Real.pi / m) := by
    rw [← Real.cos_abs]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (Complex.abs_arg_le_pi w) hmin
  rw [← Complex.norm_mul_cos_arg w]
  exact mul_le_mul_of_nonneg_left hcos (norm_nonneg _)

private theorem binomial_upper (A c : ℝ) (hA : 0 < A) (hc : -A ≤ c)
    (m : ℕ) (hm : 0 < m)
    (hcut : c * Real.cos (Real.pi / m) ^ m ≤ A) (z : ℂ)
    (hz : (A : ℂ) * (1 + Complex.I * z) ^ m + c = 0) : 0 ≤ z.im := by
  have hm0 : m ≠ 0 := by omega
  have hA0 : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hw : (1 + Complex.I * z) ^ m = -((c / A : ℝ) : ℂ) := by
    push_cast
    rw [← neg_div]
    apply (eq_div_iff hA0).mpr
    linear_combination hz
  have hre : (1 + Complex.I * z).re ≤ 1 := by
    by_cases hcp : 0 < c
    · have hnorm : ‖1 + Complex.I * z‖ ^ m = c / A := by
        have h := congrArg norm hw
        simpa only [norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos hcp hA)] using h
      have hbound : ‖1 + Complex.I * z‖ * Real.cos (Real.pi / m) ≤ 1 := by
        apply le_of_pow_le_pow_left₀ hm0 (by norm_num : (0 : ℝ) ≤ 1)
        rw [mul_pow, hnorm, one_pow, div_mul_eq_mul_div]
        exact (div_le_one hA).mpr hcut
      exact (negative_power_sector m hm (c / A) (div_pos hcp hA)
        (1 + Complex.I * z) hw).trans hbound
    · have hcabs : |c| ≤ A :=
        abs_le.mpr ⟨hc, (le_of_not_gt hcp).trans hA.le⟩
      have hpow : ‖1 + Complex.I * z‖ ^ m ≤ 1 := by
        rw [← norm_pow, hw, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_div, abs_of_pos hA]
        exact (div_le_one hA).mpr hcabs
      have hnorm : ‖1 + Complex.I * z‖ ≤ 1 := by
        apply le_of_pow_le_pow_left₀ hm0 (by norm_num : (0 : ℝ) ≤ 1)
        simpa only [one_pow] using hpow
      exact (Complex.re_le_norm _).trans hnorm
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at hre
  linarith

private theorem full_jet (c t : ℝ) (k : ℕ) :
    (cosineHeatJet c t k : ℂ) =
      (Real.exp t : ℂ) * (Complex.I ^ k + (-Complex.I) ^ k) / 2 +
        if k = 0 then (c : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst k
    simp [cosineHeatJet] <;> ring
  · rw [positive_jet c t k (Nat.pos_of_ne_zero hk), Complex.ofReal_mul,
      Complex.re_eq_add_conj]
    simp only [map_pow, Complex.conj_I, if_neg hk, add_zero]
    ring

private theorem zero_shift_eval (c t : ℝ) (d : ℕ) (z : ℂ) :
    2 * ((jensenPolynomial (cosineHeatJet c t) d 0).map
      (algebraMap ℝ ℂ)).eval z =
      (Real.exp t : ℂ) * ((1 + Complex.I * z) ^ d +
        (1 - Complex.I * z) ^ d) + 2 * c := by
  simp only [jensenPolynomial, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    eval_mul, eval_finsetSum, eval_C, eval_pow, eval_X, map_mul, zero_add]
  change 2 * (∑ k ∈ Finset.range (d + 1),
    (d.choose k : ℂ) * (cosineHeatJet c t k : ℂ) * z ^ k) = _
  simp_rw [full_jet]
  have hterm (k : ℕ) : (d.choose k : ℂ) *
      ((Real.exp t : ℂ) * (Complex.I ^ k + (-Complex.I) ^ k) / 2 +
        if k = 0 then (c : ℂ) else 0) * z ^ k =
      (Real.exp t : ℂ) / 2 * ((d.choose k : ℂ) * (Complex.I * z) ^ k +
        (d.choose k : ℂ) * ((-Complex.I) * z) ^ k) +
        if k = 0 then (c : ℂ) else 0 := by
    by_cases hk : k = 0
    · subst k
      simp <;> ring
    · simp only [if_neg hk, add_zero, mul_pow]
      ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ, if_true]
  rw [← binomial_power, ← binomial_power]
  have he : 1 + -Complex.I * z = 1 - Complex.I * z := by ring
  rw [he]
  ring

private theorem companion_eval (c t : ℝ) (m : ℕ) (z : ℂ) :
    (polarCompanion (jensenPolynomial (cosineHeatJet c t) (m + 1) 0)
      (jensenPolynomial (cosineHeatJet c t) m 1)).eval z =
      (Real.exp t : ℂ) * (1 + Complex.I * z) ^ m + c := by
  have hp := zero_shift_eval c t (m + 1) z
  have hq := jensen_cosine_eval c t m 1 (by omega) z
  simp only [pow_one] at hq
  simp only [polarCompanion, eval_sub, eval_mul, eval_add, eval_X, eval_C]
  rw [pow_succ, pow_succ] at hp
  linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring))
    hp / 2 - (z + Complex.I) * hq / 2

/-- The closed secant bound guarantees hyperbolicity of the full Taylor
shift-zero Jensen polynomial, uniformly over every degree at least two. -/
theorem cosine_jensen_secant_hyperbolic (c t : ℝ) (hc : -Real.exp t ≤ c)
    (m : ℕ) (hm : 0 < m)
    (hcut : c * Real.cos (Real.pi / m) ^ m ≤ Real.exp t) :
    PolynomialHyperbolic (jensenPolynomial (cosineHeatJet c t) (m + 1) 0) := by
  apply polar_companion_hyperbolic _ (jensenPolynomial (cosineHeatJet c t) m 1)
  intro z hz
  rw [companion_eval] at hz
  exact binomial_upper (Real.exp t) c (Real.exp_pos t) hc m hm hcut z hz

private theorem jensen_coeff (gamma : ℕ → ℝ) (d n k : ℕ) :
    (jensenPolynomial gamma d n).coeff k = (d.choose k : ℝ) * gamma (n + k) := by
  classical
  simp only [jensenPolynomial, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hk : k < d + 1
  · simp [hk]
  · simp [hk, Nat.choose_eq_zero_of_lt (by omega : d < k)]

private theorem jensen_degree (gamma : ℕ → ℝ) (d n : ℕ) :
    (jensenPolynomial gamma d n).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [jensen_coeff, Nat.choose_eq_zero_of_lt hk]
  simp

private theorem jensen_derivative (gamma : ℕ → ℝ) (m n : ℕ) :
    (jensenPolynomial gamma (m + 1) n).derivative =
      C (m + 1 : ℝ) * jensenPolynomial gamma m (n + 1) := by
  ext k
  rw [coeff_derivative, jensen_coeff, coeff_C_mul, jensen_coeff]
  have h := congrArg (fun a : ℕ => (a : ℝ)) (Nat.add_one_mul_choose_eq m k)
  push_cast at h
  rw [show n + (k + 1) = (n + 1) + k by omega]
  linear_combination -gamma (n + 1 + k) * h

private theorem binomial_enclosure_bounds (A c : ℝ) (hA : 0 < A)
    (m : ℕ) (hm : 0 < m)
    (hE : ∀ z : ℂ, (A : ℂ) * (1 + Complex.I * z) ^ m + c = 0 → 0 ≤ z.im) :
    -A ≤ c ∧ c * Real.cos (Real.pi / m) ^ m ≤ A := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  have hlow : -A ≤ c := by
    by_cases hc : 0 ≤ c
    · linarith
    have hbase : 0 ≤ -c / A := div_nonneg (by linarith) hA.le
    let r : ℝ := (-c / A) ^ ((m : ℝ)⁻¹)
    have hr : 0 ≤ r := Real.rpow_nonneg hbase _
    have hpow : r ^ m = -c / A := Real.rpow_inv_natCast_pow hbase hm0
    let z : ℂ := ((1 - r : ℝ) : ℂ) * Complex.I
    have hw : 1 + Complex.I * z = (r : ℂ) := by
      dsimp [z]
      push_cast
      ring_nf
      simp [Complex.I_sq]
    have hz : (A : ℂ) * (1 + Complex.I * z) ^ m + c = 0 := by
      rw [hw]
      have hreal : A * r ^ m + c = 0 := by rw [hpow]; field_simp [hA.ne']; ring
      exact_mod_cast hreal
    have hi := hE z hz
    have hr1 : r ≤ 1 := by
      simp only [z, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero] at hi
      linarith
    have hbound : -c / A ≤ 1 := hpow ▸ pow_le_one₀ hr hr1
    have hh := (div_le_one hA).mp hbound
    linarith
  refine ⟨hlow, ?_⟩
  by_cases hm1 : m = 1
  · subst m
    simp only [Nat.cast_one, div_one, Real.cos_pi, pow_one, mul_neg_one]
    linarith
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have hangle : Real.pi / m ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hm2
  have hcos : 0 ≤ Real.cos (Real.pi / m) :=
    Real.cos_nonneg_of_mem_Icc
      ⟨(show -(Real.pi / 2) ≤ (0 : ℝ) by linarith [Real.pi_pos]).trans
        (by positivity), hangle⟩
  by_cases hc : c ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hc (pow_nonneg hcos _)).trans hA.le
  have hcpos : 0 < c := lt_of_not_ge hc
  let r : ℝ := (c / A) ^ ((m : ℝ)⁻¹)
  have hr : 0 ≤ r := Real.rpow_nonneg (div_nonneg hcpos.le hA.le) _
  have hpow : r ^ m = c / A :=
    Real.rpow_inv_natCast_pow (div_nonneg hcpos.le hA.le) hm0
  let a : ℝ := Real.pi / m
  let v : ℂ := (Real.cos a : ℂ) + (Real.sin a : ℂ) * Complex.I
  have hphase : v ^ m = -1 := by
    dsimp only [v]
    rw [Complex.ofReal_cos, Complex.ofReal_sin, Complex.cos_add_sin_mul_I_pow]
    have ha : (m : ℂ) * (a : ℂ) = (Real.pi : ℂ) := by
      exact_mod_cast (show (m : ℝ) * a = Real.pi by
        dsimp only [a]; field_simp [hmR] <;> ring)
    rw [ha, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi, Real.sin_pi]
    simp
  let w : ℂ := (r : ℂ) * v
  let z : ℂ := -Complex.I * (w - 1)
  have hw : 1 + Complex.I * z = w := by
    dsimp only [z]
    ring_nf
    simp [Complex.I_sq]
  have hz : (A : ℂ) * (1 + Complex.I * z) ^ m + c = 0 := by
    rw [hw]
    dsimp only [w]
    rw [mul_pow, hphase]
    have hreal : -(A * r ^ m) + c = 0 := by rw [hpow]; field_simp [hA.ne']; ring
    have hcomplex : -((A : ℂ) * (r : ℂ) ^ m) + (c : ℂ) = 0 := by
      exact_mod_cast hreal
    convert hcomplex using 1 <;> ring
  have hi := hE z hz
  have hrc : r * Real.cos a ≤ 1 := by
    dsimp only [z, w, v] at hi
    simp only [Complex.neg_im, Complex.neg_re, Complex.I_re, Complex.I_im,
      Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.one_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.mul_re,
      mul_zero, zero_mul, zero_add, add_zero, mul_one, sub_zero,
      neg_zero] at hi
    linarith
  have hbound : r ^ m * Real.cos a ^ m ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg hr hcos) hrc
  rw [hpow] at hbound
  have hh : c * Real.cos a ^ m / A ≤ 1 := by
    simpa only [div_mul_eq_mul_div] using hbound
  exact (div_le_one hA).mp hh

/-- The two closed signed bounds exactly characterize every nonconstant
native shift-zero cosine Jensen row, including deficient odd degrees. -/
theorem cosine_jensen_secant_iff (c t : ℝ) (m : ℕ) (hm : 0 < m) :
    PolynomialHyperbolic (jensenPolynomial (cosineHeatJet c t) (m + 1) 0) ↔
      -Real.exp t ≤ c ∧ c * Real.cos (Real.pi / m) ^ m ≤ Real.exp t := by
  constructor
  · intro hp
    apply binomial_enclosure_bounds (Real.exp t) c (Real.exp_pos t) m hm
    intro z hz
    let p := jensenPolynomial (cosineHeatJet c t) (m + 1) 0
    let q := jensenPolynomial (cosineHeatJet c t) m 1
    have hD : (0 : ℝ) < m + 1 := by positivity
    have hd : (p.natDegree : ℝ) ≤ m + 1 := by
      exact_mod_cast jensen_degree (cosineHeatJet c t) (m + 1) 0
    have hq : C ((m + 1 : ℝ)⁻¹) * p.derivative = q := by
      dsimp only [p, q]
      rw [jensen_derivative, ← mul_assoc, ← C_mul, inv_mul_cancel₀ (ne_of_gt hD), C_1,
        one_mul]
    apply (hyperbolic_iff_normalized_polar_upper p (m + 1) hd).mp hp z
    rw [hq]
    exact (companion_eval c t m z).trans hz
  · rintro ⟨hc, hcut⟩
    exact cosine_jensen_secant_hyperbolic c t hc m hm hcut

#print axioms cosine_jensen_secant_hyperbolic
#print axioms cosine_jensen_secant_iff

end D5.S3.Weil.CayleyLaguerre.CosineJensenSecant
