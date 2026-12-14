/- GID: D5/S3/Analytic/Fourier/CauchyEndpointFlag
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyEndpointFlag
   mirror-E: none(waiver:symbolic-proof-no-numeric-artifact)
   anchors: [D5/S3/Analytic/ShiftedJacobi, D5/S3/Analytic/PolynomialL2Derivative]
   utility: none
   digest: Shifted Jacobi polynomials give the normalized Cauchy endpoint flag and its signed top-mode overlap. -/

import D5.S3.Analytic.ShiftedJacobi
import D5.S3.Analytic.PolynomialL2Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Polynomial

namespace D5.S3.Analytic.Fourier.CauchyEndpointFlag

open Polynomial intervalIntegral
open D5.S3.Analytic.ShiftedJacobi
open D5.S3.Analytic.PolynomialL2Derivative

noncomputable section

private def jacobi (ell a : ℕ) : ℝ[X] :=
  (shiftedJacobi ell a).map (Int.castRingHom ℝ)

private theorem coeff_jacobi (ell a i : ℕ) :
    (jacobi ell a).coeff i = (-1 : ℝ) ^ i * ell.choose i * (ell + a + i).choose ell := by
  simp [jacobi, coeff_shiftedJacobi]

private theorem degree_jacobi_le (ell a : ℕ) : (jacobi ell a).degree ≤ ell := by
  rw [degree_le_iff_coeff_zero]
  intro i hi
  simp [coeff_jacobi, Nat.choose_eq_zero_of_lt (show ell < i by exact_mod_cast hi)]

private theorem rodrigues (ell a : ℕ) :
    derivative^[ell] (X ^ (ell + a) * (1 - X : ℝ[X]) ^ ell) =
      C (ell.factorial : ℝ) * (X ^ a * jacobi ell a) := by
  have h := congrArg (fun p : ℤ[X] => p.map (Int.castRingHom ℝ)) (shiftedJacobi_rodrigues ell a)
  change ((derivative^[ell]) (_ : ℤ[X])).map _ = _ at h
  rw [← iterate_derivative_map] at h
  simpa [jacobi, C_eq_natCast] using h

private theorem eval_derivative_zero_of_X_pow {p : ℝ[X]} {n j : ℕ} (hj : j < n) :
    (derivative^[j] (X ^ n * p)).eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, coeff_X_pow_mul',
    ite_eq_right (Nat.not_le_of_lt hj), smul_zero]

private theorem rodrigues_boundary (ell a j : ℕ) (hj : j < ell) :
    let f : ℝ[X] := X ^ (ell + a) * (1 - X) ^ ell
    (derivative^[j] f).eval 0 = 0 ∧ (derivative^[j] f).eval 1 = 0 := by
  dsimp only
  constructor
  · exact eval_derivative_zero_of_X_pow (by omega)
  · let f : ℝ[X] := X ^ (ell + a) * (1 - X) ^ ell
    change (derivative^[j] f).eval 1 = 0
    have hreflect : f.comp (1 - X) = X ^ ell * (1 - X) ^ (ell + a) := by
      simp [f, mul_comp, pow_comp, sub_comp, mul_comm]
    have hz : (derivative^[j] (f.comp (1 - X))).eval 0 = 0 := by
      rw [hreflect]
      exact eval_derivative_zero_of_X_pow hj
    rw [iterate_derivative_comp_one_sub_X] at hz
    simp only [eval_mul, eval_pow, eval_neg, eval_one, eval_comp, eval_sub, eval_X, sub_zero] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (by norm_num))

private theorem integral_iterate_derivative (p f : ℝ[X]) (m : ℕ)
    (h : ∀ j < m, (derivative^[j] f).eval 0 = 0 ∧ (derivative^[j] f).eval 1 = 0) :
    (∫ x in (0 : ℝ)..1, p.eval x * (derivative^[m] f).eval x) =
      (-1 : ℝ) ^ m * ∫ x in (0 : ℝ)..1, (derivative^[m] p).eval x * f.eval x := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    have hm := h m (Nat.lt_succ_self m)
    have step := integral_mul_deriv_eq_deriv_mul
      (fun x _ => p.hasDerivAt x) (fun x _ => (derivative^[m] f).hasDerivAt x)
      (p.derivative.continuous.intervalIntegrable 0 1)
      ((derivative (derivative^[m] f)).continuous.intervalIntegrable 0 1)
    rw [hm.1, hm.2, mul_zero, mul_zero, sub_self, zero_sub] at step
    rw [Function.iterate_succ_apply', step,
      ih _ (fun j hj => h j (Nat.lt_succ_of_lt hj)), Function.iterate_succ_apply, pow_succ]
    ring

private theorem weighted_orthogonal (ell a : ℕ) (p : ℝ[X]) (hp : p.degree < ell) :
    (∫ x in (0 : ℝ)..1, x ^ a * (jacobi ell a).eval x * p.eval x) = 0 := by
  have h := integral_iterate_derivative p _ ell (rodrigues_boundary ell a)
  rw [rodrigues, iterate_derivative_eq_zero_of_degree_lt hp] at h
  simp only [eval_zero, zero_mul, integral_zero, mul_zero, eval_mul, eval_C, eval_pow, eval_X] at h
  simp_rw [show ∀ x : ℝ, p.eval x * ((ell.factorial : ℝ) *
      (x ^ a * (jacobi ell a).eval x)) = (ell.factorial : ℝ) *
      (x ^ a * (jacobi ell a).eval x * p.eval x) from fun x => by ring, integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast Nat.factorial_ne_zero ell)

private theorem ambient_norm (ell a : ℕ) :
    (∫ x in (0 : ℝ)..1, x ^ a * (jacobi ell (a + 1)).eval x ^ 2) = 1 / (a + 1 : ℝ) := by
  let p := jacobi ell (a + 1)
  let f : ℝ[X] := X ^ (a + 1) * p ^ 2
  change (∫ x in (0 : ℝ)..1, x ^ a * p.eval x ^ 2) = _
  have hp₁ : p.eval 1 = (-1 : ℝ) ^ ell := by
    simp [p, jacobi, eval_map, shiftedJacobi_eval_one]
  have h₁ : f.eval 1 = 1 := by
    simp [f, hp₁, ← pow_mul]
  have h₀ : f.eval 0 = 0 := by simp [f, pow_succ]
  have hder : ∀ x : ℝ, f.derivative.eval x =
      (a + 1 : ℝ) * (x ^ a * p.eval x ^ 2) +
        2 * (x ^ (a + 1) * p.eval x * p.derivative.eval x) := by
    intro x
    simp [f, derivative_mul, derivative_pow]
    ring
  have hzero : (∫ x in (0 : ℝ)..1, x ^ (a + 1) * p.eval x * p.derivative.eval x) = 0 := by
    apply weighted_orthogonal
    exact (degree_derivative_lt (by
      intro he
      have hc : p.coeff 0 = 0 := by rw [he, coeff_zero]
      have hz : (ell + (a + 1)).choose ell = 0 := by simpa [p, coeff_jacobi] using hc
      exact (Nat.choose_pos (by omega : ell ≤ ell + (a + 1))).ne' hz)).trans_le
      (degree_jacobi_le ell (a + 1))
  have h := integral_eq_sub_of_hasDerivAt (fun x _ => f.hasDerivAt x)
    (f.derivative.continuous.intervalIntegrable (μ := MeasureTheory.volume) (a := 0) (b := 1))
  rw [h₁, h₀, sub_zero] at h
  simp_rw [hder] at h
  rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_const_mul, integral_const_mul,
    hzero, mul_zero, add_zero] at h
  apply (eq_div_iff (by positivity : (a + 1 : ℝ) ≠ 0)).2
  simpa [mul_comm] using h

private theorem top_moment (d : ℕ) (p : ℝ[X]) (hp : p.degree ≤ d) :
    (∫ x in (0 : ℝ)..1,
      (Polynomial.shiftedLegendre d |>.map (Int.castRingHom ℝ)).eval x * p.eval x) =
        (-1 : ℝ) ^ d * p.coeff d / ((2 * d + 1 : ℝ) * ((2 * d).choose d : ℝ)) := by
  let pc := p.map Complex.ofRealHom
  have hpc : pc.natDegree ≤ d := natDegree_map_le.trans (natDegree_le_iff_degree_le.mpr hp)
  have hm := moment_legendreC_top d pc hpc
  rw [integral_rod] at hm
  have hfac : ((2 * d + 1).factorial : ℂ) =
      ((2 * d + 1 : ℝ) : ℂ) *
        ((2 * d).choose d : ℂ) * (d.factorial : ℂ) * (d.factorial : ℂ) := by
    have h := Nat.add_choose_mul_factorial_mul_factorial d d
    rw [← two_mul d] at h
    rw [Nat.factorial_succ, ← h]
    push_cast
    ring
  rw [hfac] at hm
  have hcoef : (pc.coeff d) = (p.coeff d : ℂ) := coeff_map _ _
  rw [hcoef, show ((d.factorial : ℂ) * (d.factorial : ℂ) /
          (↑(2 * (d : ℝ) + 1) * (↑((2 * d).choose d) : ℂ) * ↑d.factorial * ↑d.factorial)) =
        1 / (↑(2 * (d : ℝ) + 1) * (↑((2 * d).choose d) : ℂ)) by
      field_simp [show (d.factorial : ℂ) ≠ 0 by exact_mod_cast d.factorial_ne_zero]] at hm
  have hmap : ((Polynomial.shiftedLegendre d).map (Int.castRingHom ℝ)).map
      Complex.ofRealHom = legendreC d := by
    rw [Polynomial.map_map]
    congr 1
  have he₁ (x : ℝ) : (legendreC d).eval (x : ℂ) =
      Complex.ofReal (((Polynomial.shiftedLegendre d).map (Int.castRingHom ℝ)).eval x) := by
    rw [← hmap]
    exact eval_map_apply Complex.ofRealHom x
  have he₂ (x : ℝ) : pc.eval (x : ℂ) = Complex.ofReal (p.eval x) := by
    exact eval_map_apply Complex.ofRealHom x
  simp_rw [moment, he₁, he₂, ← Complex.ofReal_mul, intervalIntegral.integral_ofReal] at hm
  apply Complex.ofReal_injective
  push_cast
  simpa [div_eq_mul_inv, mul_assoc] using hm

/-- The positive endpoint flag direction in dimension `ell + n + 1`
at order `n`. -/
def endpointFlagVector (ell n : ℕ) : ℝ[X] :=
  C (Real.sqrt (2 * n + 1)) * (X ^ n * jacobi ell (2 * n + 1))

/-- The positive-leading top shifted Legendre direction in dimension `d+1`. -/
def topLegendreVector (d : ℕ) : ℝ[X] :=
  C ((-1 : ℝ) ^ d * Real.sqrt (2 * d + 1)) *
    (Polynomial.shiftedLegendre d).map (Int.castRingHom ℝ)

private theorem endpoint_overlap (ell n : ℕ)
    (hdegree : (endpointFlagVector ell n).degree ≤ (ell + n : ℕ)) :
    (∫ x in (0 : ℝ)..1, (topLegendreVector (ell + n)).eval x *
      (endpointFlagVector ell n).eval x) =
        (-1 : ℝ) ^ ell * Real.sqrt (2 * n + 1) / Real.sqrt (2 * (ell + n : ℕ) + 1) *
          (((2 * (ell + n) + 1).choose ell : ℝ) / ((2 * (ell + n)).choose (ell + n) : ℝ)) := by
  let d : ℕ := ell + n
  let e := endpointFlagVector ell n
  have hcoeff : e.coeff d =
      (-1 : ℝ) ^ ell * Real.sqrt (2 * n + 1) * ((2 * d + 1).choose ell : ℝ) := by
    unfold e endpointFlagVector
    rw [coeff_C_mul, coeff_X_pow_mul', ite_eq_left (by dsimp [d]; omega),
      show d - n = ell by dsimp [d]; omega, coeff_jacobi, Nat.choose_self, Nat.cast_one, mul_one,
      show ell + (2 * n + 1) + ell = 2 * d + 1 by dsimp [d]; omega]
    ring
  have h := top_moment d e hdegree
  have hsign : (-1 : ℝ) ^ d * (-1) ^ d = 1 := by rw [← mul_pow]; norm_num
  have hpos : (0 : ℝ) < 2 * d + 1 := by positivity
  have hs := Real.sq_sqrt hpos.le
  change (∫ x in (0 : ℝ)..1, (topLegendreVector d).eval x * e.eval x) = _
  simp only [topLegendreVector, eval_mul, eval_C, mul_assoc, integral_const_mul]
  rw [h, hcoeff]
  change (-1 : ℝ) ^ d * (Real.sqrt (2 * d + 1) *
    ((-1 : ℝ) ^ d * ((-1 : ℝ) ^ ell * Real.sqrt (2 * n + 1) * ↑((2 * d + 1).choose ell)) /
      ((2 * d + 1) * ↑((2 * d).choose d)))) = _
  have hcancel : Real.sqrt (2 * (d : ℝ) + 1) / (2 * d + 1) =
      1 / Real.sqrt (2 * d + 1) := by
    apply (div_eq_div_iff hpos.ne' (Real.sqrt_pos.2 hpos).ne').2
    nlinarith [hs]
  change _ = (-1 : ℝ) ^ ell * Real.sqrt (2 * n + 1) / Real.sqrt (2 * d + 1) *
    (↑((2 * d + 1).choose ell) / ↑((2 * d).choose d))
  calc
    _ = ((-1 : ℝ) ^ d * (-1) ^ d) * ((-1) ^ ell * Real.sqrt (2 * n + 1)) *
        (Real.sqrt (2 * d + 1) / (2 * d + 1)) *
          (↑((2 * d + 1).choose ell) / ↑((2 * d).choose d)) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by rw [hsign, one_mul, hcancel]; ring

/-- The positive endpoint flag direction in dimension `ell + n + 1`, with
its overlap against the top shifted Legendre direction. Every vector of the
next flag has the form `X ^ (n + 1) * p` with `p.degree < ell`. -/
def IsEndpointFlagVector (ell n : ℕ) (e : ℝ[X]) : Prop :=
    X ^ n ∣ e ∧ e.degree ≤ (ell + n : ℕ) ∧
    e.coeff n = Real.sqrt (2 * n + 1) * ((ell + 2 * n + 1).choose ell : ℝ) ∧
    (∫ x in (0 : ℝ)..1, e.eval x ^ 2) = 1 ∧
    (∀ p : ℝ[X], p.degree < ell →
      (∫ x in (0 : ℝ)..1, e.eval x * (X ^ (n + 1) * p).eval x) = 0) ∧
    (∫ x in (0 : ℝ)..1, (topLegendreVector (ell + n)).eval x * e.eval x) =
      (-1 : ℝ) ^ ell * Real.sqrt (2 * n + 1) / Real.sqrt (2 * (ell + n : ℕ) + 1) *
        (((2 * (ell + n) + 1).choose ell : ℝ) / ((2 * (ell + n)).choose (ell + n) : ℝ)) ∧
    0 < (∫ x in (0 : ℝ)..1, (topLegendreVector (ell + n)).eval x * e.eval x) ^ 2

/-- The normalized flag direction in Books (8) and its signed top-mode overlap
whose square is the coupling in Books (9)–(10). -/
theorem endpointFlagVector_spec (ell n : ℕ) :
    IsEndpointFlagVector ell n (endpointFlagVector ell n) := by
  unfold IsEndpointFlagVector
  constructor
  · exact ⟨C (Real.sqrt (2 * n + 1)) * jacobi ell (2 * n + 1), by unfold endpointFlagVector; ring⟩
  have hdegree : (endpointFlagVector ell n).degree ≤ (ell + n : ℕ) := by
    calc
      _ ≤ (C (Real.sqrt (2 * n + 1))).degree + ((X : ℝ[X]) ^ n * jacobi ell (2 * n + 1)).degree :=
        degree_mul_le _ _
      _ ≤ (ell + n : ℕ) := by
        refine (add_le_add degree_C_le ((degree_mul_le _ _).trans (add_le_add (degree_X_pow_le n)
          (degree_jacobi_le _ _)))).trans ?_
        simp [Nat.cast_add, add_comm]
  have hoverlap := endpoint_overlap ell n hdegree
  refine ⟨hdegree, ?_, ?_, ?_, hoverlap, ?_⟩
  · simp [endpointFlagVector, coeff_X_pow_mul', coeff_jacobi, add_assoc]
  · have he : ∀ x : ℝ, (endpointFlagVector ell n).eval x ^ 2 =
        (2 * n + 1 : ℝ) * (x ^ (2 * n) * (jacobi ell (2 * n + 1)).eval x ^ 2) := by
      intro x
      simp [endpointFlagVector, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * n + 1),
        pow_mul, Nat.mul_comm 2 n]
    simp_rw [he]
    rw [integral_const_mul, ambient_norm]
    push_cast
    field_simp
  · intro p hp
    have he : ∀ x : ℝ, (endpointFlagVector ell n).eval x * (X ^ (n + 1) * p).eval x =
        Real.sqrt (2 * n + 1) * (x ^ (2 * n + 1) * (jacobi ell (2 * n + 1)).eval x * p.eval x) := by
      intro x
      simp only [endpointFlagVector, eval_mul, eval_C, eval_pow, eval_X]
      rw [show 2 * n + 1 = n + (n + 1) by omega, pow_add]
      ring
    simp_rw [he]
    rw [integral_const_mul, weighted_orthogonal _ _ _ hp, mul_zero]
  · rw [hoverlap]
    have hnum : 0 < ((2 * (ell + n) + 1).choose ell : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : ell ≤ 2 * (ell + n) + 1)
    have hden : 0 < ((2 * (ell + n)).choose (ell + n) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : ell + n ≤ 2 * (ell + n))
    apply sq_pos_of_ne_zero
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Real.sqrt_pos.2 (by positivity)).ne') (Real.sqrt_pos.2 (by positivity)).ne')
      (div_ne_zero hnum.ne' hden.ne')

end

end D5.S3.Analytic.Fourier.CauchyEndpointFlag
