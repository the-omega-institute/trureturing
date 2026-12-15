/- GID: D5/S3/Analytic/Fourier/CauchyCompound/FiniteLegendrePairing
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCompound/FiniteLegendrePairing
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.RingTheory.Polynomial.ShiftedLegendre]
   utility: none
   digest: Exact terminating polynomial pairing for the scaled Legendre kernel. -/
import D5.S3.Analytic.Fourier.CauchyCompound.ScaledLegendre
import D5.S3.Analytic.LegendreCenteredMultiplication

/-!
# Exact finite Legendre kernel pairing

The scaled spatial kernel has a second representation as the integral of two
copies of one terminating polynomial evaluated along the unit interval.
-/

noncomputable section

open Polynomial Finset MeasureTheory
open D5.S3.Analytic.PolynomialL2Derivative (legendreC weight)
open D5.S3.Analytic.LegendreCenteredMultiplication (mode coupling centered_mul_mode)

namespace D5.S3.Analytic.Fourier.CauchyCompound.FiniteLegendrePairing

private def shifted (j : ℕ) (w : ℝ) : ℝ := (shiftedLegendre j).aeval w

private theorem eval_legendreC (j : ℕ) (w : ℝ) :
    (legendreC j).eval (w : ℂ) = (shifted j w : ℂ) := by
  rw [shifted, legendreC, aeval_def, eval₂_eq_eval_map]
  change _ = Complex.ofRealHom (eval w _)
  rw [← eval₂_at_apply, eval₂_eq_eval_map, Polynomial.map_map]
  congr 2

private theorem mode_unit (j : ℕ) (w : ℝ) :
    mode 0 1 j (w - 1 / 2) =
      (↑(Real.sqrt (weight j) * (-1 : ℝ) ^ j * shifted j w) : ℂ) := by
  have hw : (w - 1 / 2 - 0) / 1 + 1 / 2 = w := by ring
  unfold mode
  rw [hw, eval_legendreC]
  push_cast
  simp [mul_assoc]

private theorem coupling_weight (j : ℕ) :
    2 * coupling (j + 1) * (Real.sqrt (weight j) * Real.sqrt (weight (j + 1))) =
      (j : ℝ) + 1 := by
  have h₁ : 0 ≤ weight j := by unfold weight; positivity
  have h₂ : 4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1 = weight j * weight (j + 1) := by
    unfold weight
    push_cast
    ring
  have h₃ : 0 < Real.sqrt (weight j) * Real.sqrt (weight (j + 1)) := by
    unfold weight
    positivity
  rw [coupling, h₂, Real.sqrt_mul h₁]
  push_cast
  field_simp
  exact div_self h₃.ne'

private theorem shifted_recurrence (j : ℕ) (w : ℝ) :
    (2 * (j : ℝ) + 1) * (1 - 2 * w) * shifted j w =
      ((j : ℝ) + 1) * shifted (j + 1) w + (j : ℝ) * shifted (j - 1) w := by
  have hc := centered_mul_mode 0 1 (by norm_num) j (w - 1 / 2)
  simp only [sub_zero, one_mul, mode_unit, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    Complex.ofReal_inj] at hc
  have hlow : 2 * coupling j * (Real.sqrt (weight j) * Real.sqrt (weight (j - 1))) =
      (j : ℝ) := by
    cases j with
    | zero => simp [coupling]
    | succ j => simpa [mul_comm (Real.sqrt (weight (j + 1))) (Real.sqrt (weight j))]
        using coupling_weight j
  have hsq : Real.sqrt (weight j) ^ 2 = 2 * (j : ℝ) + 1 :=
    Real.sq_sqrt (by unfold weight; positivity)
  have h := coupling_weight j
  have hr : (2 * (j : ℝ) + 1) * (2 * w - 1) * ((-1 : ℝ) ^ j * shifted j w) =
      ((j : ℝ) + 1) * ((-1 : ℝ) ^ (j + 1) * shifted (j + 1) w) +
      (j : ℝ) * ((-1 : ℝ) ^ (j - 1) * shifted (j - 1) w) := by
    linear_combination 2 * Real.sqrt (weight j) * hc -
      (2 * w - 1) * ((-1 : ℝ) ^ j * shifted j w) * hsq +
      ((-1 : ℝ) ^ (j + 1) * shifted (j + 1) w) * h +
      ((-1 : ℝ) ^ (j - 1) * shifted (j - 1) w) * hlow
  cases j with
  | zero => norm_num at hr ⊢; linarith
  | succ j =>
    apply mul_left_cancel₀ (pow_ne_zero j (by norm_num : (-1 : ℝ) ≠ 0))
    simp only [Nat.succ_sub_one, pow_succ] at hr
    simp only [Nat.succ_sub_one]
    linear_combination hr

private theorem christoffel_darboux_sum (n : ℕ) (u v : ℝ) :
    (2 * (v - u)) * (∑ j ∈ range n, weight j * shifted j u * shifted j v) =
      (n : ℝ) * (shifted n u * shifted (n - 1) v - shifted (n - 1) u * shifted n v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.succ_sub_one]
    push_cast
    unfold weight at *
    linear_combination ih + shifted n v * shifted_recurrence n u -
      shifted n u * shifted_recurrence n v

private theorem scaledKernel_cross (n : ℕ) (x y : ℝ) :
    2 * (y - x) * ScaledLegendre.scaledKernel n x y =
      (n : ℝ) * (shifted n (x / (n : ℝ)^2) * shifted (n - 1) (y / (n : ℝ)^2) -
        shifted (n - 1) (x / (n : ℝ)^2) * shifted n (y / (n : ℝ)^2)) := by
  unfold ScaledLegendre.scaledKernel
  rw [Fin.sum_univ_eq_sum_range
    (fun j : ℕ => ScaledLegendre.scaledColumn n j x * ScaledLegendre.scaledColumn n j y)]
  have hs : (∑ j ∈ range n, ScaledLegendre.scaledColumn n j x * ScaledLegendre.scaledColumn n j y) =
      (∑ j ∈ range n, weight j * shifted j (x / (n : ℝ)^2) * shifted j (y / (n : ℝ)^2)) /
        (n : ℝ)^2 := by
    rw [sum_div]
    apply sum_congr rfl
    intro j _
    have hh : Real.sqrt (weight j) ^ 2 = weight j :=
      Real.sq_sqrt (by unfold weight; positivity)
    calc
      _ = Real.sqrt (weight j)^2 * shifted j (x / (n : ℝ)^2) *
          shifted j (y / (n : ℝ)^2) / (n : ℝ)^2 := by
        unfold ScaledLegendre.scaledColumn ScaledLegendre.unitColumn shifted
        ring
      _ = _ := by rw [hh]
  rw [hs]
  convert christoffel_darboux_sum n (x / (n : ℝ)^2) (y / (n : ℝ)^2) using 1
  ring

private def delta (n : ℕ) : ℝ := ((n : ℝ)^2)⁻¹

private def baseCoeff (m : ℕ) : ℝ := (-1 : ℝ)^m / (m.factorial : ℝ)^2

private def factors (n m : ℕ) : ℝ :=
  ∏ i ∈ range m, (1 - delta n * ((i : ℝ) + 1)^2)

/-- The terminating polynomial in the exact finite kernel pairing. -/
def phi (n : ℕ) : ℝ[X] :=
  ∑ m ∈ range n, monomial m (baseCoeff m * factors n m)

private def scaled (n j : ℕ) : ℝ[X] :=
  ((shiftedLegendre j).map (algebraMap ℤ ℝ)).comp (C (delta n) * X)

private theorem eval_scaled (n j : ℕ) (x : ℝ) :
    (scaled n j).eval x = shifted j (x / (n : ℝ)^2) := by
  rw [scaled, eval_comp, eval_mul, eval_C, eval_X, shifted, aeval_def, eval₂_eq_eval_map]
  congr 1
  rw [delta, div_eq_mul_inv, mul_comm]

private theorem desc_product (j m : ℕ) :
    (m.factorial : ℝ) * (j.choose m : ℝ) = ∏ i ∈ range m, ((j : ℝ) - i) := by
  by_cases hm : m ≤ j
  · rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    apply prod_congr rfl
    intro i hi
    rw [Nat.cast_sub (by have := mem_range.mp hi; omega)]
  · have hj : j < m := by omega
    rw [Nat.choose_eq_zero_of_lt hj, Nat.cast_zero, mul_zero]
    symm
    apply prod_eq_zero (mem_range.mpr hj)
    exact sub_self _

private theorem asc_product (j m : ℕ) :
    (m.factorial : ℝ) * ((j + m).choose j : ℝ) =
      ∏ i ∈ range m, ((j : ℝ) + i + 1) := by
  have hs : (j + m).choose j = (j + m).choose m := by
    rw [← Nat.choose_symm (Nat.le_add_left m j), Nat.add_sub_cancel]
  rw [hs, ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
    Nat.add_descFactorial_eq_ascFactorial, Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
  apply prod_congr rfl
  intro i _
  push_cast
  ring

private theorem scaled_coeff (n j m : ℕ) :
    (scaled n j).coeff m = baseCoeff m * delta n ^ m *
      (∏ i ∈ range m, ((j : ℝ) - i)) * (∏ i ∈ range m, ((j : ℝ) + i + 1)) := by
  rw [scaled, comp_C_mul_X_coeff, coeff_map, coeff_shiftedLegendre,
    ← desc_product, ← asc_product]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
  unfold baseCoeff
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp

private theorem factors_split (n m : ℕ) (hn : 0 < n) :
    factors n m = delta n ^ m *
      (∏ i ∈ range m, ((n : ℝ) - (i + 1))) *
      (∏ i ∈ range m, ((n : ℝ) + (i + 1))) := by
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have hd : (∏ _i ∈ range m, delta n) = delta n ^ m := by simp
  rw [factors, ← hd, ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  unfold delta
  field_simp
  ring

private theorem scaled_top_coeff (n m : ℕ) (hn : 0 < n) :
    (scaled n n).coeff (m + 1) =
      (1 + (m + 1 : ℕ) / (n : ℝ)) * (baseCoeff (m + 1) * factors n m) := by
  rw [scaled_coeff, factors_split n m hn,
    prod_range_succ' (fun i : ℕ => (n : ℝ) - i),
    prod_range_succ (fun i : ℕ => (n : ℝ) + i + 1), pow_succ]
  have hnR : (n : ℝ) ≠ 0 := by positivity
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero, add_assoc]
  unfold delta
  field_simp

private theorem scaled_lower_coeff (n m : ℕ) (hn : 0 < n) :
    (scaled n (n - 1)).coeff (m + 1) =
      (1 - (m + 1 : ℕ) / (n : ℝ)) * (baseCoeff (m + 1) * factors n m) := by
  rw [scaled_coeff, factors_split n m hn,
    prod_range_succ (fun i : ℕ => ((n - 1 : ℕ) : ℝ) - i),
    prod_range_succ' (fun i : ℕ => ((n - 1 : ℕ) : ℝ) + i + 1), pow_succ]
  push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
  have h₁ : (∏ i ∈ range m, ((n : ℝ) - 1 - i)) =
      ∏ i ∈ range m, ((n : ℝ) - (i + 1)) := by
    apply prod_congr rfl
    intro i _
    ring
  have h₂ : (∏ i ∈ range m, ((n : ℝ) - 1 + ((i : ℝ) + 1) + 1)) =
      ∏ i ∈ range m, ((n : ℝ) + (i + 1)) := by
    apply prod_congr rfl
    intro i _
    ring
  rw [h₁, h₂]
  have hnR : (n : ℝ) ≠ 0 := by positivity
  unfold delta
  field_simp
  ring

private theorem phi_coeff (n m : ℕ) (hn : 0 < n) :
    (phi n).coeff m = baseCoeff m * factors n m := by
  classical
  rw [phi, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [sum_ite_eq']
  split_ifs with hm
  · rfl
  · have ht : n - 1 ∈ range m := mem_range.mpr (by simp at hm; omega)
    have hz : (1 - delta n * (((n - 1 : ℕ) : ℝ) + 1)^2) = 0 := by
      rw [Nat.cast_sub (show 1 ≤ n by omega)]
      have hnR : (n : ℝ) ≠ 0 := by positivity
      unfold delta
      ring_nf
      simp [hnR]
    rw [factors, prod_eq_zero ht hz, mul_zero]

private theorem baseCoeff_step (m : ℕ) :
    ((m : ℝ) + 1)^2 * baseCoeff (m + 1) = -baseCoeff m := by
  unfold baseCoeff
  rw [Nat.factorial_succ, pow_succ (-1 : ℝ)]
  push_cast
  have hm : (m.factorial : ℝ) ≠ 0 := by positivity
  have hs : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private def middle (n : ℕ) : ℝ[X] := phi n - C (delta n) * (phi n * X)

private def euler (p : ℝ[X]) : ℝ[X] := p.derivative * X

private theorem euler_coeff (p : ℝ[X]) (m : ℕ) :
    (euler p).coeff m = (m : ℝ) * p.coeff m := by
  cases m <;> simp [euler, coeff_derivative, mul_comm]

private theorem middle_coeff (n m : ℕ) (hn : 0 < n) :
    (middle n).coeff (m + 1) = baseCoeff (m + 1) * factors n m := by
  rw [middle, coeff_sub, coeff_C_mul, coeff_mul_X, phi_coeff n _ hn,
    phi_coeff n _ hn, factors, prod_range_succ]
  change baseCoeff (m + 1) *
      (factors n m * (1 - delta n * ((m : ℝ) + 1)^2)) -
        delta n * (baseCoeff m * factors n m) = _
  linear_combination -delta n * factors n m * baseCoeff_step m

private theorem scaled_top (n : ℕ) (hn : 0 < n) :
    scaled n n = middle n + C ((n : ℝ)⁻¹) * euler (middle n) := by
  ext m
  cases m with
  | zero => simp [middle, euler, scaled, coeff_shiftedLegendre, phi_coeff n 0 hn,
      baseCoeff, factors]
  | succ m =>
    rw [scaled_top_coeff n m hn, coeff_add, coeff_C_mul, euler_coeff, middle_coeff n m hn]
    rw [div_eq_mul_inv]
    ring

private theorem scaled_lower (n : ℕ) (hn : 0 < n) :
    scaled n (n - 1) = middle n - C ((n : ℝ)⁻¹) * euler (middle n) := by
  ext m
  cases m with
  | zero => simp [middle, euler, scaled, coeff_shiftedLegendre, phi_coeff n 0 hn,
      baseCoeff, factors]
  | succ m =>
    rw [scaled_lower_coeff n m hn, coeff_sub, coeff_C_mul, euler_coeff, middle_coeff n m hn]
    rw [div_eq_mul_inv]
    ring

private theorem euler_middle (n : ℕ) (hn : 0 < n) :
    euler (euler (middle n)) = -(phi n * X) := by
  ext m
  cases m with
  | zero => simp [euler]
  | succ m =>
    rw [euler_coeff, euler_coeff, middle_coeff n m hn, coeff_neg, coeff_mul_X, phi_coeff n m hn]
    push_cast
    linear_combination factors n m * baseCoeff_step m

private def stretch (p : ℝ[X]) (x : ℝ) : ℝ[X] := p.comp (C x * X)

private theorem stretch_euler (p : ℝ[X]) (x : ℝ) :
    (stretch p x).derivative * X = stretch (euler p) x := by
  simp only [stretch, euler, derivative_comp, derivative_mul, derivative_C, derivative_X,
    zero_mul, mul_one, zero_add, mul_comp, X_comp]
  ring

private theorem stretch_middle (n : ℕ) (x : ℝ) :
    stretch (middle n) x = (1 - C (delta n) * (C x * X)) * stretch (phi n) x := by
  simp only [middle, stretch, sub_comp, mul_comp, C_comp, X_comp]
  ring

private def wronskian (n : ℕ) (x y : ℝ) : ℝ[X] :=
  stretch (middle n) x * stretch (euler (middle n)) y -
    stretch (euler (middle n)) x * stretch (middle n) y

private theorem wronskian_derivative (n : ℕ) (hn : 0 < n) (x y : ℝ) :
    (wronskian n x y).derivative = C (x - y) * stretch (phi n) x * stretch (phi n) y := by
  apply mul_right_cancel₀ (X_ne_zero (R := ℝ))
  rw [wronskian, derivative_sub, derivative_mul, derivative_mul, sub_mul, add_mul, add_mul]
  conv_lhs =>
    rw [mul_right_comm, stretch_euler, mul_assoc _ _ X, stretch_euler,
      mul_right_comm, stretch_euler, mul_assoc _ _ X, stretch_euler]
  rw [euler_middle n hn, stretch_middle n x, stretch_middle n y]
  have hz (z : ℝ) :
      stretch (-(phi n * X)) z = -(stretch (phi n) z * (C z * X)) := by
    simp [stretch, neg_comp, mul_comp]
  rw [hz, hz, map_sub]
  ring

private theorem scaledKernel_wronskian (n : ℕ) (hn : 0 < n) (x y : ℝ) :
    (x - y) * ScaledLegendre.scaledKernel n x y = (wronskian n x y).eval 1 := by
  have hc := scaledKernel_cross n x y
  simp only [← eval_scaled, scaled_top n hn, scaled_lower n hn, eval_add, eval_sub,
    eval_mul, eval_C] at hc
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have hh : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hnR
  simp only [wronskian, stretch, eval_mul, eval_sub, eval_comp, eval_C, eval_X, mul_one]
  linear_combination -hc / 2 +
    ((middle n).eval x * (euler (middle n)).eval y -
      (euler (middle n)).eval x * (middle n).eval y) * hh

private theorem wronskian_integral (n : ℕ) (hn : 0 < n) (x y : ℝ) :
    (wronskian n x y).eval 1 =
      (x - y) * ∫ t in (0 : ℝ)..1, (phi n).eval (t * x) * (phi n).eval (t * y) := by
  have hd (t : ℝ) : HasDerivAt ((wronskian n x y).eval)
      ((x - y) * ((phi n).eval (t * x) * (phi n).eval (t * y))) t := by
    have h := (wronskian n x y).hasDerivAt t
    rw [wronskian_derivative n hn] at h
    simpa [stretch, eval_comp, mul_assoc, mul_comm t] using h
  have hc : Continuous (fun t : ℝ => (x - y) * ((phi n).eval (t * x) * (phi n).eval (t * y))) :=
    continuous_const.mul (((phi n).continuous.comp (continuous_id.mul continuous_const)).mul
      ((phi n).continuous.comp (continuous_id.mul continuous_const)))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun t _ => hd t) (hc.intervalIntegrable _ _)
  have h0 : (wronskian n x y).eval 0 = 0 := by
    simp [wronskian, stretch, euler]
  rw [h0, sub_zero, intervalIntegral.integral_const_mul] at hi
  exact hi.symm

/-- Exact finite integral pairing for the scaled Legendre kernel at all real arguments. -/
theorem scaledKernel_eq_integral (n : ℕ) (hn : 0 < n) (x y : ℝ) :
    ScaledLegendre.scaledKernel n x y =
      ∫ t in (0 : ℝ)..1, (phi n).eval (t * x) * (phi n).eval (t * y) := by
  have hK : Continuous (ScaledLegendre.scaledKernel n x) := by
    have h (j : Fin n) : Continuous (ScaledLegendre.scaledColumn n j) := by
      change Continuous (fun z => Real.sqrt (weight j) *
        shifted j (z / (n : ℝ)^2) / n)
      simp only [← eval_scaled]
      exact ((continuous_const.mul (scaled n j).continuous).div_const _)
    exact continuous_finsetSum _ (fun j _ => continuous_const.mul (h j))
  have hI : Continuous (fun z : ℝ =>
      ∫ t in (0 : ℝ)..1, (phi n).eval (t * x) * (phi n).eval (t * z)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact ((phi n).continuous.comp (continuous_snd.mul continuous_const)).mul
      ((phi n).continuous.comp (continuous_snd.mul continuous_fst))
  have hclosed := isClosed_eq hK hI
  have hdense := dense_compl_singleton x
  have hsub : ({x}ᶜ : Set ℝ) ⊆ {z | ScaledLegendre.scaledKernel n x z =
      ∫ t in (0 : ℝ)..1, (phi n).eval (t * x) * (phi n).eval (t * z)} := by
    intro z hz
    have hne : x - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
    exact mul_left_cancel₀ hne
      ((scaledKernel_wronskian n hn x z).trans (wronskian_integral n hn x z))
  exact (closure_minimal hsub hclosed) (hdense y)

end D5.S3.Analytic.Fourier.CauchyCompound.FiniteLegendrePairing
