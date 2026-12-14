/- GID: D5/S3/Analytic/ChammamHermiteIndex/PolynomialCertificate
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Lower and upper polynomial certificates and beta endpoint rates. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Analytic.ChammamHermiteIndex.MomentOperators
import D5.S3.Analytic.ChammamHermiteIndex.MixturePositivity
import D5.S3.Analytic.ChammamCauchyPositivity
import D5.S3.Analytic.KummerRatio.BetaIntegral
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

namespace D5.S3.Analytic.ChammamHermiteIndex

/-! ## Lower bound for the polynomial certificate -/

namespace Certificate

open private A D D_apply Functional RankOne.Poly Positive dad dad_moment
  dad_polynomial_square_nonneg operatorFunctional operatorFunctional_apply symmetric_dad from
  D5.S3.Analytic.ChammamHermiteIndex.MomentOperators
open Polynomial (C X aeval)

noncomputable section

private abbrev uLam (u : Functional) (lam : ℝ) := operatorFunctional u (dad u lam)

/-- The Hermite certificate, written as a sum of two real polynomial squares. -/
private def Q (y : ℝ) (h : RankOne.Poly) : RankOne.Poly :=
  (1 + X ^ 2 * h) ^ 2 + (X * C y * h) ^ 2

private theorem Q_two_squares (y : ℝ) (h : RankOne.Poly) :
    1 + X ^ 2 * (2 * h + (X ^ 2 + C y ^ 2) * h ^ 2) = Q y h := by
  unfold Q
  ring

/-- A second square completion gives a lower bound using only the second moment. -/
private theorem Q_completed (y : ℝ) (h : RankOne.Poly) :
    C (4 * y ^ 2) * Q y h =
      C (y ^ 2) * (1 + 2 * X ^ 2 * h) ^ 2 +
      (2 * X * C (y ^ 2) * h + X) ^ 2 +
      (C (3 * y ^ 2) - X ^ 2) := by
  simp only [Q, map_pow, map_mul, map_ofNat]
  ring

private theorem D_one (u : Functional) (lam : ℝ) :
    D u lam 1 = Real.sqrt lam • (1 : RankOne.Poly) := by
  rw [D_apply, u.property, mul_one]
  nth_rw 1 [← one_smul ℝ (1 : RankOne.Poly)]
  rw [← add_smul]
  congr 1
  ring

private theorem dad_one (u : Functional) (lam : ℝ) :
    dad u lam 1 = Real.sqrt lam • D u lam X := by
  change D u lam (A (D u lam 1)) = _
  rw [D_one, map_smul, map_smul]
  have hA : A 1 = X := by
    change X * 1 = X
    exact mul_one X
  rw [hA]

private theorem dad_second_moment (u : Functional) {lam : ℝ} (hlam : 0 ≤ lam) :
    (uLam u lam).val (X ^ 2) =
      lam * (u.val (X ^ 2) + (lam - 1) * u.val X ^ 2) := by
  rw [dad_moment, pow_two, Module.End.mul_apply]
  have hs := symmetric_dad u lam (dad u lam 1) 1
  change u.val (dad u lam (dad u lam 1) * 1) = _ at hs
  rw [mul_one] at hs
  rw [hs, dad_one, D_apply, smul_mul_smul_comm, map_smul, smul_eq_mul,
    ← pow_two, Real.sq_sqrt hlam]
  congr 1
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    map_add, map_smul, u.property, smul_eq_mul]
  calc
    _ = u.val (X ^ 2) + ((Real.sqrt lam) ^ 2 - 1) * u.val X ^ 2 := by
      rw [pow_two]
      ring
    _ = _ := by rw [Real.sq_sqrt hlam]

private theorem Q_at_zero (u : Functional) (y : ℝ) (h : RankOne.Poly) :
    (uLam u 0).val (Q y h) = 1 := by
  have hT : dad u 0 1 = 0 := by rw [dad_one, Real.sqrt_zero, zero_smul]
  have hmul (p : RankOne.Poly) : (aeval (dad u 0) (p * X)) 1 = 0 := by
    rw [map_mul, Polynomial.aeval_X, Module.End.mul_apply, hT, map_zero]
  have hQ : Q y h = 1 + (X * (2 * h + (X ^ 2 + C y ^ 2) * h ^ 2)) * X := by
    rw [← Q_two_squares]
    ring
  rw [hQ, operatorFunctional_apply, map_add (aeval (dad u 0)), LinearMap.add_apply,
    map_one (aeval (dad u 0)), hmul, add_zero]
  exact u.property

private theorem Q_half_of_second_moment (u : Functional) (hu : Positive u)
    {lam : ℝ} (y : ℝ) (h : RankOne.Poly)
    (hm : (uLam u lam).val (X ^ 2) ≤ y ^ 2)
    (hzero : y = 0 → lam = 0) :
    1 / 2 ≤ (uLam u lam).val (Q y h) := by
  by_cases hy : y = 0
  · rw [hzero hy, Q_at_zero]
    norm_num
  have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  have hpos := dad_polynomial_square_nonneg hu lam
  have hfirst := hpos (1 + 2 * X ^ 2 * h)
  have hsecond := hpos (2 * X * C (y ^ 2) * h + X)
  let v := uLam u lam
  have hC (c : ℝ) (p : RankOne.Poly) : v.val (C c * p) = c * v.val p := by
    rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
  have hconst (c : ℝ) : v.val (C c) = c := by
    rw [← mul_one (C c), hC, v.property, mul_one]
  have heq := congrArg (fun p => v.val p) (Q_completed y h)
  change v.val _ = v.val _ at heq
  simp only [map_add, map_sub, hC, hconst] at heq
  have hscale : 0 < 4 * y ^ 2 := mul_pos (by norm_num) hy2
  have hscaled : (4 * y ^ 2) * (1 / 2) ≤ (4 * y ^ 2) * v.val (Q y h) := by
    have hnonneg := mul_nonneg hy2.le hfirst
    linarith only [heq, hm, hnonneg, hsecond]
  exact le_of_mul_le_mul_left hscaled hscale

/-- The parameter window suffices for centered input or a contraction. -/
private theorem Q_half (u : Functional) (hu : Positive u)
    {lam : ℝ} (hlam : 0 ≤ lam) (y : ℝ) (h : RankOne.Poly)
    (hbound : lam ≤ y ^ 2 / (1 + u.val (X ^ 2)))
    (hinput : u.val X = 0 ∨ lam ≤ 1) :
    1 / 2 ≤ (uLam u lam).val (Q y h) := by
  have hmoment : 0 ≤ u.val (X ^ 2) := hu X
  have hdenom : 0 < 1 + u.val (X ^ 2) := by linarith
  have hwindow := (le_div_iff₀ hdenom).mp hbound
  apply Q_half_of_second_moment u hu y h
  · rw [dad_second_moment u hlam]
    have hcorrection : (lam - 1) * u.val X ^ 2 ≤ 0 := by
      rcases hinput with hcenter | hcontract
      · simp [hcenter]
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hcontract) (sq_nonneg _)
    calc
      _ ≤ lam * u.val (X ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hlam
      _ ≤ y ^ 2 := by linarith
  · intro hy
    subst y
    simp at hbound
    exact le_antisymm hbound hlam

end

end Certificate

/-! ## Hermite evaluation at imaginary arguments -/

namespace ImaginaryEvaluation

noncomputable section

open Polynomial
open scoped BigOperators Nat

/-- The coefficient of degree `2 * j` becomes the coefficient of degree `j`. -/
private def evenPart (m : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (m + 1), C ((hermite (2 * m)).coeff (2 * j) : ℝ) * X ^ j

private def magnitude (m j : ℕ) : ℝ :=
  ((2 * (m - j) - 1)‼ : ℝ) * (Nat.choose (2 * m) (2 * j) : ℝ)

private theorem signed_term (m j : ℕ) (hj : j ≤ m) (t : ℝ) :
    (-1 : ℝ) ^ m * ((hermite (2 * m)).coeff (2 * j) : ℝ) * (-t) ^ j =
      magnitude m j * t ^ j := by
  have hindex : 2 * (m - j) + 2 * j = 2 * m := by omega
  have hc := coeff_hermite_explicit (m - j) (2 * j)
  rw [hindex] at hc
  rw [hc]
  push_cast
  have hs : (-1 : ℝ) ^ m * (-1) ^ (m - j) * (-1) ^ j = 1 := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hj, ← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    _ = ((-1 : ℝ) ^ m * (-1) ^ (m - j) * (-1) ^ j) *
          (magnitude m j * t ^ j) := by
        rw [show -t = (-1) * t by ring, mul_pow]
        unfold magnitude
        ring
    _ = _ := by rw [hs, one_mul]

/-- Every summand has the same sign before multiplying the evaluation by `(-1)^m`. -/
private theorem signed_eval (m : ℕ) (t : ℝ) :
    (-1 : ℝ) ^ m * (evenPart m).eval (-t) =
      ∑ j ∈ Finset.range (m + 1), magnitude m j * t ^ j := by
  simp only [evenPart, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← mul_assoc]
  exact signed_term m j (by simpa using Finset.mem_range.mp hj) t

private theorem magnitude_one (m : ℕ) :
    magnitude (m + 1) 1 = ((2 * (m + 1) - 1)‼ : ℝ) * (m + 1 : ℝ) := by
  have hc : Nat.choose (2 * (m + 1)) 2 = (m + 1) * (2 * (m + 1) - 1) := by
    rw [Nat.choose_two_right]
    rw [show 2 * (m + 1) * (2 * (m + 1) - 1) =
      ((m + 1) * (2 * (m + 1) - 1)) * 2 by ac_rfl]
    omega
  have hd : (2 * (m + 1) - 1)‼ = (2 * (m + 1) - 1) * (2 * m - 1)‼ := by
    have h := Nat.doubleFactorial_add_one (2 * m)
    convert h using 2 <;> omega
  simp only [magnitude, Nat.add_sub_cancel, mul_one, hc, hd, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  ring

private theorem signed_eval_lower_bound (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ((2 * m - 1)‼ : ℝ) * (1 + (m : ℝ) * t) ≤
      (-1 : ℝ) ^ m * (evenPart m).eval (-t) := by
  rw [signed_eval]
  cases m with
  | zero => simp [magnitude]
  | succ m =>
      have hnonneg (j : ℕ) : 0 ≤ magnitude (m + 1) j * t ^ j := by
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg ht _)
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [zero_add, magnitude_one, pow_zero, pow_one, mul_one]
      have htail : 0 ≤ ∑ j ∈ Finset.range m, magnitude (m + 1) (j + 1 + 1) * t ^ (j + 1 + 1) :=
        Finset.sum_nonneg fun j _ => hnonneg (j + 1 + 1)
      have hzero : magnitude (m + 1) 0 = ((2 * (m + 1) - 1)‼ : ℝ) := by
        simp [magnitude]
      rw [hzero, Nat.cast_succ]
      linarith

/-- The squared argument of `sqrt 2 * i * y` is `- (2 * y^2)`. -/
private theorem lower_bound (m : ℕ) (y : ℝ) :
    ((2 * m - 1)‼ : ℝ) * (1 + 2 * (m : ℝ) * y ^ 2) ≤
      |(evenPart m).eval (-(2 * y ^ 2))| := by
  have h := signed_eval_lower_bound m (t := 2 * y ^ 2) (by positivity)
  rw [show (m : ℝ) * (2 * y ^ 2) = 2 * (m : ℝ) * y ^ 2 by ring] at h
  refine h.trans (le_trans (le_abs_self _) ?_)
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

private theorem hermite_even_expansion (m : ℕ) :
    hermite (2 * m) =
      ∑ j ∈ Finset.range (m + 1), C ((hermite (2 * m)).coeff (2 * j)) * X ^ (2 * j) := by
  ext k
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hk : k % 2 = 0
  · let j := k / 2
    have hkj : k = 2 * j := by dsimp [j]; omega
    rw [hkj]
    by_cases hj : j ≤ m
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        have hne : 2 * j ≠ 2 * b := by omega
        simp [hne]
      · intro h
        exact (h (Finset.mem_range.mpr (by omega))).elim
    · rw [coeff_hermite_of_lt (by omega : 2 * m < 2 * j)]
      symm
      apply Finset.sum_eq_zero
      intro b hb
      have hb' := Finset.mem_range.mp hb
      have hne : 2 * j ≠ 2 * b := by omega
      simp [hne]
  · have ho : Odd (2 * m + k) := ⟨m + k / 2, by omega⟩
    rw [coeff_hermite_of_odd_add ho]
    symm
    apply Finset.sum_eq_zero
    intro j _
    have hne : k ≠ 2 * j := by omega
    simp [hne]

end

end ImaginaryEvaluation

/-! ## Upper bound for the polynomial certificate -/

namespace UpperBound

noncomputable section

open Polynomial
open private Hermite.Poly H h H_h_sq from
  D5.S3.Analytic.ChammamHermiteIndex.MomentOperators
open ImaginaryEvaluation (evenPart hermite_even_expansion)
open Certificate (Q Q_two_squares)
open scoped BigOperators Nat

/-- The scaled even Hermite polynomial is a polynomial in `2 * X^2`. -/
private theorem h_even_eq (m : ℕ) : h (2 * m) = (evenPart m).comp (C 2 * X ^ 2) := by
  have hs : (C (Real.sqrt 2) * (X : Hermite.Poly)) ^ 2 = C 2 * X ^ 2 := by
    rw [mul_pow, ← map_pow, Real.sq_sqrt (by norm_num)]
  rw [h, hermite_even_expansion, evenPart]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X,
    Int.coe_castRingHom, sum_comp, C_mul_comp, pow_comp, X_comp, pow_mul, hs]

/-- The real value of the scaled even Hermite polynomial at the imaginary argument. -/
private def a (m : ℕ) (y : ℝ) : ℝ := (evenPart m).eval (-(2 * y ^ 2))

private theorem a_ne_zero (m : ℕ) (y : ℝ) : a m y ≠ 0 := by
  have hpos : 0 < ((2 * m - 1)‼ : ℝ) * (1 + 2 * (m : ℝ) * y ^ 2) := by
    positivity
  exact abs_pos.mp (hpos.trans_le (ImaginaryEvaluation.lower_bound m y))

private theorem a_sq_lower_bound (m : ℕ) (y : ℝ) :
    ((2 * m - 1)‼ : ℝ) ^ 2 * (1 + 2 * (m : ℝ) * y ^ 2) ^ 2 ≤ a m y ^ 2 := by
  rw [← mul_pow, ← sq_abs (a m y)]
  exact (sq_le_sq₀ (by positivity) (abs_nonneg (a m y))).2
    (ImaginaryEvaluation.lower_bound m y)

/-- Normalize the scaled even Hermite polynomial by its value `a m y`. -/
private def q (m : ℕ) (y : ℝ) : Hermite.Poly := C ((a m y)⁻¹) * h (2 * m)

private theorem q_factor (m : ℕ) (y : ℝ) :
    ∃ k : Hermite.Poly, q m y = 1 + (X ^ 2 + C (y ^ 2)) * k := by
  let z : ℝ := -(2 * y ^ 2)
  let p : Hermite.Poly := C ((a m y)⁻¹) * evenPart m
  let s : Hermite.Poly := C 2 * X ^ 2
  have heval : p.eval z = 1 := by
    simp only [p, eval_mul, eval_C]
    exact inv_mul_cancel₀ (a_ne_zero m y)
  obtain ⟨r, hr⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := z)
  rw [heval, map_one] at hr
  have hp : p = 1 + (X - C z) * r := by
    rw [← hr]
    ring
  have hfactor : (X - C z).comp s = (X ^ 2 + C (y ^ 2)) * C 2 := by
    rw [sub_comp, X_comp, C_comp]
    simp only [s, z, map_neg, map_mul]
    ring
  have hq : q m y = p.comp s := by
    simp only [q, h_even_eq, p, s, C_mul_comp]
  refine ⟨C 2 * r.comp s, ?_⟩
  rw [hq, hp, add_comp, one_comp, mul_comp, hfactor, mul_assoc]

/-- Evaluate the certificate using the quotient of the normalized polynomial minus one. -/
private theorem eval_Q_of_factorization {q k : Hermite.Poly} {y : ℝ} (hy : 0 < y)
    (hfactor : q = 1 + (X ^ 2 + C (y ^ 2)) * k) (x : ℝ) :
    (Q y k).eval x = y ^ 2 / (x ^ 2 + y ^ 2) +
      (x ^ 2 / (x ^ 2 + y ^ 2)) * (q.eval x) ^ 2 := by
  have hden : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  rw [← Q_two_squares, hfactor]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat]
  field_simp [hden]
  ring

private theorem factorial_div_doubleFactorial_sq (m : ℕ) :
    ((2 * m)! : ℝ) / ((2 * m - 1)‼ : ℝ) ^ 2 = 4 ^ m / (m.centralBinom : ℝ) := by
  have hdf : (2 * m)! = 2 ^ m * m ! * (2 * m - 1)‼ := by
    cases m with
    | zero => rfl
    | succ m =>
        have hm : 2 * (m + 1) - 1 + 1 = 2 * (m + 1) := by omega
        simpa only [hm, Nat.doubleFactorial_two_mul] using
          Nat.factorial_eq_mul_doubleFactorial (2 * (m + 1) - 1)
  have hchoose : m.centralBinom * m ! * m ! = (2 * m)! := by
    simpa only [two_mul, Nat.centralBinom] using Nat.add_choose_mul_factorial_mul_factorial m m
  let F : ℝ := (m ! : ℝ)
  let D : ℝ := ((2 * m - 1)‼ : ℝ)
  let N : ℝ := ((2 * m)! : ℝ)
  let B : ℝ := (m.centralBinom : ℝ)
  have hN : N = 2 ^ m * F * D := by
    dsimp [N, F, D]
    exact_mod_cast hdf
  have hB : B * F * F = N := by
    dsimp [B, F, N]
    exact_mod_cast hchoose
  have hFB : B * F = 2 ^ m * D := by
    apply mul_right_cancel₀ (show F ≠ 0 by dsimp [F]; positivity)
    calc
      B * F * F = N := hB
      _ = (2 ^ m * D) * F := by rw [hN]; ring
  have hD : D ≠ 0 := by dsimp [D]; positivity
  have hB_ne : B ≠ 0 := by
    dsimp [B]
    exact_mod_cast Nat.centralBinom_ne_zero m
  change N / D ^ 2 = 4 ^ m / B
  apply (div_eq_div_iff (pow_ne_zero 2 hD) hB_ne).2
  calc
    N * B = (2 ^ m * D) * (B * F) := by rw [hN]; ring
    _ = ((2 : ℝ) ^ m) ^ 2 * D ^ 2 := by rw [hFB]; ring
    _ = 4 ^ m * D ^ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
        ← pow_mul (2 : ℝ) m 2, ← pow_mul (2 : ℝ) 2 m, Nat.mul_comm m 2]

private theorem factorial_div_doubleFactorial_sq_le (m : ℕ) (hm : 0 < m) :
    ((2 * m)! : ℝ) / ((2 * m - 1)‼ : ℝ) ^ 2 ≤ 2 * (m : ℝ) := by
  rw [factorial_div_doubleFactorial_sq]
  have hc : (0 : ℝ) < (m.centralBinom : ℝ) := by
    exact_mod_cast Nat.centralBinom_pos m
  apply (div_le_iff₀ hc).2
  exact_mod_cast Nat.four_pow_le_two_mul_self_mul_centralBinom m hm

private theorem H_q_sq (m : ℕ) (y : ℝ) : H (q m y ^ 2) = ((2 * m)! : ℝ) / a m y ^ 2 := by
  rw [q, mul_pow, ← map_pow, ← smul_eq_C_mul, map_smul, smul_eq_mul, H_h_sq,
    inv_pow, div_eq_inv_mul]

private theorem H_q_sq_le_ratio (m : ℕ) (hm : 0 < m) (y : ℝ) :
    H (q m y ^ 2) ≤ (2 * (m : ℝ)) / (1 + 2 * (m : ℝ) * y ^ 2) ^ 2 := by
  let D : ℝ := ((2 * m - 1)‼ : ℝ)
  let S : ℝ := 1 + 2 * (m : ℝ) * y ^ 2
  change H (q m y ^ 2) ≤ (2 * (m : ℝ)) / S ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  have ha : 0 < a m y ^ 2 := sq_pos_of_ne_zero (a_ne_zero m y)
  have hnum : ((2 * m)! : ℝ) ≤ (2 * (m : ℝ)) * D ^ 2 :=
    (div_le_iff₀ (pow_pos hD 2)).mp (factorial_div_doubleFactorial_sq_le m hm)
  have hden : D ^ 2 * S ^ 2 ≤ a m y ^ 2 := a_sq_lower_bound m y
  rw [H_q_sq, div_le_iff₀ ha]
  calc
    _ ≤ (2 * (m : ℝ)) * D ^ 2 := hnum
    _ = ((2 * (m : ℝ)) / S ^ 2) * (D ^ 2 * S ^ 2) := by field_simp [hS.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)

private theorem H_q_sq_le (m : ℕ) {y : ℝ} (hy : 0 < y) (hm : max 1 (y ^ (-5 : ℤ)) ≤ (m : ℝ)) :
    H (q m y ^ 2) ≤ y := by
  have hm_one : (1 : ℝ) ≤ (m : ℝ) := (le_max_left _ _).trans hm
  have hm_pos : 0 < m := by exact_mod_cast (zero_lt_one.trans_le hm_one)
  have hinv : (y ^ 5)⁻¹ ≤ (m : ℝ) := by
    simpa only [zpow_neg, zpow_ofNat] using (le_max_right 1 (y ^ (-5 : ℤ))).trans hm
  have hmy : 1 ≤ (m : ℝ) * y ^ 5 := (inv_le_iff_one_le_mul₀ (pow_pos hy 5)).mp hinv
  have ht : 0 ≤ 2 * (m : ℝ) * y ^ 2 := by positivity
  have ht_le : 2 * (m : ℝ) * y ^ 2 ≤ 1 + 2 * (m : ℝ) * y ^ 2 :=
    le_add_of_nonneg_left zero_le_one
  refine (H_q_sq_le_ratio m hm_pos y).trans ((div_le_iff₀ (by positivity)).2 ?_)
  calc
    2 * (m : ℝ) ≤ (2 * (m : ℝ)) * (2 * (m : ℝ) * y ^ 5) := by
      apply le_mul_of_one_le_right (by positivity)
      linarith only [hmy]
    _ = y * (2 * (m : ℝ) * y ^ 2) ^ 2 := by ring
    _ ≤ y * (1 + 2 * (m : ℝ) * y ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ ht (by positivity)).2 ht_le) hy.le

private theorem upper_certificate (m : ℕ) {y : ℝ} (hy : 0 < y)
    (hm : max 1 (y ^ (-5 : ℤ)) ≤ (m : ℝ)) :
    ∃ k : Hermite.Poly, q m y = 1 + (X ^ 2 + C (y ^ 2)) * k ∧
      (∀ x : ℝ, (Q y k).eval x = y ^ 2 / (x ^ 2 + y ^ 2) +
        (x ^ 2 / (x ^ 2 + y ^ 2)) * ((q m y).eval x) ^ 2) ∧
      H (q m y ^ 2) ≤ y := by
  obtain ⟨k, hk⟩ := q_factor m y
  exact ⟨k, hk, eval_Q_of_factorization hy hk, H_q_sq_le m hy hm⟩

end

end UpperBound

/-! ## Beta mass near zero -/

namespace BetaRate

open private Beta.beta_normalizing_integral_pos from
  D5.S3.Analytic.ChammamHermiteIndex.MixturePositivity

open MeasureTheory Set
open scoped Real
open D5.S3.Analytic.KummerRatio.BetaIntegral (intervalIntegrable_beta)

noncomputable section

private def betaDensity (r t : ℝ) : ℝ := t ^ (r - 1) * (1 - t) ^ ((1 - r) - 1)

private def betaNormalizer (r : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, betaDensity r t

private def normalizedBetaIntegral (r : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..1, f t * betaDensity r t) / betaNormalizer r

private theorem betaNormalizer_pos {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    0 < betaNormalizer r := Beta.beta_normalizing_integral_pos hr hr₁

/-- A lower bound on the normalized beta integral from a lower bound on the window. -/
private theorem normalized_beta_window_bound {r δ : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (hδ : 0 < δ) (hδ₁ : δ < 1) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hf₀ : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t)
    (hfhalf : ∀ t ∈ Ioc (0 : ℝ) δ, (1 / 2 : ℝ) ≤ f t) :
    δ ^ r / (2 * r * betaNormalizer r) ≤ normalizedBetaIntegral r f := by
  have hdensity : IntervalIntegrable (betaDensity r) volume 0 1 :=
    intervalIntegrable_beta hr (sub_pos.mpr hr₁)
  have hweighted : IntervalIntegrable (fun t => f t * betaDensity r t) volume 0 1 :=
    hdensity.continuousOn_mul (by simpa only [uIcc_of_le zero_le_one] using hf)
  have hwindow : IntervalIntegrable (fun t => f t * betaDensity r t) volume 0 δ :=
    hweighted.mono_set (by
      rw [uIcc_of_le hδ.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl hδ₁.le)
  have hpow : -1 < r - 1 := by linarith
  have hpowerIntegral : IntervalIntegrable (fun t : ℝ => t ^ (r - 1)) volume 0 δ :=
    intervalIntegral.intervalIntegrable_rpow' hpow
  have hcompare := intervalIntegral.integral_mono_on_of_le_Ioo hδ.le
    (hpowerIntegral.const_mul (1 / 2 : ℝ)) hwindow (by
      intro t ht
      have ht₁ : t < 1 := ht.2.trans hδ₁
      have hfactor : 1 ≤ (1 - t) ^ ((1 - r) - 1) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos (sub_pos.mpr ht₁) (by linarith [ht.1])
          (by linarith)
      have htPow := Real.rpow_nonneg ht.1.le (r - 1)
      have hhalf := hfhalf t ⟨ht.1, ht.2.le⟩
      have hft : 0 ≤ f t := by linarith
      calc
        (1 / 2 : ℝ) * t ^ (r - 1) ≤ f t * t ^ (r - 1) :=
          mul_le_mul_of_nonneg_right hhalf htPow
        _ ≤ f t * betaDensity r t := by
          rw [betaDensity, ← mul_assoc]
          exact le_mul_of_one_le_right (mul_nonneg hft htPow) hfactor)
  have hnumerator : (∫ t in (0 : ℝ)..δ, (1 / 2 : ℝ) * t ^ (r - 1)) = δ ^ r / (2 * r) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hpow),
      sub_add_cancel, Real.zero_rpow hr.ne', sub_zero]
    ring
  have hrestrict : (∫ t in (0 : ℝ)..δ, f t * betaDensity r t) ≤
      ∫ t in (0 : ℝ)..1, f t * betaDensity r t := by
    apply intervalIntegral.integral_mono_interval le_rfl hδ.le hδ₁.le _ hweighted
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))]
      with t ht
    exact mul_nonneg (hf₀ t ⟨ht.1.le, ht.2⟩)
      (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _))
  rw [hnumerator] at hcompare
  unfold normalizedBetaIntegral
  rw [div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right (hcompare.trans hrestrict) (betaNormalizer_pos hr hr₁).le

/-- The window `y ^ 2 / C` gives a lower bound with a positive coefficient of `y ^ (2 * r)`. -/
private theorem normalized_beta_scaled_window_bound {r C y : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (hC : 0 < C) (hy : 0 < y) (hyC : y ^ 2 < C)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hf₀ : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t)
    (hfhalf : ∀ t ∈ Ioc (0 : ℝ) (y ^ 2 / C), (1 / 2 : ℝ) ≤ f t) :
    (1 / (C ^ r * (2 * r * betaNormalizer r))) * y ^ (2 * r) ≤ normalizedBetaIntegral r f := by
  have hδ : 0 < y ^ 2 / C := div_pos (pow_pos hy 2) hC
  have hδ₁ : y ^ 2 / C < 1 := (div_lt_one hC).mpr hyC
  have h := normalized_beta_window_bound hr hr₁ hδ hδ₁ hf hf₀ hfhalf
  rw [Real.div_rpow (sq_nonneg y) hC.le, ← Real.rpow_natCast_mul hy.le 2 r, div_div] at h
  simpa only [Nat.cast_ofNat, div_eq_inv_mul, mul_one] using h

/-- A positive multiple of `y ^ (2 * r)` cannot be bounded by `5 * y` near zero. -/
private theorem small_y_rate_contradiction {r B₀ ε : ℝ} (hr : r < 1 / 2)
    (hB₀ : 0 < B₀) (hε : 0 < ε)
    (hbound : ∀ y ∈ Ioo (0 : ℝ) ε, B₀ * y ^ (2 * r) ≤ 5 * y) : False := by
  have hs : 0 < 1 - 2 * r := by linarith
  have hB₅ : 0 < B₀ / 5 := div_pos hB₀ (by norm_num)
  let a : ℝ := (B₀ / 5) ^ (1 - 2 * r)⁻¹
  have ha : 0 < a := Real.rpow_pos_of_pos hB₅ _
  let y : ℝ := min ε a / 2
  obtain ⟨hy, hymin⟩ : 0 < y ∧ y < min ε a := by
    have hm := lt_min hε ha
    dsimp [y]
    constructor <;> linarith
  have hpower : y ^ (1 - 2 * r) < B₀ / 5 := by
    calc
      _ < a ^ (1 - 2 * r) := Real.rpow_lt_rpow hy.le (hymin.trans_le (min_le_right _ _)) hs
      _ = B₀ / 5 := Real.rpow_inv_rpow hB₅.le hs.ne'
  have hfactor : 5 * y ^ (1 - 2 * r) < B₀ := by
    simpa only [mul_comm] using (lt_div_iff₀ (by norm_num : (0 : ℝ) < 5)).mp hpower
  have hy_split : y ^ (2 * r) * y ^ (1 - 2 * r) = y := by
    rw [← Real.rpow_add hy, show 2 * r + (1 - 2 * r) = 1 by ring, Real.rpow_one]
  have hstrict : 5 * y < B₀ * y ^ (2 * r) := by
    calc
      5 * y = 5 * (y ^ (2 * r) * y ^ (1 - 2 * r)) := congrArg (5 * ·) hy_split.symm
      _ = y ^ (2 * r) * (5 * y ^ (1 - 2 * r)) := by ring
      _ < y ^ (2 * r) * B₀ := mul_lt_mul_of_pos_left hfactor (Real.rpow_pos_of_pos hy _)
      _ = B₀ * y ^ (2 * r) := mul_comm _ _
  exact hstrict.not_ge (hbound y ⟨hy, hymin.trans_le (min_le_left _ _)⟩)

/-- The normalized beta window is incompatible with a linear upper bound near zero. -/
private theorem normalized_beta_scaled_rate_contradiction {r C ε : ℝ}
    (hr : 0 < r) (hrhalf : r < 1 / 2) (hC : 0 < C) (hε : 0 < ε)
    {f : ℝ → ℝ → ℝ}
    (hf : ∀ y ∈ Ioo (0 : ℝ) ε, ContinuousOn (f y) (Icc 0 1))
    (hf₀ : ∀ y ∈ Ioo (0 : ℝ) ε, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f y t)
    (hfhalf : ∀ y ∈ Ioo (0 : ℝ) ε, ∀ t ∈ Ioc (0 : ℝ) (y ^ 2 / C), (1 / 2 : ℝ) ≤ f y t)
    (hupper : ∀ y ∈ Ioo (0 : ℝ) ε, normalizedBetaIntegral r (f y) ≤ 5 * y) : False := by
  have hr₁ : r < 1 := by linarith
  have hB := betaNormalizer_pos hr hr₁
  have hcoeff : 0 < 1 / (C ^ r * (2 * r * betaNormalizer r)) := by positivity
  have hsqrt := Real.sqrt_pos.2 hC
  refine small_y_rate_contradiction hrhalf hcoeff (lt_min hε hsqrt) ?_
  intro y hy
  have hyε : y ∈ Ioo (0 : ℝ) ε := ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩
  have hysqrt := hy.2.trans_le (min_le_right ε (Real.sqrt C))
  have hyC : y ^ 2 < C := by
    rw [← Real.sq_sqrt hC.le]
    exact (sq_lt_sq₀ hy.1.le hsqrt.le).2 hysqrt
  exact (normalized_beta_scaled_window_bound hr hr₁ hC hy.1 hyC
    (hf y hyε) (hf₀ y hyε) (hfhalf y hyε)).trans (hupper y hyε)

end

end BetaRate

end D5.S3.Analytic.ChammamHermiteIndex
