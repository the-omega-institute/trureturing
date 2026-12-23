/- GID: D5/S3/Combinatorics/Graph/DaillyReconstruction/PolynomialKernel
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/DaillyReconstruction/PolynomialKernel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.Polynomial.Div, mathlib/module/Mathlib.Algebra.Polynomial.Reverse, mathlib/module/Mathlib.Algebra.Ring.GeomSum, mathlib/module/Mathlib.Tactic.ComputeDegree, mathlib/module/Mathlib.Tactic.NormNum, mathlib/module/Mathlib.Tactic.Ring]
   utility: none
   digest: The branch incidence sum has trivial kernel on the bounded coordinates of the Dailly family. -/

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The integer polynomial kernel for the `1, 4, 20m + 7` arm lengths.
Three polynomial remainders restrict the short-arm coefficients to a line.
The bound on the third weight of the four-vertex arm forces all short-arm weights to vanish.
The reflected equation then forces every long-arm coefficient to vanish. -/

namespace D5.S3.Combinatorics.Graph.DaillyReconstruction

open Polynomial
open scoped BigOperators

noncomputable section

private def quadratic : ℤ[X] := X ^ 2 + 1
private def H : ℤ[X] := 1 + X + X ^ 2 + X ^ 3 + X ^ 4
private def square : ℤ[X] := (X + 1) ^ 2
private def divisor : ℤ[X] := (1 + X) * (1 - X ^ 4) * (1 - X ^ 5)
private def T : ℤ[X] := X ^ 5 - X - 1

/-- The weights on the arms of lengths one and four, in order from the center. -/
structure ShortArms where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ

namespace ShortArms

variable (s : ShortArms)

private def B : ℤ[X] := C s.a * (X - X ^ 2)

private def branchFour : ℤ[X] :=
  C s.b * X + C s.c * X ^ 2 + C s.d * X ^ 3 + C s.e * X ^ 4 -
    C (s.b + s.c + s.d + s.e) * X ^ 5

private def branchFourReflect : ℤ[X] :=
  C s.b * X ^ 4 + C s.c * X ^ 3 + C s.d * X ^ 2 + C s.e * X -
    C (s.b + s.c + s.d + s.e)

private def U : ℤ[X] := (H - 1) * s.B - C s.a * (X - 1) + X * s.branchFour - s.branchFourReflect
private def V : ℤ[X] := H * s.B + (1 + X) * s.branchFour

private def uReflect : ℤ[X] :=
  C s.a * (X ^ 4 - 1) - X ^ 4 * s.B + s.branchFourReflect - X * s.branchFour

private def vReflect : ℤ[X] := C s.a * H * (X - 1) + (X + 1) * s.branchFourReflect

private def W : ℤ[X] := T * s.U - s.vReflect
private def Y : ℤ[X] := s.uReflect - T * s.V
private def R (N : ℕ) : ℤ[X] := s.W + X ^ N * s.Y

private def F (N : ℕ) : ℤ[X] := s.U - X ^ N * s.V

private theorem U_expansion :
    s.U = C (s.a + s.b + s.c + s.d + s.e) + C (-s.a - s.e) * X ^ 1 +
      C (s.a + s.b - s.d) * X ^ 2 + C (-s.b + s.d) * X ^ 4 +
      C s.e * X ^ 5 + C (-s.a - s.b - s.c - s.d - s.e) * X ^ 6 := by
  simp only [U, H, B, branchFour, branchFourReflect, map_add, map_sub, map_neg]
  ring

private theorem V_expansion :
    s.V = C (s.a + s.b) * X ^ 1 + C (s.b + s.c) * X ^ 2 + C (s.c + s.d) * X ^ 3 +
      C (s.d + s.e) * X ^ 4 + C (-s.b - s.c - s.d) * X ^ 5 +
      C (-s.a - s.b - s.c - s.d - s.e) * X ^ 6 := by
  simp only [V, H, B, branchFour, map_add, map_sub, map_neg]
  ring

private theorem reflect_U : s.U.reflect 6 = s.uReflect := by
  rw [s.U_expansion]
  simp only [reflect_add, reflect_C_mul_X_pow, reflect_C]
  norm_num [revAt_le, uReflect, B, branchFour, branchFourReflect,
    map_add, map_sub, map_neg]
  ring

private theorem reflect_V : s.V.reflect 6 = s.vReflect := by
  rw [s.V_expansion]
  simp only [reflect_add, reflect_C_mul_X_pow]
  norm_num [revAt_le, vReflect, H, branchFourReflect, map_add, map_sub, map_neg]
  ring

private theorem R_eq_eliminated (N : ℕ) :
    s.R N = T * s.F N + (s.F N).reflect (N + 6) := by
  have hU : s.U.natDegree ≤ 6 := by
    rw [s.U_expansion]
    compute_degree!
  have hV : s.V.natDegree ≤ 6 := by
    rw [s.V_expansion]
    compute_degree!
  have h₁ : s.U.reflect (N + 6) = X ^ N * s.uReflect := by
    simpa only [one_mul, reflect_one, s.reflect_U] using
      (reflect_mul (1 : ℤ[X]) s.U (F := N) (G := 6) (by simp) hU)
  have h₂ : (X ^ N * s.V).reflect (N + 6) = s.vReflect := by
    rw [reflect_mul ((X : ℤ[X]) ^ N) s.V (F := N) (G := 6) (by simp) hV,
      reflect_monomial, s.reflect_V]
    simp
  rw [R, F, reflect_sub, h₁, h₂, W, Y]
  ring

private theorem eval_Y_neg_one : s.Y.eval (-1) = 0 := by
  norm_num [Y, uReflect, T, V, H, B, branchFour, branchFourReflect]
  ring

private def remainderQuadratic : ℤ[X] := C (-4 * (s.c + s.d))

private def remainderH : ℤ[X] :=
  let h := -s.a + s.b + s.c - 2 * s.e
  C h * (1 + C 2 * X) + C (2 * s.a + 3 * s.b + 3 * s.c - s.e) * X ^ 2 -
    C (4 * s.a + s.b + s.c + 3 * s.e) * X ^ 3

private def remainderSquare : ℤ[X] := C (-8 * (2 * s.b + s.c + s.d + 2 * s.e)) * (X + 1)

end ShortArms

private theorem monic_quadratic : quadratic.Monic := by
  unfold quadratic
  monicity!

private theorem monic_H : H.Monic := by
  unfold H
  monicity!

private theorem monic_square : square.Monic := by
  unfold square
  monicity!

private theorem degree_quadratic : quadratic.degree = 2 := by
  unfold quadratic
  compute_degree!

private theorem degree_H : H.degree = 4 := by
  unfold H
  compute_degree!

private theorem degree_square : square.degree = 2 := by
  unfold square
  compute_degree!

private theorem remainder_of_dvd_sub {p q r : ℤ[X]}
    (hq : q.Monic) (hr : r.degree < q.degree) (h : q ∣ p - r) :
    p %ₘ q = r :=
  (modByMonic_eq_of_dvd_sub hq h).trans ((modByMonic_eq_self_iff hq).2 hr)

private theorem X_pow_sub_X_pow_dvd {q : ℤ[X]} {k : ℕ} (h : q ∣ (X : ℤ[X]) ^ k - 1)
    (t r : ℕ) : q ∣ (X : ℤ[X]) ^ (k * t + r) - X ^ r := by
  rw [pow_add, pow_mul]
  have hd := dvd_mul_of_dvd_left (h.trans (sub_one_dvd_pow_sub_one _ t)) ((X : ℤ[X]) ^ r)
  simpa only [sub_mul, one_mul] using hd

private theorem quadratic_dvd_period : quadratic ∣ (X : ℤ[X]) ^ 4 - 1 := by
  refine ⟨X ^ 2 - 1, ?_⟩
  unfold quadratic
  ring

private theorem H_dvd_period : H ∣ (X : ℤ[X]) ^ 5 - 1 := by
  refine ⟨X - 1, ?_⟩
  unfold H
  ring

private theorem X_add_one_dvd_of_eval_neg_one {p : ℤ[X]} (hp : p.eval (-1) = 0) :
    (X + 1 : ℤ[X]) ∣ p := by
  simpa using (dvd_iff_isRoot (a := (-1 : ℤ))).2 (show IsRoot p (-1) from hp)

private theorem X_add_one_dvd_even_pow_sub_one {N : ℕ} (hN : Even N) :
    (X + 1 : ℤ[X]) ∣ (X : ℤ[X]) ^ N - 1 := by
  apply X_add_one_dvd_of_eval_neg_one
  simp [hN.neg_one_pow]

private theorem square_reduction_of_even {W Y : ℤ[X]} {N K : ℕ}
    (hy : Y.eval (-1) = 0) (hN : Even N) (hK : Even K) :
    (W + (X : ℤ[X]) ^ N * Y) %ₘ square = (W + X ^ K * Y) %ₘ square := by
  apply modByMonic_eq_of_dvd_sub monic_square
  have h : (X + 1 : ℤ[X]) ∣ ((X : ℤ[X]) ^ N - 1) - (X ^ K - 1) :=
    dvd_sub (X_add_one_dvd_even_pow_sub_one hN) (X_add_one_dvd_even_pow_sub_one hK)
  have h' := mul_dvd_mul h (X_add_one_dvd_of_eval_neg_one hy)
  rw [square, pow_two]
  convert h' using 1
  ring

namespace ShortArms

variable (s : ShortArms)

private theorem mod_quadratic (m : ℕ) : s.R (20 * m + 8) %ₘ quadratic = s.remainderQuadratic := by
  have hp : quadratic ∣ (X : ℤ[X]) ^ (20 * m + 8) - 1 := by
    simpa only [show 4 * (5 * m + 2) + 0 = 20 * m + 8 by omega, pow_zero] using
      X_pow_sub_X_pow_dvd quadratic_dvd_period (5 * m + 2) 0
  have heq : s.R (20 * m + 8) %ₘ quadratic = (s.W + s.Y) %ₘ quadratic := by
    apply modByMonic_eq_of_dvd_sub monic_quadratic
    convert dvd_mul_of_dvd_left hp s.Y using 1
    unfold R
    ring
  rw [heq]
  apply remainder_of_dvd_sub monic_quadratic
  · rw [degree_quadratic]
    unfold remainderQuadratic
    compute_degree!
  refine ⟨C (-s.a - s.b + 3 * s.c + 3 * s.d - s.e) +
    C (s.a + s.b + s.e) * X + C (2 * s.a + s.b - 2 * s.c - 2 * s.d + s.e) * X ^ 2 +
    C (-2 * s.a - s.b + s.c + s.d - s.e) * X ^ 3 + C (-s.a + 2 * s.c + 2 * s.d) * X ^ 4 +
    C (s.a + s.b - s.c - s.d + s.e) * X ^ 5 +
    C (-s.b - 2 * s.c - 2 * s.d - s.e) * X ^ 6 + C (-s.b - s.e) * X ^ 7 +
    C (s.b + s.c + s.d + s.e) * X ^ 8, ?_⟩
  simp only [W, Y, T, U, V, uReflect, vReflect, B, branchFour, branchFourReflect, H,
    remainderQuadratic, quadratic, map_add, map_sub, map_neg, map_mul, map_ofNat]
  ring

private theorem mod_H (m : ℕ) : s.R (20 * m + 8) %ₘ H = s.remainderH := by
  have hp : H ∣ (X : ℤ[X]) ^ (20 * m + 8) - X ^ 3 := by
    simpa only [show 5 * (4 * m + 1) + 3 = 20 * m + 8 by omega] using
      X_pow_sub_X_pow_dvd H_dvd_period (4 * m + 1) 3
  have heq : s.R (20 * m + 8) %ₘ H = (s.W + X ^ 3 * s.Y) %ₘ H := by
    apply modByMonic_eq_of_dvd_sub monic_H
    convert dvd_mul_of_dvd_left hp s.Y using 1
    unfold R
    ring
  rw [heq]
  apply remainder_of_dvd_sub monic_H
  · rw [degree_H]
    change s.remainderH.degree < (↑(4 : ℕ) : WithBot ℕ)
    rw [degree_lt_iff_coeff_zero]
    intro i hi
    have h₀ : i ≠ 0 := by omega
    have h₁ : 1 ≠ i := by omega
    have h₂ : i ≠ 2 := by omega
    have h₃ : i ≠ 3 := by omega
    simp only [remainderH, coeff_add, coeff_sub, coeff_C_mul, coeff_X, coeff_X_pow,
      coeff_one, h₀, h₁, h₂, h₃, ite_false, mul_zero, add_zero, sub_zero]
  refine ⟨C (s.a - s.b - s.c + 2 * s.e) * (1 + X) +
    C (-4 * s.a - 2 * s.b - s.c - 3 * s.e) * X ^ 2 +
    C (4 * s.a + 3 * s.b + 2 * s.c - s.d + s.e) * X ^ 3 +
    C (-s.a + 2 * s.b - s.e) * X ^ 4 + C (s.a + 2 * s.c + 2 * s.d + s.e) * X ^ 5 +
    C (-s.b + s.d + s.e) * X ^ 6 + C (-s.a - s.b - 2 * s.c - s.d) * X ^ 7 +
    C (-s.b - s.c - 2 * s.d - s.e) * X ^ 8 +
    C (-s.a - s.e) * X ^ 9 + C (s.a + s.b + s.c + s.d + s.e) * X ^ 10, ?_⟩
  simp only [W, Y, T, U, V, uReflect, vReflect, B, branchFour, branchFourReflect, H,
    remainderH, map_add, map_sub, map_neg, map_mul, map_ofNat]
  ring

private theorem mod_square {N : ℕ} (hN : Even N) : s.R N %ₘ square = s.remainderSquare := by
  have heq : s.R N %ₘ square = (s.W + s.Y) %ₘ square := by
    simpa only [R, pow_zero, one_mul] using
      (square_reduction_of_even (W := s.W) s.eval_Y_neg_one hN (K := 0) ⟨0, rfl⟩)
  rw [heq]
  apply remainder_of_dvd_sub monic_square
  · rw [degree_square]
    unfold remainderSquare
    compute_degree!
  refine ⟨C (-s.a + 15 * s.b + 7 * s.c + 7 * s.d + 15 * s.e) +
    C (3 * s.a - 13 * s.b - 6 * s.c - 6 * s.d - 13 * s.e) * X +
    C (-4 * s.a + 11 * s.b + 6 * s.c + 6 * s.d + 11 * s.e) * X ^ 2 +
    C (4 * s.a - 9 * s.b - 5 * s.c - 5 * s.d - 9 * s.e) * X ^ 3 +
    C (-3 * s.a + 8 * s.b + 4 * s.c + 4 * s.d + 8 * s.e) * X ^ 4 +
    C (s.a - 7 * s.b - 3 * s.c - 3 * s.d - 7 * s.e) * X ^ 5 +
    C (5 * s.b + 2 * s.c + 2 * s.d + 5 * s.e) * X ^ 6 +
    C (-3 * s.b - 2 * s.c - 2 * s.d - 3 * s.e) * X ^ 7 +
    C (s.b + s.c + s.d + s.e) * X ^ 8, ?_⟩
  simp only [W, Y, T, U, V, uReflect, vReflect, B, branchFour, branchFourReflect, H,
    remainderSquare, square, map_add, map_sub, map_neg, map_mul, map_ofNat]
  ring

private theorem line_of_zero_remainders (h₂ : s.remainderQuadratic = 0) (h₅ : s.remainderH = 0)
    (hsq : s.remainderSquare = 0) :
    s.a = -s.e ∧ s.b = -s.e ∧ s.c = 2 * s.e ∧ s.d = -2 * s.e := by
  have hcd : -4 * (s.c + s.d) = 0 := by
    simpa [remainderQuadratic] using congrArg (coeff · 0) h₂
  have hh₀ : -s.a + s.b + s.c - 2 * s.e = 0 := by
    simpa [remainderH, coeff_add, coeff_sub] using congrArg (coeff · 0) h₅
  have hh₂ : 2 * s.a + 3 * s.b + 3 * s.c - s.e = 0 := by
    have hc := congrArg (coeff · 2) h₅
    simp only [remainderH, coeff_add, coeff_sub, coeff_C_mul, coeff_X, coeff_X_pow,
      coeff_one, coeff_zero] at hc
    norm_num at hc
    exact hc
  have hbcde : -8 * (2 * s.b + s.c + s.d + 2 * s.e) = 0 := by
    simpa [remainderSquare, coeff_add] using congrArg (coeff · 0) hsq
  omega

private theorem line_of_divisor_dvd (m : ℕ) (h : divisor ∣ s.R (20 * m + 8)) :
    s.a = -s.e ∧ s.b = -s.e ∧ s.c = 2 * s.e ∧ s.d = -2 * s.e := by
  have h₂ : quadratic ∣ divisor := by
    refine ⟨(1 + X) * (1 - X ^ 2) * (1 - X ^ 5), ?_⟩
    unfold quadratic divisor
    ring
  have hh : H ∣ divisor := by
    refine ⟨(1 + X) * (1 - X ^ 4) * (1 - X), ?_⟩
    unfold H divisor
    ring
  have hs : square ∣ divisor := by
    refine ⟨(1 - X + X ^ 2 - X ^ 3) * (1 - X ^ 5), ?_⟩
    unfold square divisor
    ring
  have hN : Even (20 * m + 8) := ⟨10 * m + 4, by omega⟩
  exact s.line_of_zero_remainders
    ((s.mod_quadratic m).symm.trans ((modByMonic_eq_zero_iff_dvd monic_quadratic).2 (h₂.trans h)))
    ((s.mod_H m).symm.trans ((modByMonic_eq_zero_iff_dvd monic_H).2 (hh.trans h)))
    ((s.mod_square hN).symm.trans ((modByMonic_eq_zero_iff_dvd monic_square).2 (hs.trans h)))

private theorem zero_of_divisor_dvd (m : ℕ) (h : divisor ∣ s.R (20 * m + 8))
    (hd : -1 ≤ s.d ∧ s.d ≤ 1) :
    s.a = 0 ∧ s.b = 0 ∧ s.c = 0 ∧ s.d = 0 ∧ s.e = 0 := by
  obtain ⟨ha, hb, hc, hde⟩ := s.line_of_divisor_dvd m h
  omega

end ShortArms

private def A : ℤ[X] := X - X ^ 5 - X ^ 6

/-- The kernel equation with (X^N J(1/X)) written as a degree-(N) reflection. -/
private def KernelEquation (s : ShortArms) (N : ℕ) (J : ℤ[X]) : Prop :=
  A * J - J.reflect N = -s.F N

private theorem natDegree_A_le : A.natDegree ≤ 6 := by
  unfold A
  compute_degree!

private theorem reflect_A : A.reflect 6 = T := by
  unfold A T
  have hX : (X : ℤ[X]).reflect 6 = X ^ 5 := by
    simpa only [pow_one, revAt_le (by decide : 1 ≤ 6)] using
      (reflect_monomial 6 1 (R := ℤ))
  norm_num [reflect_sub, hX, reflect_monomial, revAt_le]

private theorem X_pow_six_sub_A_mul_T :
    (X : ℤ[X]) ^ 6 - A * T = X * divisor := by
  unfold A T divisor
  ring

private theorem eliminated_identity (s : ShortArms) {N : ℕ} {J : ℤ[X]}
    (hJ : J.natDegree ≤ N) (hk : KernelEquation s N J) :
    s.R N = divisor * (X * J) := by
  have hJR : (J.reflect N).natDegree ≤ N := natDegree_reflect_le.trans (max_le le_rfl hJ)
  have hshift : (J.reflect N).reflect (N + 6) = X ^ 6 * J := by
    simpa only [one_mul, reflect_one, reflect_reflect, Nat.add_comm] using
      (reflect_mul (1 : ℤ[X]) (J.reflect N) (F := 6) (G := N) (by simp) hJR)
  have href : T * J.reflect N - X ^ 6 * J = -(s.F N).reflect (N + 6) := by
    have h := congrArg (fun p : ℤ[X] => p.reflect (N + 6)) hk
    change (A * J - J.reflect N).reflect (N + 6) =
      (-s.F N).reflect (N + 6) at h
    rw [reflect_sub, reflect_neg, hshift, Nat.add_comm N 6,
      reflect_mul A J natDegree_A_le hJ, reflect_A] at h
    rwa [Nat.add_comm 6 N] at h
  have hk' : A * J - J.reflect N = -s.F N := hk
  calc
    s.R N = T * s.F N + (s.F N).reflect (N + 6) := s.R_eq_eliminated N
    _ = (X ^ 6 - A * T) * J := by
      have hF : s.F N = -(A * J - J.reflect N) := by
        simpa only [neg_neg] using (congrArg Neg.neg hk').symm
      have hFrev : (s.F N).reflect (N + 6) = -(T * J.reflect N - X ^ 6 * J) := by
        simpa only [neg_neg] using (congrArg Neg.neg href).symm
      rw [hFrev, hF]
      ring
    _ = divisor * (X * J) := by
      rw [X_pow_six_sub_A_mul_T, mul_comm X divisor, mul_assoc]

private theorem divisor_dvd_of_kernel (s : ShortArms) {N : ℕ} {J : ℤ[X]}
    (hJ : J.natDegree ≤ N) (hk : KernelEquation s N J) :
    divisor ∣ s.R N :=
  ⟨X * J, eliminated_identity s hJ hk⟩

private theorem longArm_zero_of_short_zero (s : ShortArms) {N : ℕ} {J : ℤ[X]}
    (hJ : J.natDegree ≤ N) (hk : KernelEquation s N J)
    (ha : s.a = 0) (hb : s.b = 0) (hc : s.c = 0) (hd : s.d = 0) (he : s.e = 0) :
    J = 0 := by
  have hR : s.R N = 0 := by
    simp [ShortArms.R, ShortArms.W, ShortArms.Y, ShortArms.U, ShortArms.V,
      ShortArms.uReflect, ShortArms.vReflect, ShortArms.B, ShortArms.branchFour,
      ShortArms.branchFourReflect, ha, hb, hc, hd, he]
  have hDivisor : divisor ≠ 0 := by
    intro h
    have h₀ := congrArg (fun p : ℤ[X] => p.eval 0) h
    norm_num [divisor] at h₀
  have hprod : divisor * (X * J) = 0 := (eliminated_identity s hJ hk).symm.trans hR
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hDivisor)).resolve_left X_ne_zero

private theorem kernel_zero (s : ShortArms) (m : ℕ) {J : ℤ[X]}
    (hJ : J.natDegree ≤ 20 * m + 8) (hk : KernelEquation s (20 * m + 8) J)
    (hd : -1 ≤ s.d ∧ s.d ≤ 1) :
    s.a = 0 ∧ s.b = 0 ∧ s.c = 0 ∧ s.d = 0 ∧ s.e = 0 ∧ J = 0 := by
  obtain ⟨ha, hb, hc, hd₀, he⟩ := s.zero_of_divisor_dvd m (divisor_dvd_of_kernel s hJ hk) hd
  exact ⟨ha, hb, hc, hd₀, he, longArm_zero_of_short_zero s hJ hk ha hb hc hd₀ he⟩

/-- The coordinates are indexed from zero, so vertex (i) is at distance (i+1). -/
private def longArm {L : ℕ} (v : Fin L → ℤ) : ℤ[X] :=
  ∑ i : Fin L, C (v i) * (X ^ (i.val + 1) - X ^ (L + 1))

private theorem natDegree_longArm_le {L : ℕ} (v : Fin L → ℤ) :
    (longArm v).natDegree ≤ L + 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  simp only [longArm, finsetSum_coeff, coeff_sub, coeff_C_mul, coeff_X_pow,
    show ∀ i : Fin L, n ≠ i.val + 1 by intro i; have := i.isLt; omega,
    show n ≠ L + 1 by omega, ite_false, sub_zero, mul_zero, Finset.sum_const_zero]

private theorem coeff_longArm {L : ℕ} (v : Fin L → ℤ) (i : Fin L) :
    (longArm v).coeff (i.val + 1) = v i := by
  simp only [longArm, finsetSum_coeff, coeff_C_mul, coeff_sub, coeff_X_pow,
    show i.val + 1 ≠ L + 1 by have := i.isLt; omega, ite_false, sub_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : i.val + 1 ≠ j.val + 1 := by
      intro h
      apply hji
      exact Fin.ext (by omega)
    simp only [hne, ite_false, mul_zero]
  · simp

private theorem kernel_coordinates_zero (s : ShortArms) (m : ℕ) (v : Fin (20 * m + 7) → ℤ)
    (hk : KernelEquation s (20 * m + 8) (longArm v))
    (hd : -1 ≤ s.d ∧ s.d ≤ 1) :
    s.a = 0 ∧ s.b = 0 ∧ s.c = 0 ∧ s.d = 0 ∧ s.e = 0 ∧ ∀ i, v i = 0 := by
  obtain ⟨ha, hb, hc, hd₀, he, hv⟩ := kernel_zero s m (natDegree_longArm_le v) hk hd
  refine ⟨ha, hb, hc, hd₀, he, fun i => ?_⟩
  rw [← coeff_longArm v i, hv, coeff_zero]

/-- The first `n` powers of `X`, starting with power zero. -/
def geom (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range n, X ^ k

/-- Sum of the branch coordinates against their incidence polynomials.
The product of the geometric sums for the other two branches is `others`. -/
def branchIncidence {L : ℕ} (v : Fin L → ℤ) (others : ℤ[X]) : ℤ[X] :=
  ∑ i : Fin L, C (v i) *
    (geom (i.val + 1) * geom (L - i.val) + X ^ (i.val + 1) * geom (L - i.val) * others)

private theorem longArm_reflect {L : ℕ} (v : Fin L → ℤ) :
    (longArm v).reflect (L + 1) =
      ∑ i : Fin L, C (v i) * (X ^ (L - i.val) - 1) := by
  have hterm (i : Fin L) :
      (C (v i) * (X ^ (i.val + 1) - X ^ (L + 1))).reflect (L + 1) =
        C (v i) * (X ^ (L - i.val) - 1) := by
    have hi : i.val + 1 ≤ L + 1 := by have := i.isLt; omega
    rw [reflect_C_mul, reflect_sub, reflect_monomial, reflect_monomial,
      revAt_le hi, revAt_le le_rfl, Nat.add_sub_add_right, Nat.sub_self, pow_zero]
  unfold longArm
  induction (Finset.univ : Finset (Fin L)) using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, reflect_add, hterm, ih]

private theorem geom_mul_one_sub (n : ℕ) :
    geom n * (1 - X) = 1 - X ^ n :=
  geom_sum_mul_neg X n

private theorem clear_branchIncidence {L : ℕ} (v : Fin L → ℤ) (others : ℤ[X]) :
    (1 - X) ^ 2 * branchIncidence v others =
      ((1 - X) * others - 1) * longArm v - (longArm v).reflect (L + 1) := by
  rw [longArm_reflect]
  unfold branchIncidence longArm
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hpow : (X : ℤ[X]) ^ (i.val + 1) * X ^ (L - i.val) = X ^ (L + 1) := by
    rw [← pow_add]
    congr 1
    have := i.isLt
    omega
  calc
    _ = C (v i) * ((geom (i.val + 1) * (1 - X)) * (geom (L - i.val) * (1 - X)) +
        (1 - X) * others * X ^ (i.val + 1) * (geom (L - i.val) * (1 - X))) := by ring
    _ = _ := by
      rw [geom_mul_one_sub, geom_mul_one_sub, ← hpow]
      ring

private def oneCoords (s : ShortArms) : Fin 1 → ℤ := fun _ => s.a

private def fourCoords (s : ShortArms) : Fin 4 → ℤ :=
  Fin.cases s.b (Fin.cases s.c (Fin.cases s.d (fun _ => s.e)))

private theorem oneArm (s : ShortArms) : longArm (oneCoords s) = s.B := by
  simp [longArm, oneCoords, ShortArms.B]

private theorem oneArm_reflect (s : ShortArms) :
    s.B.reflect 2 = C s.a * (X - 1) := by
  rw [← oneArm, longArm_reflect]
  simp [oneCoords]

private theorem fourArm (s : ShortArms) : longArm (fourCoords s) = s.branchFour := by
  norm_num [longArm, fourCoords, ShortArms.branchFour, Fin.sum_univ_succ, Fin.cases,
    map_add]
  ring

private theorem fourArm_reflect (s : ShortArms) :
    s.branchFour.reflect 5 = s.branchFourReflect := by
  rw [← fourArm, longArm_reflect]
  norm_num [fourCoords, ShortArms.branchFourReflect, Fin.sum_univ_succ, Fin.cases,
    map_add]
  ring

/-- The incidence sum over the three branches when the center coordinate is zero. -/
def incidenceSum (s : ShortArms) {L : ℕ} (v : Fin L → ℤ) : ℤ[X] :=
  branchIncidence (oneCoords s) (geom 5 * geom (L + 1)) +
    branchIncidence (fourCoords s) (geom 2 * geom (L + 1)) +
    branchIncidence v (geom 2 * geom 5)

private theorem cleared_incidenceSum (s : ShortArms) {L : ℕ} (v : Fin L → ℤ) :
    (1 - X) ^ 2 * incidenceSum s v =
      A * longArm v - (longArm v).reflect (L + 1) + s.F (L + 1) := by
  have h₂ : geom 2 = 1 + X := by
    norm_num [geom, Finset.sum_range_succ]
  have h₅ : geom 5 = H := by
    norm_num [geom, H, Finset.sum_range_succ]
  have hOne : (1 - X) * (geom 5 * geom (L + 1)) = H * (1 - X ^ (L + 1)) := by
    rw [mul_left_comm (1 - X), mul_comm (1 - X) (geom (L + 1)), geom_mul_one_sub, h₅]
  have hFour : (1 - X) * (geom 2 * geom (L + 1)) = (1 + X) * (1 - X ^ (L + 1)) := by
    rw [mul_left_comm (1 - X), mul_comm (1 - X) (geom (L + 1)), geom_mul_one_sub, h₂]
  have hLong : (1 - X) * (geom 2 * geom 5) - 1 = A := by
    rw [h₂, h₅]
    unfold H A
    ring
  simp only [incidenceSum, mul_add, clear_branchIncidence, hOne, hFour, hLong,
    oneArm, fourArm, ShortArms.F, ShortArms.U, ShortArms.V]
  rw [oneArm_reflect, fourArm_reflect]
  ring

private theorem kernel_of_incidenceSum_zero (s : ShortArms) {L : ℕ} {v : Fin L → ℤ}
    (h : incidenceSum s v = 0) : KernelEquation s (L + 1) (longArm v) := by
  have hc := cleared_incidenceSum s v
  rw [h, mul_zero, eq_comm, add_eq_zero_iff_eq_neg] at hc
  exact hc

/-- A zero branch incidence sum forces every weight to vanish if the third weight
on the length-four arm lies between `-1` and `1`. -/
theorem incidence_coordinates_zero (s : ShortArms) (m : ℕ) (v : Fin (20 * m + 7) → ℤ)
    (h : incidenceSum s v = 0) (hd : -1 ≤ s.d ∧ s.d ≤ 1) :
    s.a = 0 ∧ s.b = 0 ∧ s.c = 0 ∧ s.d = 0 ∧ s.e = 0 ∧ ∀ i, v i = 0 :=
  kernel_coordinates_zero s m v (kernel_of_incidenceSum_zero s h) hd

end

end D5.S3.Combinatorics.Graph.DaillyReconstruction
