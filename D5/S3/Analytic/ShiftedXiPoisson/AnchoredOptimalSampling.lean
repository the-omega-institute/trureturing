/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredOptimalSampling
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredOptimalSampling
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Lagrange]
   utility: none
   digest: Minimize the leading maximum-norm amplification of shrinking anchored Nyman samples. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Inductions

/-! The Chebyshev extrema determine the optimal ratios for shrinking anchored samples. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredOptimalSampling

open Polynomial Finset Set Real Polynomial.Chebyshev
open AnchoredSamplingStability
open AnchoredMultiplicitySamples (moment moment_pos)
open scoped Matrix.Norms.Operator

private theorem anchored_coefficient {n : ℕ} {z : Fin (n+1) → ℝ} (hinj : Function.Injective z)
    (hz : ∀ i, z i ≠ 0) {p : ℝ[X]} (hp : p.natDegree ≤ n+2)
    (hlinear : p.coeff 1 = 0) :
    p.coeff (n+2) = ∑ i, (p.eval (z i) - p.eval 0) /
      ((z i)^2 * ∏ j ∈ univ.erase i, (z i - z j)) := by
  let q := p.divX.divX
  have hqdegree : q.degree < #((univ : Finset (Fin (n+1)))) := by
    apply lt_of_le_of_lt degree_le_natDegree
    have hn : q.natDegree ≤ n := by
      dsimp [q]
      rw [natDegree_divX_eq_natDegree_tsub_one, natDegree_divX_eq_natDegree_tsub_one]
      omega
    simp only [card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    exact_mod_cast (show q.natDegree < n+1 by omega)
  have hpq : X ^ 2 * q + C (p.coeff 0) = p := by
    have hfirst := X_mul_divX_add p
    have hsecond : X * q = p.divX := by
      simpa [q, hlinear] using X_mul_divX_add p.divX
    rw [pow_two, mul_assoc, hsecond]
    exact hfirst
  have hqeval (x : ℝ) (hx : x ≠ 0) :
      q.eval x = (p.eval x - p.eval 0) / x^2 := by
    have heval := congrArg (eval x) hpq
    rw [eval_add, eval_mul, eval_pow, eval_X, eval_C, coeff_zero_eq_eval_zero] at heval
    apply (eq_div_iff (pow_ne_zero _ hx)).2
    nlinarith only [heval]
  have hcoef := Lagrange.coeff_eq_sum
    (s := (univ : Finset (Fin (n+1)))) (v := z) hinj.injOn hqdegree
  rw [card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hcoef
  change p.coeff (n+2) = _
  have heq : q.coeff n = p.coeff (n+2) := by simp [q, Nat.add_assoc]
  rw [← heq, hcoef]
  apply sum_congr rfl
  intro i hi
  rw [hqeval _ (hz i), div_div]

private def anchorBase (n : ℕ) : ℝ :=
  cos ((n+1 : ℕ) * π / (n+2 : ℕ))

private def extremalPolynomial (n : ℕ) : ℝ[X] :=
  let A := anchorBase n
  (T ℝ (n+2 : ℕ)).comp (C A + C (1-A) * X)

private theorem extremalPolynomial_properties (n : ℕ) :
    (extremalPolynomial n).natDegree = n+2 ∧
      (extremalPolynomial n).coeff 1 = 0 ∧
      (∀ x ∈ Icc (0:ℝ) 1, |(extremalPolynomial n).eval x| ≤ 1) ∧
      (extremalPolynomial n).coeff (n+2) =
        2^(n+1) * (1 - anchorBase n)^(n+2) := by
  let A : ℝ := cos ((n+1 : ℕ) * π / (n+2 : ℕ))
  let P : ℝ[X] := T ℝ (n+2 : ℕ)
  let Q : ℝ[X] := C A + C (1-A) * X
  have hpos : 0 < ((n+1 : ℕ) : ℝ) * π / (n+2 : ℕ) := by positivity
  have hpi : ((n+1 : ℕ) : ℝ) * π / (n+2 : ℕ) ≤ π := by
    apply (div_le_iff₀ (by positivity)).2
    push_cast
    nlinarith [Real.pi_pos]
  have hlt : A < 1 := by
    dsimp [A]
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_nonneg⟩ ⟨hpos.le, hpi⟩ hpos
  have hnz : 1-A ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hQ : Q.natDegree = 1 := by
    dsimp [Q]
    rw [add_comm, natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_C_mul_X _ hnz
    · rw [natDegree_C, natDegree_C_mul_X _ hnz]
      decide
  have hP : P.natDegree = n+2 := by simp only [P, natDegree_T, Int.natAbs_natCast]
  have hdeg : (P.comp Q).natDegree = n+2 := by rw [natDegree_comp, hP, hQ, mul_one]
  have hA : deriv (fun x => P.eval x) A = 0 := by
    apply IsLocalExtr.deriv_eq_zero
    dsimp [P,A]
    exact isLocalExtr_T_real (n := n+2) (k := n+1) (by omega) (by omega) (by omega)
  have hd0 : (P.comp Q).coeff 1 = 0 := by
    rw [← show (P.comp Q).derivative.eval 0 = (P.comp Q).coeff 1 by
      simp [← coeff_zero_eq_eval_zero, coeff_derivative]]
    rw [derivative_comp, eval_mul, eval_comp]
    have hq0 : Q.eval 0 = A := by simp [Q]
    rw [hq0, ← P.deriv, hA, mul_zero]
  change (P.comp Q).natDegree = n+2 ∧ (P.comp Q).coeff 1 = 0 ∧
    (∀ x ∈ Icc (0:ℝ) 1, |(P.comp Q).eval x| ≤ 1) ∧
    (P.comp Q).coeff (n+2) = 2^(n+1) * (1-A)^(n+2)
  refine ⟨hdeg, hd0, ?_, ?_⟩
  · intro x hx
    rw [eval_comp]
    apply abs_eval_T_real_le_one
    have h₁ : -1 ≤ A := Real.neg_one_le_cos _
    rw [abs_le]
    have hx₀ : 0 ≤ (1-A) * x := mul_nonneg (sub_nonneg.mpr hlt.le) hx.1
    have hx₁ : (1-A) * x ≤ (1-A) := by
      simpa using mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr hlt.le)
    simpa [Q] using And.intro (show -1 ≤ A + (1-A) * x by linarith)
       (show A + (1-A) * x ≤ 1 by linarith)
  · have hqc : Q.leadingCoeff = 1-A := by
      rw [leadingCoeff, hQ]
      simp [Q]
    calc
      (P.comp Q).coeff (n+2) = (P.comp Q).leadingCoeff := by rw [leadingCoeff, hdeg]
      _ = 2^(n+1) * (1-A)^(n+2) := by
        rw [leadingCoeff_comp (by simp [hQ]), hP, hqc]
        simp only [P, leadingCoeff_T, Int.natAbs_natCast]
        rw [show n+2-1 = n+1 by omega]

private theorem coefficient_le_readout_norm {n : ℕ} {z : Fin (n+1) → ℝ}
    (hinj : Function.Injective z) (hz : ∀ i, z i ∈ Ioc (0:ℝ) 1)
    {p : ℝ[X]} (hp : p.natDegree ≤ n+2) (hlinear : p.coeff 1 = 0)
    (hbound : ∀ x ∈ Icc (0:ℝ) 1, |p.eval x| ≤ 1) :
    let b := fun i => ((z i)^2 * ∏ j ∈ univ.erase i, (z i - z j))⁻¹
    p.coeff (n+2) ≤ |∑ i, b i| + ∑ i, |b i| ∧
      (p.coeff (n+2) = |∑ i, b i| + ∑ i, |b i| → ∀ i, |p.eval (z i)| = 1) := by
  dsimp only
  let b : Fin (n+1) → ℝ := fun i => ((z i)^2 * ∏ j ∈ univ.erase i, (z i - z j))⁻¹
  have hb0 (i : Fin (n+1)) : b i ≠ 0 := by
    dsimp [b]
    apply inv_ne_zero
    apply mul_ne_zero (pow_ne_zero _ (hz i).1.ne')
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hj) (hinj h.symm))
  have hcoef : p.coeff (n+2) =
      (∑ i, p.eval (z i) * b i) - p.eval 0 * ∑ i, b i := by
    rw [anchored_coefficient hinj (fun i => (hz i).1.ne') hp hlinear]
    simp only [b, div_eq_mul_inv, sub_mul, sum_sub_distrib, mul_sum]
  have ht (i : Fin (n+1)) : p.eval (z i) * b i ≤ |b i| := by
    calc
      _ ≤ |p.eval (z i) * b i| := le_abs_self _
      _ = |p.eval (z i)| * |b i| := abs_mul _ _
      _ ≤ |b i| := by
        simpa using mul_le_mul_of_nonneg_right
          (hbound _ ⟨(hz i).1.le, (hz i).2⟩) (abs_nonneg _)
  have hanchor : -(p.eval 0 * ∑ i, b i) ≤ |∑ i, b i| := by
    calc
      _ ≤ |-(p.eval 0 * ∑ i, b i)| := le_abs_self _
      _ = |p.eval 0| * |∑ i, b i| := by rw [abs_neg, abs_mul]
      _ ≤ |∑ i, b i| := by
        simpa using mul_le_mul_of_nonneg_right (hbound _ ⟨by norm_num, by norm_num⟩)
          (abs_nonneg _)
  have hsum : (∑ i, p.eval (z i) * b i) ≤ ∑ i, |b i| :=
    sum_le_sum (fun i _ => ht i)
  constructor
  · rw [hcoef]
    linarith
  · intro heq
    change p.coeff (n+2) = |∑ i, b i| + ∑ i, |b i| at heq
    rw [hcoef] at heq
    have hsum_eq : (∑ i, p.eval (z i) * b i) = ∑ i, |b i| := by linarith
    intro i
    have heqi : p.eval (z i) * b i = |b i| :=
      (sum_eq_sum_iff_of_le (fun i _ => ht i)).mp hsum_eq i (mem_univ _)
    have h₁ := congrArg abs heqi
    rw [abs_mul, abs_abs] at h₁
    exact (mul_left_inj' (abs_pos.mpr (hb0 i)).ne').mp (by simpa using h₁)

private theorem node_weight_sign {n : ℕ} {z : Fin (n+1) → ℝ}
    (hanti : StrictAnti z) (i : Fin (n+1)) :
    let b := ((z i)^2 * ∏ j ∈ univ.erase i, (z i - z j))⁻¹
    (-1 : ℝ) ^ i.val * b = |b| := by
  dsimp only
  let d : ℝ := (z i)^2 * ∏ j ∈ univ.erase i, (z i - z j)
  change (-1 : ℝ) ^ i.val * d⁻¹ = |d⁻¹|
  have hcount : (univ.erase i).filter (fun j => j < i) = Finset.Iio i := by
    ext j
    simp only [mem_filter, mem_erase, Finset.mem_Iio]
    exact ⟨And.right, fun h => ⟨⟨h.ne, mem_univ _⟩, h⟩⟩
  have hsign : (∏ j ∈ univ.erase i, if j < i then (-1 : ℝ) else 1) = (-1)^i.val := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hcount, Fin.card_Iio]
  have hp : ∏ j ∈ univ.erase i, (z i - z j) =
      (-1 : ℝ)^i.val * |∏ j ∈ univ.erase i, (z i - z j)| := by
    rw [Finset.abs_prod, ← hsign, ← prod_mul_distrib]
    apply prod_congr rfl
    intro j hj
    have hne : j ≠ i := ne_of_mem_erase hj
    by_cases h : j < i
    · simp [h, abs_of_neg (sub_neg.mpr (hanti h))]
    · have hij : i < j := lt_of_le_of_ne (le_of_not_gt h) hne.symm
      simp [h, abs_of_pos (sub_pos.mpr (hanti hij))]
  have hd : d = (-1 : ℝ)^i.val * |d| := by
    dsimp [d]
    rw [abs_mul, abs_of_nonneg (sq_nonneg (z i))]
    nth_rewrite 1 [hp]
    ring
  have hs : (-1 : ℝ)^i.val ≠ 0 := pow_ne_zero _ (by norm_num)
  calc
    (-1 : ℝ)^i.val * d⁻¹ = (-1 : ℝ)^i.val * (((-1 : ℝ)^i.val) * |d|)⁻¹ := by rw [← hd]
    _ = |d|⁻¹ := by rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
    _ = |d⁻¹| := (abs_inv _).symm

private theorem anchor_weight_sign {n : ℕ} {z : Fin (n+1) → ℝ}
    (hinj : Function.Injective z) (hz : ∀ i, 0 < z i) :
    let b := fun i => ((z i)^2 * ∏ j ∈ univ.erase i, (z i - z j))⁻¹
    (-((-1 : ℝ)^(n+1)) * (∑ i, b i) = |∑ i, b i|) := by
  dsimp only
  let b : Fin (n+1) → ℝ := fun i => ((z i)^2 * ∏ j ∈ univ.erase i, (z i - z j))⁻¹
  let Q : ℝ[X] := ∏ i, (C (z i) - X)
  let A : ℝ := Q.eval 0
  let D : ℝ := Q.derivative.eval 0
  let R : ℝ[X] := Q * (C A + C (-D) * X)
  have hA : 0 < A := by
    dsimp [A,Q]
    rw [eval_prod]
    simp only [eval_sub, eval_C, eval_X, sub_zero]
    exact Finset.prod_pos fun i _ => hz i
  have hD : D < 0 := by
    dsimp [D,Q]
    rw [derivative_prod_finset, eval_finsetSum]
    apply Finset.sum_neg
    · intro i hi
      simp only [derivative_sub, derivative_C, derivative_X, zero_sub,
        eval_prod, eval_sub, eval_C, eval_X, sub_zero, eval_neg, mul_neg, mul_one,
        Left.neg_neg_iff]
      exact Finset.prod_pos fun j _ => hz j
    · exact Finset.univ_nonempty
  have hterm (i : Fin (n+1)) : (C (z i) - X : ℝ[X]) = -(X - C (z i)) := by ring
  have hQd : Q.natDegree = n+1 := by
    dsimp [Q]
    rw [Polynomial.natDegree_prod]
    · simp_rw [hterm, natDegree_neg, natDegree_X_sub_C]
      simp
    · intro i _
      rw [hterm, neg_ne_zero]
      exact X_sub_C_ne_zero (z i)
  have hQlead : Q.leadingCoeff = (-1 : ℝ) ^ (n+1) := by
    dsimp [Q]
    rw [Polynomial.leadingCoeff_prod]
    simp_rw [hterm, leadingCoeff_neg, leadingCoeff_X_sub_C]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let L : ℝ[X] := C A + C (-D) * X
  have hLd : L.natDegree = 1 := by
    dsimp [L]
    rw [natDegree_add_eq_right_of_natDegree_lt]
    · exact natDegree_C_mul_X _ (neg_ne_zero.mpr hD.ne)
    · rw [natDegree_C, natDegree_C_mul_X _ (neg_ne_zero.mpr hD.ne)]
      decide
  have hLlead : L.leadingCoeff = -D := by
    rw [leadingCoeff, hLd]
    simp [L]
  have hR' : R = Q * L := rfl
  have hRd : R.natDegree = n+2 := by
    rw [hR', natDegree_mul (by intro h; simp [h] at hQd)
      (by intro h; simp [h] at hLd), hQd, hLd]
  have hR0 : R.eval 0 = A^2 := by simp [R, A, pow_two]
  have hR1 : R.coeff 1 = 0 := by
    rw [← show R.derivative.eval 0 = R.coeff 1 by
      simp [← coeff_zero_eq_eval_zero, coeff_derivative]]
    simp only [R, derivative_mul, derivative_add, derivative_C, derivative_X, zero_add,
      eval_add, eval_mul, eval_C, eval_X, mul_zero, add_zero, mul_one]
    change D * A + A * -D = 0
    ring
  have hRzi (i : Fin (n+1)) : R.eval (z i) = 0 := by
    rw [hR', eval_mul]
    have hQzi : Q.eval (z i) = 0 := by
      dsimp [Q]
      rw [eval_prod]
      apply Finset.prod_eq_zero (i := i) (Finset.mem_univ i)
      simp
    rw [hQzi, zero_mul]
  have hRcoeff : R.coeff (n+2) = (-1 : ℝ)^(n+1) * (-D) := by
    rw [← hRd, ← leadingCoeff, hR', leadingCoeff_mul, hQlead, hLlead]
  have hread : R.coeff (n+2) = -(A^2) * (∑ i, b i) := by
    rw [anchored_coefficient hinj (fun i => (hz i).ne') hRd.le hR1]
    simp_rw [hRzi, hR0, zero_sub, div_eq_mul_inv, b, Finset.mul_sum]
  have hformula : -(∑ i, b i) = (-1 : ℝ)^(n+1) * ((-D) / A^2) := by
    rw [← mul_div_assoc]
    apply (eq_div_iff (pow_ne_zero _ hA.ne')).2
    calc
      -(∑ i, b i) * A^2 = R.coeff (n+2) := by rw [hread]; ring
      _ = (-1 : ℝ)^(n+1) * (-D) := hRcoeff
  have hnn : 0 ≤ (-D) / A^2 := div_nonneg (neg_nonneg.mpr hD.le) (sq_nonneg A)
  have hs : |(-1 : ℝ)^(n+1)| = 1 := by rw [abs_pow]; simp
  have hss : (-1 : ℝ)^(n+1) * (-1)^(n+1) = 1 := by
    rw [← pow_two, ← sq_abs, hs, one_pow]
  change -((-1 : ℝ)^(n+1)) * (∑ i, b i) = |∑ i, b i|
  rw [neg_mul, ← mul_neg, hformula, ← abs_neg (∑ i, b i), hformula,
    ← mul_assoc, hss, one_mul, abs_mul, hs, one_mul, abs_of_nonneg hnn]

private theorem angle_mem (n k : ℕ) (hk : k ≤ n+2) :
    ((k:ℝ)*π / (n+2:ℕ)) ∈ Icc (0:ℝ) π := by
  refine ⟨by positivity, ?_⟩
  apply (div_le_iff₀ (by positivity)).2
  push_cast
  have hkr : (k : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast hk
  simpa [mul_comm π] using mul_le_mul_of_nonneg_right hkr Real.pi_nonneg

private theorem angle_strictMono (n k l : ℕ) (hk : k < l) :
    (k:ℝ)*π / (n+2:ℕ) < (l:ℝ)*π / (n+2:ℕ) :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast hk) Real.pi_pos)
    (by positivity)

private theorem anchorBase_lt_one (n : ℕ) : anchorBase n < 1 := by
  rw [← Real.cos_zero, anchorBase]
  have hpos : 0 < ((n+1 : ℕ) : ℝ) * π / (n+2 : ℕ) := by positivity
  exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_nonneg⟩
    (angle_mem n (n+1) (by omega)) hpos

/-- The positive Chebyshev extrema after mapping the last interior extremum to zero. -/
def optimalDepth (n : ℕ) (i : Fin (n+1)) : ℝ :=
  (cos ((i.val:ℝ)*π / (n+2 : ℕ)) - anchorBase n) / (1 - anchorBase n)

private theorem optimalDepth_mem (n : ℕ) (i : Fin (n+1)) :
    optimalDepth n i ∈ Ioc (0:ℝ) 1 := by
  have hA := anchorBase_lt_one n
  have hpos : 0 < 1 - anchorBase n := sub_pos.mpr hA
  dsimp [optimalDepth]
  constructor
  · apply div_pos _ hpos
    apply sub_pos.mpr
    exact Real.strictAntiOn_cos (angle_mem n i.val (by omega))
      (angle_mem n (n+1) (by omega)) (angle_strictMono n i.val (n+1) i.isLt)
  · apply (div_le_iff₀ hpos).2
    simp only [one_mul]
    exact sub_le_sub_right (Real.cos_le_one _) _

private theorem optimalDepth_strictAnti (n : ℕ) : StrictAnti (optimalDepth n) := by
  intro i j hij
  dsimp [optimalDepth]
  apply div_lt_div_of_pos_right _ (sub_pos.mpr (anchorBase_lt_one n))
  apply sub_lt_sub_right
  exact Real.strictAntiOn_cos (angle_mem n i.val (by omega))
    (angle_mem n j.val (by omega)) (angle_strictMono n i.val j.val hij)

private theorem extremalPolynomial_eval (n : ℕ) (x : ℝ) :
    (extremalPolynomial n).eval x =
      (T ℝ (n+2 : ℕ)).eval (anchorBase n + (1-anchorBase n)*x) := by
  simp [extremalPolynomial, eval_comp]

private theorem extremalPolynomial_eval_zero (n : ℕ) :
    (extremalPolynomial n).eval 0 = (-1 : ℝ)^(n+1) := by
  rw [extremalPolynomial_eval, mul_zero, add_zero, anchorBase,
    eval_T_real_cos_int_mul_pi_div (n := n+2) (k := n+1) (by omega),
    Int.cast_negOnePow_natCast]

private theorem extremalPolynomial_eval_optimalDepth (n : ℕ) (i : Fin (n+1)) :
    (extremalPolynomial n).eval (optimalDepth n i) = (-1 : ℝ)^i.val := by
  rw [extremalPolynomial_eval]
  have harg : anchorBase n + (1-anchorBase n)*optimalDepth n i =
        cos ((i.val:ℝ)*π / (n+2 : ℕ)) := by
    dsimp [optimalDepth]
    field_simp [sub_ne_zero.mpr (anchorBase_lt_one n).ne']
    ring
  rw [harg, eval_T_real_cos_int_mul_pi_div (n := n+2) (k := i.val) (by omega),
    Int.cast_negOnePow_natCast]

private theorem mem_optimalDepth_of_abs_eval_eq_one (n : ℕ) {x : ℝ} (hx : 0 < x)
    (heq : |(extremalPolynomial n).eval x| = 1) :
    x ∈ Set.range (optimalDepth n) := by
  rw [extremalPolynomial_eval, abs_eval_T_real_eq_one_iff (n := n+2) (by omega)] at heq
  obtain ⟨k, hk, harg⟩ := heq
  have hA := anchorBase_lt_one n
  have hpos : 0 < 1 - anchorBase n := sub_pos.mpr hA
  have hcos : anchorBase n < cos ((k:ℝ)*π / (n+2:ℕ)) := by
    rw [← harg]
    linarith only [mul_pos hpos hx]
  have hk' : k < n+1 := by
    by_contra! hn
    have hargle : ((n+1:ℕ):ℝ)*π / (n+2:ℕ) ≤ (k:ℝ)*π / (n+2:ℕ) := by
      rcases eq_or_lt_of_le hn with h | h
      · simp [h]
      · exact (angle_strictMono n (n+1) k h).le
    exact (not_lt_of_ge
      (Real.strictAntiOn_cos.antitoneOn (angle_mem n (n+1) (by omega))
        (angle_mem n k hk) hargle)) hcos
  refine ⟨⟨k,hk'⟩, ?_⟩
  dsimp [optimalDepth]
  apply (div_eq_iff hpos.ne').2
  linarith only [harg]

private theorem weight_norm_minimizes (n : ℕ) {z : Fin (n+1) → ℝ}
    (hinj : Function.Injective z) (hz : ∀ i, z i ∈ Ioc (0:ℝ) 1) :
    let cost := fun w : Fin (n+1) → ℝ =>
      let b := fun i => ((w i)^2 * ∏ j ∈ univ.erase i, (w i - w j))⁻¹
      |∑ i, b i| + ∑ i, |b i|
    let least := (2:ℝ)^(n+1) * (1-anchorBase n)^(n+2)
    least ≤ cost z ∧
      (cost z = least ↔ Set.range z = Set.range (optimalDepth n)) := by
  let cost : (Fin (n+1) → ℝ) → ℝ := fun w =>
    let b := fun i => ((w i)^2 * ∏ j ∈ univ.erase i, (w i - w j))⁻¹
    |∑ i, b i| + ∑ i, |b i|
  let least : ℝ := 2^(n+1) * (1-anchorBase n)^(n+2)
  let p := extremalPolynomial n
  obtain ⟨hdeg,hlinear,hbound,hcoef⟩ := extremalPolynomial_properties n
  change p.natDegree = n+2 at hdeg
  change p.coeff 1 = 0 at hlinear
  change ∀ x ∈ Icc (0:ℝ) 1, |p.eval x| ≤ 1 at hbound
  change p.coeff (n+2) = least at hcoef
  obtain ⟨hle, hsaturate⟩ := coefficient_le_readout_norm hinj hz hdeg.le hlinear hbound
  change p.coeff (n+2) ≤ cost z at hle
  change least ≤ cost z ∧ (cost z = least ↔ _)
  refine ⟨hcoef ▸ hle, ⟨?_, ?_⟩⟩
  · intro heq
    have hrange : Set.range z ⊆ Set.range (optimalDepth n) := by
      rintro x ⟨i,rfl⟩
      exact mem_optimalDepth_of_abs_eval_eq_one n (hz i).1 (hsaturate (hcoef.trans heq.symm) i)
    have hsub : Finset.univ.image z ⊆ Finset.univ.image (optimalDepth n) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨j, hj⟩ := hrange ⟨i,rfl⟩
      exact mem_image.mpr ⟨j, mem_univ _, hj⟩
    have himage := eq_of_subset_of_card_le hsub (by
      rw [card_image_of_injective _ hinj, card_image_of_injective _ (optimalDepth_strictAnti n).injective])
    simpa using congrArg (fun (t : Finset ℝ) => (t : Set ℝ)) himage
  · intro heq
    let w := optimalDepth n
    have hwinj := (optimalDepth_strictAnti n).injective
    let e : Fin (n+1) ≃ Fin (n+1) :=
      Equiv.ofBijective (fun i => Classical.choose (show z i ∈ Set.range w by rw [← heq]; exact ⟨i,rfl⟩))
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
          intro i j hij
          apply hinj
          have hwi := Classical.choose_spec (show z i ∈ Set.range w by rw [← heq]; exact ⟨i,rfl⟩)
          have hwj := Classical.choose_spec (show z j ∈ Set.range w by rw [← heq]; exact ⟨j,rfl⟩)
          rw [← hwi, ← hwj]
          congr 1, rfl⟩)
    have he (i : Fin (n+1)) : w (e i) = z i :=
      Classical.choose_spec (show z i ∈ Set.range w by rw [← heq]; exact ⟨i,rfl⟩)
    let b : (Fin (n+1) → ℝ) → Fin (n+1) → ℝ := fun u i =>
      ((u i)^2 * ∏ j ∈ univ.erase i, (u i - u j))⁻¹
    have hbe (i : Fin (n+1)) : b w (e i) = b z i := by
      dsimp [b]
      rw [he]
      congr 2
      apply Finset.prod_bij (fun j _ => e.symm j)
      · intro j hj
        exact mem_erase.mpr ⟨fun h => (ne_of_mem_erase hj) (by simpa using congrArg e h), mem_univ _⟩
      · intro j hj k hk h
        exact e.symm.injective h
      · intro j hj
        refine ⟨e j, mem_erase.mpr ⟨fun h => (ne_of_mem_erase hj) (e.injective h), mem_univ _⟩, by simp⟩
      · intro j hj
        rw [← he (e.symm j), e.apply_symm_apply]
    have hsum : (∑ i, b z i) = ∑ i, b w i := by
      simp_rw [← hbe]
      exact Equiv.sum_comp e (b w)
    have habssum : (∑ i, |b z i|) = ∑ i, |b w i| := by
      simp_rw [← hbe]
      exact Equiv.sum_comp e (fun i => |b w i|)
    have hcost : cost z = cost w := by
      change |∑ i, b z i| + ∑ i, |b z i| = |∑ i, b w i| + ∑ i, |b w i|
      rw [hsum, habssum]
    have hnodes (i : Fin (n+1)) : p.eval (w i) * b w i = |b w i| := by
      change (extremalPolynomial n).eval (optimalDepth n i) * b w i = |b w i|
      rw [extremalPolynomial_eval_optimalDepth]
      exact node_weight_sign (optimalDepth_strictAnti n) i
    have ha : -(p.eval 0 * ∑ i, b w i) = |∑ i, b w i| := by
      rw [show p.eval 0 = (-1 : ℝ)^(n+1) from extremalPolynomial_eval_zero n, ← neg_mul]
      exact anchor_weight_sign hwinj (fun i => (optimalDepth_mem n i).1)
    rw [hcost, ← hcoef]
    symm
    rw [anchored_coefficient hwinj (fun i => (optimalDepth_mem n i).1.ne') hdeg.le hlinear]
    change (∑ i, (p.eval (w i) - p.eval 0) * b w i) =
      |∑ i, b w i| + ∑ i, |b w i|
    simp_rw [sub_mul, sum_sub_distrib, hnodes, ← mul_sum]
    rw [sub_eq_add_neg, ha, add_comm]


private theorem relativeDepthWeight_eq {n : ℕ} (z : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    relativeDepthWeight z i = ((z i)^2 * ∏ j ∈ Finset.univ.erase i, (z i - z j))⁻¹ := by
  unfold relativeDepthWeight
  congr 1
  let f : Fin (n+2) → ℝ := fun j => z i - Fin.cases 0 z j
  change z i * (∏ j ∈ Finset.univ.erase i.succ, f j) = _
  have hprod : (∏ j ∈ Finset.univ.erase i.succ, f j) =
      z i * ∏ j ∈ Finset.univ.erase i, (z i - z j) := by
    have hfilter {k : ℕ} (a : Fin k) :
        (Finset.univ : Finset (Fin k)).erase a = Finset.univ.filter (· ≠ a) := by
      ext j
      simp
    rw [hfilter i.succ, Finset.prod_filter, Fin.prod_univ_succ]
    rw [hfilter i, Finset.prod_filter]
    simp [f, (Fin.succ_ne_zero i).symm]
  rw [hprod, pow_two, mul_assoc]

/-- The optimal leading inverse norm is achieved precisely at the shifted Chebyshev extrema.
The anchor is at zero and the positive optimal depths can be listed in any order. -/
theorem optimal_inverse_amplification (n : ℕ) {z : Fin (n+1) → ℝ}
    (hinj : Function.Injective z) (hz : ∀ i, z i ∈ Ioc (0:ℝ) 1) :
    let least := ((n+2).choose ((n+2)/2) : ℝ) / moment (n+2) *
      ((2:ℝ)^(n+1) * (1 - cos ((n+1 : ℕ) * π / (n+2 : ℕ)))^(n+2))
    (∀ i, optimalDepth n i ∈ Ioc (0:ℝ) 1) ∧
    Function.Injective (optimalDepth n) ∧
    least ≤ ‖limitingMatrix z‖ ∧
    (‖limitingMatrix z‖ = least ↔ Set.range z = Set.range (optimalDepth n)) := by
  dsimp only
  rw [(inverse_norm_tendsto hz hinj).2.2]
  simp_rw [relativeDepthWeight_eq]
  have hmul : 0 < ((n+2).choose ((n+2)/2) : ℝ) / moment (n+2) := by
    apply div_pos _ (moment_pos (by omega))
    exact_mod_cast (Nat.choose_pos (Nat.div_le_self (n+2) 2))
  obtain ⟨hlow, heq⟩ := weight_norm_minimizes n hinj hz
  exact ⟨optimalDepth_mem n, (optimalDepth_strictAnti n).injective,
    mul_le_mul_of_nonneg_left hlow hmul.le,
    (mul_right_inj' hmul.ne').trans heq⟩



open Filter
open scoped Topology

private def admissibleDesigns (n : ℕ) : Set (Fin (n+1) → ℝ) :=
  {z | Function.Injective z ∧ ∀ i, z i ∈ Ioc (0:ℝ) 1}

/-- The best scaled inverse norm when the positive depth ratios can vary with the scale. -/
def bestAnchoredAmplification (n : ℕ) (t : ℝ) : ℝ :=
  sInf ((fun z => t^(n+2) * ‖(samplingMatrix z t)⁻¹‖) '' admissibleDesigns n)

/-- Allowing the depth ratios to depend on the scale preserves the optimal leading norm. -/
theorem bestAnchoredAmplification_tendsto (n : ℕ) :
    Tendsto (fun t => bestAnchoredAmplification n t) (𝓝[>] (0 : ℝ))
      (𝓝 (((n+2).choose ((n+2)/2) : ℝ) / moment (n+2) *
        ((2:ℝ)^(n+1) * (1-cos ((n+1:ℕ)*π/(n+2:ℕ)))^(n+2)))) := by
  let least := ((n+2).choose ((n+2)/2) : ℝ) / moment (n+2) *
    ((2:ℝ)^(n+1) * (1-cos ((n+1:ℕ)*π/(n+2:ℕ)))^(n+2))
  change Tendsto _ _ (𝓝 least)
  have hopt : optimalDepth n ∈ admissibleDesigns n :=
    ⟨(optimalDepth_strictAnti n).injective, optimalDepth_mem n⟩
  have invLimit := (inverse_norm_tendsto hopt.2 hopt.1).2.1
  have heq : ‖limitingMatrix (optimalDepth n)‖ = least :=
    (optimal_inverse_amplification n hopt.1 hopt.2).2.2.2.mpr rfl
  rw [heq] at invLimit
  have hp := extremalPolynomial_properties n
  have hcoef : 0 ≤ (extremalPolynomial n).coeff (n+2) := by
    rw [hp.2.2.2]
    exact mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr (anchorBase_lt_one n).le) _)
  have hnonempty (t : ℝ) :
      ((fun z => t^(n+2) * ‖(samplingMatrix z t)⁻¹‖) '' admissibleDesigns n).Nonempty :=
    ⟨_, optimalDepth n, hopt, rfl⟩
  rw [tendsto_order]
  constructor
  · intro a ha
    have hb := eventually_lower_of_bounded_polynomial n (extremalPolynomial n) hp.1.le hp.2.1 hp.2.2.1
      ((least-a)/2) (by linarith)
    filter_upwards [hb] with t ht
    apply lt_of_lt_of_le (show a < least - (least-a)/2 by linarith)
    apply le_csInf (hnonempty t)
    rintro _ ⟨z,hz,rfl⟩
    have hbound := ht z hz.2 hz.1
    rw [abs_of_nonneg hcoef, hp.2.2.2] at hbound
    exact hbound
  · intro a ha
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num),
      invLimit.eventually (Iio_mem_nhds ha)] with t ht hlt
    apply lt_of_le_of_lt ?_ hlt
    apply csInf_le
    · exact ⟨0, by
        rintro _ ⟨z,hz,rfl⟩
        exact mul_nonneg (pow_nonneg ht.1.le _) (norm_nonneg _)⟩
    · exact ⟨optimalDepth n, hopt, rfl⟩

private def threeUnitCost (s x : ℝ) : ℝ :=
  (8 - 2 * s) * (1 + Real.sqrt (1 - s * x)) / (x ^ 2 * (1 - x)) +
    (-2 * s + s ^ 2 * (x + 1) / 2) / x

private def threeDesignCost (t x y : ℝ) : ℝ :=
  Real.pi * (t ^ 3 * ‖(samplingMatrix (![x, y] : Fin 2 → ℝ) t)⁻¹‖)

private lemma threeDesignCost_eq {t x y : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1) :
    threeDesignCost t x y = threeUnitCost (t * y) (x / y) / y ^ 3 := by
  have hy₀ := hx.trans hxy
  have hxy₁ : x / y < 1 := (div_lt_one hy₀).2 hxy
  have hr : t * y * (x / y) = t * x := by field_simp
  rw [threeDesignCost, three_anchored_inverse_norm ht hx hxy hy, threeUnitCost, hr]
  field_simp [hx.ne', hy₀.ne', (sub_pos.mpr hxy).ne', (sub_pos.mpr hxy₁).ne']

private lemma continuousOn_threeUnitCost (s : ℝ) :
    ContinuousOn (threeUnitCost s) (Ioo (0 : ℝ) 1) := by
  intro x hx
  have hx₀ : x ≠ 0 := hx.1.ne'
  have hgap : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  apply ContinuousAt.continuousWithinAt
  unfold threeUnitCost
  fun_prop (disch := positivity)

private lemma threeUnitCost_lower {s x : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) : 4 / (x ^ 2 * (1 - x)) ≤ threeUnitCost s x := by
  have hgap : 0 < 1 - x := sub_pos.mpr hx.2
  have hden : 0 < x ^ 2 * (1 - x) := mul_pos (pow_pos hx.1 _) hgap
  have hdenx : x ^ 2 * (1 - x) ≤ x := by
    calc
      _ ≤ x ^ 2 * 1 := mul_le_mul_of_nonneg_left (by linarith [hx.1]) (sq_nonneg x)
      _ ≤ x := by nlinarith [mul_nonneg hx.1.le hgap.le]
  have hmain : 6 ≤ (8 - 2 * s) * (1 + Real.sqrt (1 - s * x)) := by
    nlinarith only [hs.2, mul_nonneg (show 0 ≤ 8 - 2 * s by linarith [hs.2])
      (Real.sqrt_nonneg (1 - s * x))]
  have htail : (-2 : ℝ) ≤ -2 * s + s ^ 2 * (x + 1) / 2 := by
    nlinarith only [hs.2, mul_nonneg (sq_nonneg s) (show 0 ≤ x + 1 by linarith [hx.1])]
  have hinv : 2 / x ≤ 2 / (x ^ 2 * (1 - x)) :=
    div_le_div_of_nonneg_left (by norm_num) hden hdenx
  have h₁ := div_le_div_of_nonneg_right hmain hden.le
  have h₂ := div_le_div_of_nonneg_right htail hx.1.le
  calc
    4 / (x ^ 2 * (1 - x)) =
        6 / (x ^ 2 * (1 - x)) - 2 / (x ^ 2 * (1 - x)) := by ring
    _ ≤ 6 / (x ^ 2 * (1 - x)) - 2 / x := sub_le_sub_left hinv _
    _ ≤ threeUnitCost s x := by
      simpa only [sub_eq_add_neg, neg_div, threeUnitCost] using add_le_add h₁ h₂

private lemma threeUnitCost_strictAnti_scale {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    StrictAntiOn (fun s => threeUnitCost s x) (Ioc (0 : ℝ) 1) := by
  intro a ha b hb hab
  have hgap : 0 < 1 - x := sub_pos.mpr hx.2
  have hden : 0 < x ^ 2 * (1 - x) := mul_pos (pow_pos hx.1 _) hgap
  have hsqrt : Real.sqrt (1 - b * x) ≤ Real.sqrt (1 - a * x) :=
    Real.sqrt_le_sqrt (by nlinarith only [mul_nonneg (sub_nonneg.mpr hab.le) hx.1.le])
  have hmain : (8 - 2 * b) * (1 + Real.sqrt (1 - b * x)) <
      (8 - 2 * a) * (1 + Real.sqrt (1 - a * x)) := by
    calc
      _ ≤ (8 - 2 * b) * (1 + Real.sqrt (1 - a * x)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hsqrt]) (by linarith [hb.2])
      _ < _ := mul_lt_mul_of_pos_right (by linarith only [hab]) (by positivity)
  have hsum : (b + a) * (x + 1) ≤ 4 := by
    calc
      _ ≤ 2 * (x + 1) := mul_le_mul_of_nonneg_right (by linarith [ha.2, hb.2]) (by linarith [hx.1])
      _ ≤ _ := by linarith [hx.2]
  have htail : -2 * b + b ^ 2 * (x + 1) / 2 ≤ -2 * a + a ^ 2 * (x + 1) / 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr hsum)]
  exact add_lt_add_of_lt_of_le (div_lt_div_of_pos_right hmain hden)
    (div_le_div_of_nonneg_right htail hx.1.le)

private lemma threeUnitCost_as_difference {s x : ℝ} (hx : 0 < x) :
    threeUnitCost s x =
      (8 - 2 * s) * (1 + Real.sqrt (1 - s * x)) / (x ^ 2 * (1 - x)) -
        (2 * s - s ^ 2 / 2) / x + s ^ 2 / 2 := by
  unfold threeUnitCost
  rw [show (-2 * s + s ^ 2 * (x + 1) / 2) / x =
      -((2 * s - s ^ 2 / 2) / x) + s ^ 2 / 2 by field_simp [hx.ne']; ring]
  ring

private lemma sqrt_depth_drop {s x y : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    s * (y - x) / 2 ≤ Real.sqrt (1 - s * x) - Real.sqrt (1 - s * y) := by
  let u := Real.sqrt (1 - s * x)
  let v := Real.sqrt (1 - s * y)
  change s * (y - x) / 2 ≤ u - v
  have hy₀ : 0 ≤ y := (hx.le.trans hxy)
  have hsy : s * y ≤ 1 := (mul_le_mul_of_nonneg_right hs.2 hy₀).trans (by simpa using hy)
  have hsx : s * x ≤ 1 := (mul_le_mul_of_nonneg_left hxy hs.1.le).trans hsy
  have hu : u ^ 2 = 1 - s * x := Real.sq_sqrt (sub_nonneg.mpr hsx)
  have hv : v ^ 2 = 1 - s * y := Real.sq_sqrt (sub_nonneg.mpr hsy)
  have mul_le : s * x ≤ s * y := mul_le_mul_of_nonneg_left hxy hs.1.le
  have huv : v ≤ u := Real.sqrt_le_sqrt (by linarith)
  have hu₁ : u ≤ 1 := by
    simpa [u] using (Real.sqrt_le_sqrt (show 1 - s * x ≤ 1 by
      linarith only [mul_nonneg hs.1.le hx.le]))
  have hv₁ := huv.trans hu₁
  nlinarith only [hu, hv, mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ 2 - u - v by linarith)]

private lemma threeUnitCost_strictAnti_ratio {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    StrictAntiOn (threeUnitCost s) (Ioc (0 : ℝ) (2 / 3)) := by
  intro x hx y hy hxy
  let Dx := x ^ 2 * (1 - x)
  let Dy := y ^ 2 * (1 - y)
  let u := Real.sqrt (1 - s * x)
  let v := Real.sqrt (1 - s * y)
  let A := 8 - 2 * s
  let B := 2 * s - s ^ 2 / 2
  have hx₁ : x < 1 := by linarith [hx.2]
  have hy₁ : y < 1 := by linarith [hy.2]
  have hDx : 0 < Dx := mul_pos (pow_pos hx.1 _) (sub_pos.mpr hx₁)
  have hDy : 0 < Dy := mul_pos (pow_pos hy.1 _) (sub_pos.mpr hy₁)
  have hA : 0 < A := by dsimp [A]; linarith [hs.2]
  have hB : 0 < B := by
    dsimp [B]
    nlinarith only [hs.1, mul_nonneg hs.1.le (sub_nonneg.mpr hs.2)]
  have hDa : Dx ≤ Dy := by
    have haux : 0 ≤ x + y - x ^ 2 - x * y - y ^ 2 := by
      nlinarith only [mul_nonneg hx.1.le (sub_nonneg.mpr hx.2),
        mul_nonneg hy.1.le (sub_nonneg.mpr hy.2),
        mul_nonneg hx.1.le (sub_nonneg.mpr hy.2),
        mul_nonneg hy.1.le (sub_nonneg.mpr hx.2)]
    dsimp [Dx, Dy]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxy.le) haux]
  have hDxy : Dx ≤ x * y := by
    calc
      Dx ≤ x ^ 2 := by
        dsimp [Dx]
        nlinarith only [mul_nonneg (sq_nonneg x) hx.1.le]
      _ ≤ _ := by nlinarith only [mul_nonneg hx.1.le (sub_nonneg.mpr hxy.le)]
  have hstep : s * (y - x) / 2 ≤ u - v := sqrt_depth_drop hs hx.1 hxy.le hy₁.le
  have hpart₁ : A * (1 + v) / Dy ≤ A * (1 + v) / Dx :=
    div_le_div_of_nonneg_left (mul_nonneg hA.le (by dsimp [v]; positivity)) hDx hDa
  have hpart₂ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hstep hA.le) hDx.le
  have hnum : A * (s * (y - x) / 2) = 2 * B * (y - x) := by dsimp [A, B]; ring
  rw [hnum] at hpart₂
  have hsep : 0 < y - x := sub_pos.mpr hxy
  have hpart₃ : (2 * B * (y - x)) / (x * y) ≤ (2 * B * (y - x)) / Dx :=
    div_le_div_of_nonneg_left (by positivity) hDx hDxy
  have hdifference : B / x - B / y = B * (y - x) / (x * y) := by
    field_simp [hx.1.ne', hy.1.ne']
  have hstrict : 0 < B * (y - x) / (x * y) := div_pos (mul_pos hB hsep) (mul_pos hx.1 hy.1)
  rw [threeUnitCost_as_difference hy.1, threeUnitCost_as_difference hx.1]
  change A * (1 + v) / Dy - B / y + s ^ 2 / 2 <
    A * (1 + u) / Dx - B / x + s ^ 2 / 2
  have hrew :
      A * (u - v) / Dx = A * (1 + u) / Dx - A * (1 + v) / Dx := by ring
  rw [hrew] at hpart₂
  have hpart₄ : 2 * (B * (y - x) / (x * y)) ≤
      A * (1 + u) / Dx - A * (1 + v) / Dx := by
    calc
      _ = 2 * B * (y - x) / (x * y) := by ring
      _ ≤ _ := hpart₃.trans hpart₂
  linarith only [hpart₁, hpart₄, hdifference, hstrict]

private lemma threeUnitCost_attains {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    ∃ x ∈ Ioo (0 : ℝ) 1, IsMinOn (threeUnitCost s) (Ioo (0 : ℝ) 1) x := by
  let base : ℝ := 2 / 3
  let value := threeUnitCost s base
  have hbase : base ∈ Ioo (0 : ℝ) 1 := by norm_num [base]
  have hvalue : 0 < value :=
    (by norm_num [base] : 0 < 4 / (base ^ 2 * (1 - base))).trans_le
      (threeUnitCost_lower hs hbase)
  let δ := 1 / (4 * (value + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδle : δ ≤ 1 / 4 := by
    dsimp [δ]
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith
  have hδvalue : value ≤ 4 / δ := by
    have h₀ : 0 < 4 * (value + 1) := by positivity
    dsimp [δ]
    rw [div_div_eq_mul_div, div_one]
    linarith
  have hbaseK : base ∈ Icc δ (1 - δ) :=
    ⟨by dsimp [base]; linarith, by dsimp [base]; linarith⟩
  have hsub : Icc δ (1 - δ) ⊆ Ioo (0 : ℝ) 1 := by
    intro x hx
    exact ⟨hδ.trans_le hx.1, hx.2.trans_lt (by linarith)⟩
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨base, hbaseK⟩
    ((continuousOn_threeUnitCost s).mono hsub)
  refine ⟨x, hsub hx, ?_⟩
  intro y hy
  by_cases hyK : y ∈ Icc δ (1 - δ)
  · exact hmin hyK
  have hgap : 0 < 1 - y := sub_pos.mpr hy.2
  have hden : 0 < y ^ 2 * (1 - y) := mul_pos (pow_pos hy.1 _) hgap
  have hyle : y ^ 2 ≤ y := by nlinarith only [mul_nonneg hy.1.le hgap.le]
  have hshort : y ^ 2 * (1 - y) ≤ δ := by
    rcases not_and_or.mp hyK with hl | hr
    · calc
        _ ≤ y ^ 2 := by nlinarith only [mul_nonneg (sq_nonneg y) hy.1.le]
        _ ≤ y := hyle
        _ ≤ δ := le_of_not_ge hl
    · calc
        _ ≤ 1 * (1 - y) := mul_le_mul_of_nonneg_right (hyle.trans hy.2.le) hgap.le
        _ ≤ δ := by have := lt_of_not_ge hr; linarith
  exact (hmin hbaseK).trans (hδvalue.trans
    ((div_le_div_of_nonneg_left (by norm_num) hden hshort).trans (threeUnitCost_lower hs hy)))

private lemma threeUnitCost_derivative_at_boundary {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    ∃ d < 0, HasDerivAt (threeUnitCost s) d (2 / 3) := by
  let a : ℝ := 2 / 3
  let r := Real.sqrt (1 - s * a)
  let D := a ^ 2 * (1 - a)
  let B := 2 * s - s ^ 2 / 2
  have ha : 0 < a := by norm_num [a]
  have ha₁ : a < 1 := by norm_num [a]
  have hroot : 0 < 1 - s * a := sub_pos.mpr
    ((mul_le_mul_of_nonneg_right hs.2 ha.le).trans_lt (by simpa using ha₁))
  have hr : 0 < r := Real.sqrt_pos.2 hroot
  have hr₁ : r ≤ 1 := by
    simpa [r] using (Real.sqrt_le_sqrt (show 1 - s * a ≤ 1 by
      nlinarith only [mul_nonneg hs.1.le ha.le]))
  have hD : D = 4 / 27 := by norm_num [D, a]
  have hD₀ : 0 < D := by rw [hD]; norm_num
  have hsqrtInput : HasDerivAt (fun x : ℝ => 1 - s * x) (-s) a := by
    convert (hasDerivAt_const a (1 : ℝ)).sub ((hasDerivAt_id a).const_mul s) using 1
    all_goals first | rfl | simp [id]
  have hsqrt := (Real.hasDerivAt_sqrt hroot.ne').comp a hsqrtInput
  have hnum := ((hsqrt.const_add 1).const_mul (8 - 2 * s))
  have hden : HasDerivAt (fun x : ℝ => x ^ 2 * (1 - x)) 0 a := by
    convert ((hasDerivAt_id a).pow 2).mul
      ((hasDerivAt_const a (1 : ℝ)).sub (hasDerivAt_id a)) using 1
    all_goals first | rfl | norm_num [a, id]
  have htail := (hasDerivAt_const a B).div (hasDerivAt_id a) ha.ne'
  let d := (8 - 2 * s) * ((1 / (2 * r)) * (-s)) / D + B / a ^ 2
  have hd : HasDerivAt
      (fun x : ℝ => (8 - 2 * s) * (1 + Real.sqrt (1 - s * x)) / (x ^ 2 * (1 - x)) -
        B / x + s ^ 2 / 2) d a := by
    convert ((hnum.div hden hD₀.ne').sub htail).add_const (s ^ 2 / 2) using 1
    · rfl
    · dsimp [r, d, D, id]
      field_simp [show (Real.sqrt (1 - s * a)) ≠ 0 from hr.ne',
        show a ^ 2 * (1 - a) ≠ 0 from hD₀.ne', ha.ne']
      <;> ring
  have hA : 0 < 8 - 2 * s := by linarith [hs.2]
  have hB : 0 < B := by
    dsimp [B]
    nlinarith only [hs.1, mul_nonneg hs.1.le (sub_nonneg.mpr hs.2)]
  have hquot : -(8 - 2 * s) * s / (2 * D) + B / a ^ 2 < 0 := by
    rw [hD]
    norm_num [a, B]
    nlinarith only [hs.1, mul_nonneg hs.1.le (sub_nonneg.mpr hs.2)]
  have hdenLe : 2 * r * D ≤ 2 * D := by nlinarith only [mul_nonneg (sub_nonneg.mpr hr₁) hD₀.le]
  have hstrong : (8 - 2 * s) * s / (2 * D) ≤ (8 - 2 * s) * s / (2 * r * D) :=
    div_le_div_of_nonneg_left (mul_nonneg hA.le hs.1.le) (by positivity) hdenLe
  have hdle : d ≤ -(8 - 2 * s) * s / (2 * D) + B / a ^ 2 := by
    have hrewrite : (8 - 2 * s) * (1 / (2 * r) * -s) / D =
        -((8 - 2 * s) * s / (2 * r * D)) := by
      field_simp [hr.ne', hD₀.ne']
      <;> ring
    dsimp [d]
    rw [hrewrite, neg_mul, neg_div]
    linarith only [hstrong]
  refine ⟨d, hdle.trans_lt hquot, ?_⟩
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ha] with x hx
  exact threeUnitCost_as_difference (s := s) hx

private lemma threeUnitCost_minimizer_right {s x : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hmin : IsMinOn (threeUnitCost s) (Ioo 0 1) x) :
    2 / 3 < x := by
  by_contra! h
  rcases h.lt_or_eq with hlt | rfl
  · exact (not_lt_of_ge (hmin (show (2 / 3 : ℝ) ∈ Set.Ioo 0 1 by norm_num)))
      (threeUnitCost_strictAnti_ratio hs ⟨hx.1, hlt.le⟩ (by norm_num) hlt)
  · obtain ⟨d, hneg, hd⟩ := threeUnitCost_derivative_at_boundary hs
    exact hneg.ne ((hmin.isLocalMin (isOpen_Ioo.mem_nhds hx)).hasDerivAt_eq_zero hd)

private lemma threeDesignCost_unit {t x : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) : threeDesignCost t x 1 = threeUnitCost t x := by
  rw [threeDesignCost_eq ht hx.1 hx.2 le_rfl]
  simp

private lemma threeDesignCost_unit_le {t x y : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1) :
    threeUnitCost t (x / y) ≤ threeDesignCost t x y := by
  have hy₀ := hx.trans hxy
  have hz : x / y ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hx hy₀, (div_lt_one hy₀).2 hxy⟩
  have htyle : t * y ≤ t :=
    (mul_le_mul_of_nonneg_left hy ht.1.le).trans_eq (mul_one t)
  have hty : t * y ∈ Ioc (0 : ℝ) 1 := ⟨mul_pos ht.1 hy₀, htyle.trans ht.2⟩
  have hmon := (threeUnitCost_strictAnti_scale hz).antitoneOn hty ht htyle
  have hnonneg : 0 ≤ 4 / ((x / y) ^ 2 * (1 - x / y)) :=
    div_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hz.2.le))
  have hk := hnonneg.trans (threeUnitCost_lower hty hz)
  rw [threeDesignCost_eq ht hx hxy hy]
  apply hmon.trans
  apply (le_div_iff₀ (pow_pos hy₀ _)).2
  calc
    _ ≤ threeUnitCost (t * y) (x / y) * 1 := mul_le_mul_of_nonneg_left
      (by simpa using pow_le_pow_left₀ hy₀.le hy 3) hk
    _ = _ := mul_one _

private lemma threeDesignCost_unit_lt {t x y : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hx : 0 < x) (hxy : x < y) (hy : y < 1) :
    threeDesignCost t (x / y) 1 < threeDesignCost t x y := by
  have hy₀ := hx.trans hxy
  have hz : x / y ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hx hy₀, (div_lt_one hy₀).2 hxy⟩
  have htylt : t * y < t :=
    (mul_lt_mul_of_pos_left hy ht.1).trans_eq (mul_one t)
  have hty : t * y ∈ Ioc (0 : ℝ) 1 := ⟨mul_pos ht.1 hy₀, htylt.le.trans ht.2⟩
  have hmon := threeUnitCost_strictAnti_scale hz hty ht htylt
  have hnonneg : 0 ≤ 4 / ((x / y) ^ 2 * (1 - x / y)) :=
    div_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hz.2.le))
  have hk := hnonneg.trans (threeUnitCost_lower hty hz)
  rw [threeDesignCost_unit ht hz, threeDesignCost_eq ht hx hxy hy.le]
  apply hmon.trans_le
  apply (le_div_iff₀ (pow_pos hy₀ _)).2
  calc
    _ ≤ threeUnitCost (t * y) (x / y) * 1 := mul_le_mul_of_nonneg_left
      (by simpa using pow_le_pow_left₀ hy₀.le hy.le 3) hk
    _ = _ := mul_one _

set_option maxHeartbeats 400000 in
-- The nested minimum unfolds the finite matrix norm at two design arguments.
/-- The three-sample optimum is attained, reaches the maximum depth, and has first ratio above
the limiting value two thirds at every positive scale. -/
theorem optimal_three_anchored_ratios {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    let cost (z : ℝ × ℝ) :=
      Real.pi * (t ^ 3 * ‖(samplingMatrix (![z.1, z.2] : Fin 2 → ℝ) t)⁻¹‖)
    let designs : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ 1}
    (∃ z ∈ designs, IsMinOn cost designs z) ∧
      ∀ z ∈ designs, IsMinOn cost designs z → z.2 = 1 ∧ 2 / 3 < z.1 := by
  let designs : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ 1}
  let cost (z : ℝ × ℝ) := threeDesignCost t z.1 z.2
  change (∃ z ∈ designs, IsMinOn cost designs z) ∧
    ∀ z ∈ designs, IsMinOn cost designs z → z.2 = 1 ∧ 2 / 3 < z.1
  constructor
  · obtain ⟨x, hx, hmin⟩ := threeUnitCost_attains ht
    refine ⟨(x, 1), ⟨hx.1, hx.2, le_rfl⟩, ?_⟩
    intro z hz
    obtain ⟨u, v⟩ := z
    obtain ⟨hu, huv, hv⟩ := hz
    change threeDesignCost t x 1 ≤ threeDesignCost t u v
    have hp : u / v ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos hu (hu.trans huv), (div_lt_one (hu.trans huv)).2 huv⟩
    rw [threeDesignCost_unit ht hx]
    exact (hmin hp).trans (threeDesignCost_unit_le ht hu huv hv)
  · intro z hz hmin
    obtain ⟨x, y⟩ := z
    obtain ⟨hx, hxy, hy⟩ := hz
    change y = 1 ∧ 2 / 3 < x
    have hy₁ : y = 1 := by
      rcases hy.lt_or_eq with hlt | h
      · have hxy₀ : 0 < x / y := div_pos hx (hx.trans hxy)
        have hxy₁ : x / y < 1 := (div_lt_one (hx.trans hxy)).2 hxy
        have hm := hmin (show (x / y, 1) ∈ designs from ⟨hxy₀, hxy₁, le_rfl⟩)
        change threeDesignCost t x y ≤ threeDesignCost t (x / y) 1 at hm
        exact (not_lt_of_ge hm (threeDesignCost_unit_lt ht hx hxy hlt)).elim
      · exact h
    subst y
    refine ⟨rfl, threeUnitCost_minimizer_right ht ⟨hx, hxy⟩ ?_⟩
    intro u hu
    have hm := hmin (show (u, 1) ∈ designs from ⟨hu.1, hu.2, le_rfl⟩)
    change threeDesignCost t x 1 ≤ threeDesignCost t u 1 at hm
    rwa [threeDesignCost_unit ht ⟨hx, hxy⟩, threeDesignCost_unit ht hu] at hm

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredOptimalSampling
