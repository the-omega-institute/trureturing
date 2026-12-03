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

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredOptimalSampling
