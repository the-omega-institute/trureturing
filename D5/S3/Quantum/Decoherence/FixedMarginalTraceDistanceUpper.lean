/- GID: D5/S3/Quantum/Decoherence/FixedMarginalTraceDistanceUpper
   generality: G
   mirror-B: D5/B/S3/Quantum/Decoherence/FixedMarginalTraceDistanceUpper
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Upper bounds and two-level matrices for fixed-marginal trace distance. -/

import D5.S3.Quantum.Decoherence.FixedMarginalTraceDistance
import D5.S3.Quantum.Entanglement.ConicalDesignConcurrenceComparability
import D5.S3.Quantum.Foundation.FiniteHermitianTraceDuality

/-! # Upper bounds for a fixed-marginal environment reset -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped BigOperators ComplexOrder CStarAlgebra Kronecker Matrix MatrixOrder InnerProductSpace
open D5.S3.Quantum.Entanglement.ConicalDesignConcurrenceComparability (traceNorm_isometry traceNorm_smul_nonneg)
open D5.S3.Quantum.Foundation.FiniteHermitianTraceDuality (traceNorm_hermitian_eq_sum_abs)
open D5.S3.Quantum.Foundation.FiniteStateChannel
open D5.S3.Quantum.Foundation.FiniteTraceDistance
open D5.S3.Quantum.Information.PartialTraceMutualInformation
open private retained_square trace_compress trace_test_nonneg retained_compression
  from D5.S3.Quantum.Decoherence.FixedMarginalTraceDistance

namespace D5.S3.Quantum.Decoherence.FixedMarginalTraceDistance

noncomputable section

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S] [DecidableEq E]

private theorem trace_re_fin_two_eig {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.IsHermitian) :
    M.trace.re = hM.eigenvalues 0 + hM.eigenvalues 1 := by
  rw [hM.trace_eq_sum_eigenvalues, Fin.sum_univ_two]
  simp

private theorem det_re_fin_two_eig {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.IsHermitian) :
    M.det.re = hM.eigenvalues 0 * hM.eigenvalues 1 := by
  rw [hM.det_eq_prod_eigenvalues, Fin.prod_univ_two]
  simp [Complex.mul_re]

private theorem psd_fin_two {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian)
    (ht : 0 ≤ M.trace.re) (hd : 0 ≤ M.det.re) : M.PosSemidef := by
  rw [trace_re_fin_two_eig hM] at ht
  rw [det_re_fin_two_eig hM] at hd
  apply hM.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  have nonnegative (x y : ℝ) (ht' : 0 ≤ x + y) (hd' : 0 ≤ x * y) : 0 ≤ x := by
    by_contra! hx
    exact (not_lt_of_ge hd') (mul_neg_of_neg_of_pos hx (by linarith))
  fin_cases i
  · exact nonnegative _ _ ht hd
  · exact nonnegative (hM.eigenvalues 1) (hM.eigenvalues 0)
      (by rwa [add_comm]) (by rwa [mul_comm])

private theorem traceNorm_sq_fin_two {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.IsHermitian) (hd : M.det.re ≤ 0) :
    traceNorm M ^ 2 = M.trace.re ^ 2 - 4 * M.det.re := by
  rw [traceNorm_hermitian_eq_sum_abs hM, Fin.sum_univ_two,
    trace_re_fin_two_eig hM, det_re_fin_two_eig hM]
  rw [det_re_fin_two_eig hM] at hd
  let x := hM.eigenvalues 0
  let y := hM.eigenvalues 1
  change (|x| + |y|) ^ 2 = (x + y) ^ 2 - 4 * (x * y)
  have habs : |x| * |y| = -(x * y) := by rw [← abs_mul, abs_of_nonpos hd]
  nlinarith [sq_abs x, sq_abs y]

private theorem selfDot_real {N : Type*} [Fintype N] (x : N → ℂ) :
    ((star x ⬝ᵥ x).re : ℂ) = star x ⬝ᵥ x :=
  Complex.ext rfl (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg x)).2

private theorem traceNorm_re_trace_of_positive {N : Type*} [Fintype N] [DecidableEq N]
    {A : Matrix N N ℂ} (hA : A.PosSemidef) : traceNorm A = A.trace.re := by
  have h := congrArg Complex.re (traceNorm_of_posSemidef hA)
  exact h

private theorem trace_outer {N : Type*} [Fintype N] (x : N → ℂ) :
    (LabelResetBandwidth.pure x).trace = star x ⬝ᵥ x := by
  rw [LabelResetBandwidth.pure, Matrix.trace_vecMulVec, dotProduct_comm]

private theorem project_outer {N : Type*} [Fintype N] {P : Matrix N N ℂ}
    (hP : P.IsHermitian) (x : N → ℂ) :
    P * LabelResetBandwidth.pure x * P = LabelResetBandwidth.pure (P *ᵥ x) := by
  rw [LabelResetBandwidth.pure, LabelResetBandwidth.pure,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec, hP.eq]

private theorem normalize_selfDot {N : Type*} [Fintype N] (x : N → ℂ) (r : ℝ)
    (hr : r ≠ 0) (hx : star x ⬝ᵥ x = ((r ^ 2 : ℝ) : ℂ)) :
    star ((r : ℂ)⁻¹ • x) ⬝ᵥ ((r : ℂ)⁻¹ • x) = 1 := by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  rw [star_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal, smul_dotProduct, dotProduct_smul, hx]
  change (r : ℂ)⁻¹ * ((r : ℂ)⁻¹ * ↑(r ^ 2)) = 1
  push_cast
  field_simp [hrc]

private theorem traceNorm_pure_projection {N : Type*} [Fintype N] [DecidableEq N]
    (x : N → ℂ) (hx : star x ⬝ᵥ x = 1) (P : Matrix N N ℂ)
    (hP : P.IsHermitian) (hPP : P * P = P) :
    let A := LabelResetBandwidth.pure x
    let e := ((1 - P) * A).trace.re
    traceNorm (A - P * A * P) = Real.sqrt (4 * e - 3 * e ^ 2) := by
  let A := LabelResetBandwidth.pure x
  let Q : Matrix N N ℂ := 1 - P
  let u := P *ᵥ x
  let v := Q *ᵥ x
  let e := (Q * A).trace.re
  have hQ : Q.IsHermitian := isHermitian_one.sub hP
  have hQQ : Q * Q = Q := by dsimp [Q]; noncomm_ring [hPP]
  have hQP : Q * P = 0 := by simp [Q, Matrix.sub_mul, hPP]
  have hPQ : P * Q = 0 := by simp [Q, Matrix.mul_sub, hPP]
  have hsum : u + v = x := by
    rw [show u + v = (P + Q) *ᵥ x by simp only [u, v, Matrix.add_mulVec],
      show P + Q = 1 by dsimp [Q]; abel, Matrix.one_mulVec]
  have he0 : 0 ≤ e := trace_test_nonneg hQ hQQ (posSemidef_vecMulVec_self_star x)
  have h1e : (P * A).trace.re = 1 - e := by
    have hsumtr : (P * A).trace.re + (Q * A).trace.re = 1 := by
      rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul,
        show P + Q = 1 by dsimp [Q]; abel, Matrix.one_mul, trace_outer, hx, Complex.one_re]
    change (P * A).trace.re + e = 1 at hsumtr
    linarith
  have he1 : e ≤ 1 := by
    have h := trace_test_nonneg hP hPP (posSemidef_vecMulVec_self_star x)
    change 0 ≤ (P * A).trace.re at h
    linarith
  have hPA : P * A * P = LabelResetBandwidth.pure u := project_outer hP x
  have hQA : Q * A * Q = LabelResetBandwidth.pure v := project_outer hQ x
  have hu : star u ⬝ᵥ u = ((1 - e : ℝ) : ℂ) := by
    rw [← trace_outer]
    calc
      (LabelResetBandwidth.pure u).trace = ((LabelResetBandwidth.pure u).trace.re : ℂ) := by
        rw [trace_outer, selfDot_real]
      _ = _ := by rw [← hPA, trace_compress P A hPP, h1e]
  have hv : star v ⬝ᵥ v = (e : ℂ) := by
    rw [← trace_outer]
    calc
      (LabelResetBandwidth.pure v).trace = ((LabelResetBandwidth.pure v).trace.re : ℂ) := by
        rw [trace_outer, selfDot_real]
      _ = _ := by rw [← hQA, trace_compress Q A hQQ]
  have huv : star u ⬝ᵥ v = 0 := by
    simp only [u, v, Matrix.star_mulVec, hP.eq, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, hPQ, Matrix.vecMul_zero, zero_dotProduct]
  have hvu : star v ⬝ᵥ u = 0 := by
    simp only [u, v, Matrix.star_mulVec, hQ.eq, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, hQP, Matrix.vecMul_zero, zero_dotProduct]
  change traceNorm (A - P * A * P) = _
  rw [hPA]
  change traceNorm (A - LabelResetBandwidth.pure u) = Real.sqrt (4 * e - 3 * e ^ 2)
  by_cases hez : e = 0
  · have hvz : v = 0 := dotProduct_star_self_eq_zero.mp (by simpa [hez] using hv)
    have hux : u = x := by simpa [hvz] using hsum
    rw [hux, show LabelResetBandwidth.pure x = A from rfl, sub_self,
      traceNorm_re_trace_of_positive (Matrix.PosSemidef.zero : (0 : Matrix N N ℂ).PosSemidef)]
    simp [hez]
  by_cases heo : e = 1
  · have huz : u = 0 := dotProduct_star_self_eq_zero.mp (by simpa [heo] using hu)
    rw [huz, show LabelResetBandwidth.pure (0 : N → ℂ) = 0 by
      simp [LabelResetBandwidth.pure], sub_zero,
      traceNorm_re_trace_of_positive (A := A) (posSemidef_vecMulVec_self_star x)]
    norm_num [heo, A, trace_outer, hx]
  let r := Real.sqrt (1 - e)
  let s := Real.sqrt e
  have hr0 : 0 < r := Real.sqrt_pos.mpr (sub_pos.mpr (lt_of_le_of_ne he1 heo))
  have hs0 : 0 < s := Real.sqrt_pos.mpr (lt_of_le_of_ne he0 (Ne.symm hez))
  have hr : r ^ 2 = 1 - e := Real.sq_sqrt (sub_nonneg.mpr he1)
  have hs : s ^ 2 = e := Real.sq_sqrt he0
  let z : N → ℂ := (r : ℂ)⁻¹ • u
  let w : N → ℂ := (s : ℂ)⁻¹ • v
  have hz : star z ⬝ᵥ z = 1 := normalize_selfDot u r hr0.ne' (by rw [hr]; exact hu)
  have hw : star w ⬝ᵥ w = 1 := normalize_selfDot v s hs0.ne' (by rw [hs]; exact hv)
  have hzw : star z ⬝ᵥ w = 0 := by
    simp [z, w, star_smul, smul_dotProduct, dotProduct_smul, huv]
  have hwz : star w ⬝ᵥ z = 0 := by
    simp [z, w, star_smul, smul_dotProduct, dotProduct_smul, hvu]
  let V : Matrix N (Fin 2) ℂ := fun i j => (![z i, w i] : Fin 2 → ℂ) j
  have hV : Vᴴ * V = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j
    all_goals first
      | simpa [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
          dotProduct, Pi.star_apply] using hz
      | simpa [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
          dotProduct, Pi.star_apply] using hzw
      | simpa [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
          dotProduct, Pi.star_apply] using hwz
      | simpa [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
          dotProduct, Pi.star_apply] using hw
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have hrz : (r : ℂ) • z = u := by
    change (r : ℂ) • ((r : ℂ)⁻¹ • u) = u
    rw [smul_smul, mul_inv_cancel₀ hrc, one_smul]
  have hsw : (s : ℂ) • w = v := by
    change (s : ℂ) • ((s : ℂ)⁻¹ • v) = v
    rw [smul_smul, mul_inv_cancel₀ hsc, one_smul]
  let X : Fin 2 → ℂ := ![↑r, ↑s]
  let U : Fin 2 → ℂ := ![↑r, 0]
  have hVX : V *ᵥ X = x := by
    conv_rhs => rw [← hsum, ← hrz, ← hsw]
    ext i
    simp [V, X, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  have hVU : V *ᵥ U = u := by
    rw [← hrz]
    ext i
    simp [V, U, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  let M := LabelResetBandwidth.pure X - LabelResetBandwidth.pure U
  have hM : M.IsHermitian :=
    (posSemidef_vecMulVec_self_star X).isHermitian.sub
      (posSemidef_vecMulVec_self_star U).isHermitian
  have htransport (y : Fin 2 → ℂ) :
      V * LabelResetBandwidth.pure y * Vᴴ = LabelResetBandwidth.pure (V *ᵥ y) := by
    simp only [LabelResetBandwidth.pure, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      Matrix.star_mulVec]
  have hnorm : traceNorm (A - LabelResetBandwidth.pure u) = traceNorm M := by
    rw [← traceNorm_isometry V hV M]
    simp only [M, Matrix.mul_sub, Matrix.sub_mul, htransport, hVX, hVU, A]
  have hMentries : M = !![0, (r : ℂ) * s; (s : ℂ) * r, (s : ℂ) * s] := by
    ext i j
    change X i * star (X j) - U i * star (U j) = _
    fin_cases i <;> fin_cases j <;> simp [X, U]
  have ht : M.trace.re = e := by
    rw [hMentries, Matrix.trace_fin_two]
    simp [Complex.mul_re]
    nlinarith only [hs]
  have hd : M.det.re = -(1 - e) * e := by
    rw [hMentries, Matrix.det_fin_two]
    simp [Complex.mul_re, Complex.mul_im]
    linear_combination -s ^ 2 * hr - (1 - e) * hs
  have hd0 : M.det.re ≤ 0 := by
    rw [hd]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr he1)) he0
  have hsq := traceNorm_sq_fin_two hM hd0
  rw [ht, hd] at hsq
  have hrad : 0 ≤ 4 * e - 3 * e ^ 2 := by
    nlinarith [mul_nonneg he0 (sub_nonneg.mpr he1)]
  rw [hnorm]
  apply (sq_eq_sq₀ (traceNorm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hrad]
  nlinarith only [hsq]


private theorem traceNorm_finset_sum_le {N J : Type*} [Fintype N] [DecidableEq N]
    (s : Finset J) (B : J → Matrix N N ℂ) :
    traceNorm (∑ j ∈ s, B j) ≤ ∑ j ∈ s, traceNorm (B j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty,
        traceNorm_re_trace_of_positive (Matrix.PosSemidef.zero : (0 : Matrix N N ℂ).PosSemidef)]
      simp
  | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      exact (traceNorm_add_le _ _).trans (add_le_add_right ih _)

private theorem weighted_radical_le {J : Type*} [Fintype J] (p x : J → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1)
    (hx : ∀ j, 0 ≤ x j) (hx' : ∀ j, x j ≤ 1) :
    let e := ∑ j, p j * x j
    (∑ j, p j * Real.sqrt (4 * x j - 3 * x j ^ 2)) ≤
      Real.sqrt (4 * e - 3 * e ^ 2) := by
  let e := ∑ j, p j * x j
  let q (j : J) := 4 * x j - 3 * x j ^ 2
  have hq (j : J) : 0 ≤ q j := by
    dsimp [q]
    nlinarith [mul_nonneg (hx j) (sub_nonneg.mpr (hx' j))]
  have hvar := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun j => p j * x j) (f := p) (g := fun j => p j * x j ^ 2)
    (fun j _ => hp j) (fun j _ => mul_nonneg (hp j) (sq_nonneg _))
    (fun j _ => by ring_nf; exact le_rfl)
  rw [hs, one_mul] at hvar
  change e ^ 2 ≤ ∑ j, p j * x j ^ 2 at hvar
  have hqSum : ∑ j, p j * q j = 4 * e - 3 * ∑ j, p j * x j ^ 2 := by
    dsimp [q, e]
    simp_rw [mul_sub, show ∀ y z : ℝ, y * (4 * z) = 4 * (y * z) by intros; ring,
      show ∀ y z : ℝ, y * (3 * z) = 3 * (y * z) by intros; ring,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun j => p j * Real.sqrt (q j)) (f := p) (g := fun j => p j * q j)
    (fun j _ => hp j) (fun j _ => mul_nonneg (hp j) (hq j))
    (fun j _ => by rw [mul_pow, Real.sq_sqrt (hq j)]; ring_nf; exact le_rfl)
  rw [hs, one_mul, hqSum] at hcs
  have htotal : (∑ j, p j * Real.sqrt (q j)) ^ 2 ≤ 4 * e - 3 * e ^ 2 := by
    linarith only [hcs, hvar]
  change (∑ j, p j * Real.sqrt (q j)) ≤ Real.sqrt (4 * e - 3 * e ^ 2)
  exact Real.le_sqrt_of_sq_le htotal

private theorem exists_pure_mixture {N : Type*} [Fintype N] [DecidableEq N]
    (A : Matrix N N ℂ) (hA : A.PosSemidef) (htr : A.trace = 1) :
    ∃ (p : N → ℝ) (v : N → N → ℂ),
      (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧ (∀ j, star (v j) ⬝ᵥ v j = 1) ∧
      A = ∑ j, (p j : ℂ) • LabelResetBandwidth.pure (v j) := by
  classical
  let p := hA.isHermitian.eigenvalues
  let v (j : N) : N → ℂ := ⇑(hA.isHermitian.eigenvectorBasis j)
  let Y (j : N) := LabelResetBandwidth.pure (v j)
  have hp (j : N) : 0 ≤ p j := hA.eigenvalues_nonneg j
  have hv (j : N) : star (v j) ⬝ᵥ v j = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, hA.isHermitian.eigenvectorBasis.orthonormal.1 j]
    norm_num
  have hs : ∑ j, p j = 1 := by
    have ht := congrArg Complex.re (hA.isHermitian.trace_eq_sum_eigenvalues)
    simpa [htr, p, Complex.re_sum, RCLike.ofReal_eq_complex_ofReal] using ht.symm
  have hY : A = ∑ j, (p j : ℂ) • Y j := by
    ext i k
    conv_lhs =>
      rw [hA.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
    simp only [Matrix.sum_apply, Matrix.smul_apply]
    apply Finset.sum_congr rfl
    intro j _
    simp [p, v, Y, LabelResetBandwidth.pure, Matrix.vecMulVec_apply, Matrix.mul_diagonal,
      Matrix.IsHermitian.eigenvectorUnitary_apply, mul_assoc, mul_comm]
  exact ⟨p, v, hp, hs, hv, hY⟩

private theorem projection_subtraction_bound {N : Type*} [Fintype N] [DecidableEq N]
    (A P : Matrix N N ℂ) (hA : A.PosSemidef) (htr : A.trace = 1)
    (hP : P.IsHermitian) (hPP : P * P = P) :
    let e := ((1 - P) * A).trace.re
    traceNorm (A - P * A * P) ≤ Real.sqrt (4 * e - 3 * e ^ 2) := by
  classical
  let Q : Matrix N N ℂ := 1 - P
  obtain ⟨p, v, hp, hs, hv, hY⟩ := exists_pure_mixture A hA htr
  let Y (j : N) := LabelResetBandwidth.pure (v j)
  let x (j : N) := (Q * Y j).trace.re
  have hQ : Q.IsHermitian := isHermitian_one.sub hP
  have hQQ : Q * Q = Q := by dsimp [Q]; noncomm_ring [hPP]
  have hx (j : N) : 0 ≤ x j :=
    trace_test_nonneg hQ hQQ (posSemidef_vecMulVec_self_star (v j))
  have hx' (j : N) : x j ≤ 1 := by
    have h := trace_test_nonneg hP hPP (posSemidef_vecMulVec_self_star (v j))
    change 0 ≤ (P * Y j).trace.re at h
    have hsum : (P * Y j).trace.re + x j = 1 := by
      change (P * Y j).trace.re + (Q * Y j).trace.re = 1
      rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul,
        show P + Q = 1 by dsimp [Q]; abel, Matrix.one_mul]
      change (LabelResetBandwidth.pure (v j)).trace.re = 1
      rw [trace_outer, hv, Complex.one_re]
    linarith
  have heq : (Q * A).trace.re = ∑ j, p j * x j := by
    rw [hY]
    simp [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum, Complex.mul_re, x, Y]
  let L : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ :=
    LinearMap.id - (LinearMap.mulRight ℂ P).comp (LinearMap.mulLeft ℂ P)
  have hL : A - P * A * P = ∑ j, (p j : ℂ) • (Y j - P * Y j * P) := by
    change L A = ∑ j, (p j : ℂ) • L (Y j)
    rw [hY, map_sum]
    simp only [map_smul, Y]
  change traceNorm (A - P * A * P) ≤
      Real.sqrt (4 * (Q * A).trace.re - 3 * (Q * A).trace.re ^ 2)
  rw [hL, heq]
  calc
    _ ≤ ∑ j, traceNorm ((p j : ℂ) • (Y j - P * Y j * P)) :=
      traceNorm_finset_sum_le Finset.univ _
    _ = ∑ j, p j * Real.sqrt (4 * x j - 3 * x j ^ 2) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [traceNorm_smul_nonneg _ _ (hp j)]
      exact congrArg (p j * ·) (traceNorm_pure_projection (v j) (hv j) P hP hPP)
    _ ≤ _ := weighted_radical_le p x hp hs hx hx'


omit [DecidableEq E] in
private theorem partialTraceRight_cycle (C : Matrix E E ℂ) (A : Matrix (S × E) (S × E) ℂ) :
    partialTraceRight (((1 : Matrix S S ℂ) ⊗ₖ C) * A) =
      partialTraceRight (A * ((1 : Matrix S S ℂ) ⊗ₖ C)) := by
  have hl (i j : S) (x : E) :
      (((1 : Matrix S S ℂ) ⊗ₖ C) * A) (i, x) (j, x) =
        ∑ y : E, C x y * A (i, y) (j, x) := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul]
  have hr (i j : S) (x : E) :
      (A * ((1 : Matrix S S ℂ) ⊗ₖ C)) (i, x) (j, x) =
        ∑ y : E, A (i, x) (j, y) * C y x := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
    simp [Matrix.one_apply, ite_mul, mul_ite]
  ext i j
  simp only [partialTraceRight, hl, hr]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [Fintype S] [DecidableEq S] [DecidableEq E] in
private theorem partialTraceRight_sub
    (A B : Matrix (S × E) (S × E) ℂ) :
    partialTraceRight (A - B) = partialTraceRight A - partialTraceRight B := by
  ext i j
  simp [partialTraceRight, Finset.sum_sub_distrib]

/-- The fixed-marginal upper bound holds in every finite system dimension.
The projection subtraction estimate is the projection case of Regula–Lami–Datta,
[Lemma 6, equation (56)](https://arxiv.org/html/2501.12447v5#S6.Thmlemma6),
with the leakage as the discarded mass. -/
theorem general_upper_bound (a : E → ℂ) (ha : star a ⬝ᵥ a = 1)
    (X : DensityState (S × E)) :
    let e := leakage a X
    distance a ha X ≤ (e + Real.sqrt (4 * e - 3 * e ^ 2)) / 2 := by
  let A := CStarMatrix.ofMatrix.symm X.val
  let P : Matrix (S × E) (S × E) ℂ := retained a
  let Q : Matrix (S × E) (S × E) ℂ := 1 - P
  let p := LabelResetBandwidth.pure a
  let B := partialTraceRight (Q * A * Q)
  have hp : p.PosSemidef := posSemidef_vecMulVec_self_star a
  have hA : A.PosSemidef := density_posSemidef X
  have hP : P.IsHermitian := ((PosSemidef.one (n := S)).kronecker hp).isHermitian
  have hPP : P * P = P := retained_square a ha
  have hQ : Q.IsHermitian := isHermitian_one.sub hP
  have hQQ : Q * Q = Q := by dsimp [Q]; noncomm_ring [hPP]
  have hc := retained_compression a ha A
  change P * A * P = partialTraceRight (P * A * P) ⊗ₖ p at hc
  have hPcycle (M : Matrix (S × E) (S × E) ℂ) :
      partialTraceRight (P * M) = partialTraceRight (M * P) :=
    partialTraceRight_cycle p M
  have hcross : partialTraceRight (A * P + P * A) =
      partialTraceRight (P * A * P + P * A * P) := by
    have h1 : partialTraceRight (P * A * P) = partialTraceRight (A * P) := by
      rw [Matrix.mul_assoc P A P, hPcycle,
        Matrix.mul_assoc, hPP]
    rw [partialTraceRight_add, partialTraceRight_add, h1, hPcycle A]
  have hmarg : partialTraceRight A = partialTraceRight (P * A * P) + B := by
    have hsplit : Q * A * Q = A - (A * P + P * A) + P * A * P := by
      dsimp [Q]
      noncomm_ring
    change partialTraceRight A = partialTraceRight (P * A * P) + partialTraceRight (Q * A * Q)
    rw [hsplit, partialTraceRight_add, partialTraceRight_sub, hcross,
      partialTraceRight_add]
    abel
  have hD : A - partialTraceRight A ⊗ₖ p = (A - P * A * P) + -(B ⊗ₖ p) := by
    rw [hmarg, add_kronecker, ← hc]
    abel
  have hB : B.PosSemidef := partialTraceRight_posSemidef
    (by simpa only [hQ.eq] using hA.conjTranspose_mul_mul_same Q)
  have hBnorm : traceNorm (B ⊗ₖ p) = leakage a X := by
    have h := congrArg Complex.re (traceNorm_of_posSemidef (hB.kronecker hp))
    change traceNorm (B ⊗ₖ p) = (B ⊗ₖ p).trace.re at h
    rw [Matrix.trace_kronecker, LabelResetBandwidth.trace_pure a ha, mul_one] at h
    change traceNorm (B ⊗ₖ p) = (partialTraceRight (Q * A * Q)).trace.re at h
    rw [trace_partialTraceRight, trace_compress Q A hQQ] at h
    exact h
  have hnorm := traceNorm_add_le (A - P * A * P) (-(B ⊗ₖ p))
  rw [traceNorm_neg, hBnorm, ← hD] at hnorm
  have hproj := projection_subtraction_bound A P hA X.prop.2 hP hPP
  change traceNorm (A - P * A * P) ≤
    Real.sqrt (4 * leakage a X - 3 * leakage a X ^ 2) at hproj
  change traceNorm (A - partialTraceRight A ⊗ₖ p) / 2 ≤ _
  linarith only [hnorm, hproj]

private abbrev liftScalar (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Unit × Fin 2) (Unit × Fin 2) ℂ :=
  M.submatrix Prod.snd Prod.snd

private theorem trace_liftScalar (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (liftScalar M).trace = M.trace := by
  simp [Matrix.trace, Fintype.sum_prod_type]

private theorem traceNorm_liftScalar (M : Matrix (Fin 2) (Fin 2) ℂ) :
    traceNorm (liftScalar M) = traceNorm M := by
  let V : Matrix (Unit × Fin 2) (Fin 2) ℂ := fun i j => (1 : Matrix (Fin 2) (Fin 2) ℂ) i.2 j
  have hV : Vᴴ * V = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_apply]
    simp [V, Matrix.one_apply, apply_ite (star : ℂ → ℂ), eq_comm]
  have hv : V * M * Vᴴ = liftScalar M := by
    ext i j
    have hl (k : Fin 2) : (V * M) i k = M i.2 k := by
      rw [Matrix.mul_apply]
      simp [V, Matrix.one_apply, ite_mul]
    rw [Matrix.mul_apply]
    simp only [hl, Matrix.conjTranspose_apply]
    simp [V, Matrix.one_apply, apply_ite (star : ℂ → ℂ), mul_ite]
  rw [← hv, traceNorm_isometry V hV]

private theorem scalar_readouts (ha : star (![1, 0] : Fin 2 → ℂ) ⬝ᵥ ![1, 0] = 1)
    (X : DensityState (Unit × Fin 2)) :
    let M := (CStarMatrix.ofMatrix.symm X.val).submatrix
      (fun j : Fin 2 => ((), j)) (fun j : Fin 2 => ((), j))
    leakage ![1, 0] X = (M 1 1).re ∧
      distance ![1, 0] ha X = traceNorm (M - !![1, 0; 0, 0]) / 2 := by
  let A := CStarMatrix.ofMatrix.symm X.val
  let M := A.submatrix (fun j : Fin 2 => ((), j)) (fun j : Fin 2 => ((), j))
  let p : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  have hp : LabelResetBandwidth.pure (![1, 0] : Fin 2 → ℂ) = p := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LabelResetBandwidth.pure, p]
  have hP : (retained ![1, 0] : Matrix (Unit × Fin 2) (Unit × Fin 2) ℂ) = liftScalar p := by
    ext ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩
    simp [retained, hp]
  have hA : A = liftScalar M := by
    ext ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩
    rfl
  have ht : partialTraceRight A = 1 := by
    ext ⟨⟩ ⟨⟩
    have hc : (partialTraceRight A).trace = 1 := (trace_partialTraceRight A).trans X.prop.2
    simpa [Matrix.trace] using hc
  constructor
  · change ((1 - retained ![1, 0]) * A).trace.re = (M 1 1).re
    rw [hP, hA]
    have hmul : (1 - liftScalar p) * liftScalar M = liftScalar ((1 - p) * M) := by
      ext ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sub_apply, Matrix.one_apply]
    rw [hmul, trace_liftScalar, Matrix.trace_fin_two]
    simp [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_two, p]
  · change traceNorm (A - partialTraceRight A ⊗ₖ LabelResetBandwidth.pure ![1, 0]) / 2 = _
    have hR : (1 : Matrix Unit Unit ℂ) ⊗ₖ LabelResetBandwidth.pure (![1, 0] : Fin 2 → ℂ) =
        liftScalar p := hP
    rw [ht, hR, hA]
    change traceNorm (liftScalar (M - p)) / 2 = _
    rw [traceNorm_liftScalar]

/-- The exact set of jointly attainable coordinates for a scalar system and a
two-level environment with reference vector equal to its first basis vector. -/
theorem scalar_two_level_region
    (ha : star (![1, 0] : Fin 2 → ℂ) ⬝ᵥ ![1, 0] = 1) (e d : ℝ) :
    (∃ X : DensityState (Unit × Fin 2), leakage ![1, 0] X = e ∧
      distance ![1, 0] ha X = d) ↔
    0 ≤ e ∧ e ≤ 1 ∧ e ≤ d ∧ d ≤ Real.sqrt e := by
  let p : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  have hp : p.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [p]
  constructor
  · rintro ⟨X, he, hd⟩
    obtain ⟨he0, he1, hed, _⟩ := lower_endpoint ![1, 0] ha X
    rw [he] at he0 he1 hed
    rw [hd] at hed
    refine ⟨he0, he1, hed, ?_⟩
    let A := CStarMatrix.ofMatrix.symm X.val
    let M := A.submatrix (fun j : Fin 2 => ((), j)) (fun j : Fin 2 => ((), j))
    have hA : A = liftScalar M := by
      ext ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩
      rfl
    have hpos := (density_posSemidef X).submatrix (fun j : Fin 2 => ((), j))
    have ht : M.trace = 1 := by rw [← trace_liftScalar, ← hA]; exact X.prop.2
    have h11 : (M 1 1).re = e := (scalar_readouts ha X).1.symm.trans he
    have hδ : traceNorm (M - p) / 2 = d := (scalar_readouts ha X).2.symm.trans hd
    have hdet : (M - p).det.re = M.det.re - e := by
      have hm : (M - p).det = M.det - M 1 1 := by
        simp [Matrix.det_fin_two, p, Matrix.sub_apply]; ring
      rw [hm, Complex.sub_re, h11]
    have htr : (M - p).trace.re = 0 := by
      simp [Matrix.trace_sub, ht, Matrix.trace_fin_two, p]
    have hdet0 : 0 ≤ M.det.re := by
      rw [det_re_fin_two_eig hpos.isHermitian]
      exact mul_nonneg (hpos.eigenvalues_nonneg 0) (hpos.eigenvalues_nonneg 1)
    have hdet' : (M - p).det.re ≤ 0 := by
      rw [det_re_fin_two_eig (hpos.isHermitian.sub hp)]
      have hz := trace_re_fin_two_eig (hpos.isHermitian.sub hp)
      rw [htr] at hz
      have hy : (hpos.isHermitian.sub hp).eigenvalues 1 =
          -(hpos.isHermitian.sub hp).eigenvalues 0 := by linarith
      rw [hy]
      nlinarith [sq_nonneg ((hpos.isHermitian.sub hp).eigenvalues 0)]
    have hn := traceNorm_sq_fin_two (hpos.isHermitian.sub hp) hdet'
    rw [htr, hdet] at hn
    have hn' : traceNorm (M - p) = 2 * d := by linarith
    rw [hn'] at hn
    have hds : d ^ 2 ≤ e := by nlinarith only [hn, hdet0]
    apply (sq_le_sq₀ (he0.trans hed) (Real.sqrt_nonneg e)).mp
    rwa [Real.sq_sqrt he0]
  · rintro ⟨he0, he1, hed, hd⟩
    have hd0 : 0 ≤ d := he0.trans hed
    have hlow := (sq_le_sq₀ he0 hd0).mpr hed
    have hupp := (sq_le_sq₀ hd0 (Real.sqrt_nonneg e)).mpr hd
    rw [Real.sq_sqrt he0] at hupp
    let c := Real.sqrt (d ^ 2 - e ^ 2)
    have hc : c ^ 2 = d ^ 2 - e ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hlow)
    let M : Matrix (Fin 2) (Fin 2) ℂ := !![↑(1 - e), ↑c; ↑c, ↑e]
    have hM : M.IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [M]
    have ht : M.trace = 1 := by
      rw [Matrix.trace_fin_two]
      simp [M]
    have hdet : M.det.re = e - d ^ 2 := by
      simp [Matrix.det_fin_two, M, Complex.mul_re, Complex.sub_re]
      nlinarith only [hc]
    have hpos : M.PosSemidef := psd_fin_two hM (by simp [ht]) (by rw [hdet]; linarith)
    let X : DensityState (Unit × Fin 2) :=
      ⟨CStarMatrix.ofMatrix (liftScalar M),
        map_nonneg CStarMatrix.ofMatrixStarAlgEquiv (hpos.submatrix Prod.snd).nonneg,
        (trace_liftScalar M).trans ht⟩
    have hdet' : (M - p).det.re = -d ^ 2 := by
      simp [Matrix.det_fin_two, M, p, Complex.mul_re, Complex.sub_re]
      nlinarith only [hc]
    have htr : (M - p).trace.re = 0 := by
      simp [Matrix.trace_sub, ht, Matrix.trace_fin_two, p]
    have hn := traceNorm_sq_fin_two (hM.sub hp) (by rw [hdet']; exact neg_nonpos.mpr (sq_nonneg d))
    rw [htr, hdet'] at hn
    obtain ⟨hel, hdist⟩ := scalar_readouts ha X
    change leakage ![1, 0] X = (M 1 1).re at hel
    change distance ![1, 0] ha X = traceNorm (M - p) / 2 at hdist
    refine ⟨X, hel.trans (by simp [M]), hdist.trans ?_⟩
    have hnorm : traceNorm (M - p) = 2 * d := by
      apply (sq_eq_sq₀ (traceNorm_nonneg _) (by positivity)).mp
      nlinarith
    rw [hnorm]
    ring

example : ∃ X : DensityState (Unit × Fin 2), leakage ![1, 0] X = 1 / 4 ∧
    distance ![1, 0] (by norm_num [dotProduct, Fin.sum_univ_two]) X = 1 / 2 := by
  apply (scalar_two_level_region (by norm_num [dotProduct, Fin.sum_univ_two]) _ _).mpr
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  norm_num

end

end D5.S3.Quantum.Decoherence.FixedMarginalTraceDistance
