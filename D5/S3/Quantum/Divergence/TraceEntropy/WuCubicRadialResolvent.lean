/- GID: D5/S3/Quantum/Divergence/TraceEntropy/WuCubicRadialResolvent
   generality: G
   mirror-B: D5/B/S3/Quantum/Divergence/TraceEntropy/WuCubicRadialResolvent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Radial cubic entropy variation and dimension-free resolvent product estimates. -/

import D5.S3.Quantum.Analysis.RefinedBMV.NearScalar.Commutator
import D5.S3.Divergence.LogDerivTrace
import D5.S3.Quantum.Divergence.TraceEntropyCalculus
import D5.S3.Quantum.Divergence.UmegakiRareFlagBKM

/-! The finite-matrix resolvent estimates in §1 of the Wu cubic radial proof. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

namespace D5.S3.Quantum.Divergence.TraceEntropy.WuCubicRadialResolvent

open D5.S3.Quantum.GNSMatrix (frobenius_norm_sq_eq_trace)
open D5.S3.Quantum.Analysis.RefinedBMVNearScalarCommutator (frobenius_mul_le_op)

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℂ

private abbrev inBasis (U : Matrix.unitaryGroup n ℂ) : Mat ≃⋆ₐ[ℂ] Mat :=
  (Unitary.conjStarAlgAut ℂ Mat U).symm

private theorem trace_inBasis (U : Matrix.unitaryGroup n ℂ) (X : Mat) :
    (inBasis U X).trace = X.trace := by
  rw [inBasis, Unitary.conjStarAlgAut_symm_apply]
  exact Matrix.trace_units_conj' (Unitary.toUnits U) X

open scoped Matrix.Norms.Frobenius in
private theorem norm_sq_inBasis (U : Matrix.unitaryGroup n ℂ) (X : Mat) :
    ‖inBasis U X‖ ^ 2 = ‖X‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace,
    ← show inBasis U Xᴴ = (inBasis U X)ᴴ from map_star (inBasis U) X,
    ← map_mul, trace_inBasis]

private theorem posSemidef_inBasis (U : Matrix.unitaryGroup n ℂ) {X : Mat}
    (hX : X.PosSemidef) : (inBasis U X).PosSemidef := by
  rw [inBasis, Unitary.conjStarAlgAut_symm_apply]
  exact hX.conjTranspose_mul_mul_same (U : Mat)

private theorem inBasis_real_smul (U : Matrix.unitaryGroup n ℂ) (r : ℝ) (X : Mat) :
    inBasis U (r • X) = r • inBasis U X := by
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]

private theorem inBasis_self {W : Mat} (hW : W.IsHermitian) :
    inBasis hW.eigenvectorUnitary W = diagonal (fun i => (hW.eigenvalues i : ℂ)) := by
  rw [inBasis, Unitary.conjStarAlgAut_symm]
  exact hW.conjStarAlgAut_star_eigenvectorUnitary

section Frobenius

open scoped Matrix.Norms.Frobenius

local notation "opNorm" =>
  fun X : Matrix n n ℂ => ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) X‖

private theorem norm_sq_columns (X : Mat) :
    ‖X‖ ^ 2 = ∑ j, ∑ i, ‖X i j‖ ^ 2 := by
  change ‖WithLp.toLp 2 (fun i => WithLp.toLp 2 (X i))‖ ^ 2 = _
  simp only [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_comm

omit [DecidableEq n] in
private theorem square_diag_eq_column (X : Mat) (hX : X.IsHermitian) (i : n) :
    ((X * X) i i).re = ∑ j, ‖X j i‖ ^ 2 := by
  have hmul : X * X = Xᴴ * X := by rw [hX.eq]
  rw [hmul]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
    Complex.conj_mul', Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re]

omit [DecidableEq n] in
private theorem sq_re_diag_le_square_diag (X : Mat) (hX : X.IsHermitian) (i : n) :
    (X i i).re ^ 2 ≤ ((X * X) i i).re := by
  rw [square_diag_eq_column X hX]
  have hre : ((X i i).re : ℂ) = X i i := by
    have him : (X i i).im = 0 := by
      have h := congrArg Complex.im (hX.apply i i)
      simp only [RCLike.star_def, Complex.conj_im] at h
      linarith
    apply Complex.ext <;> simp [him]
  have hsingle : ‖X i i‖ ^ 2 ≤ ∑ j, ‖X j i‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖X j i‖ ^ 2)
      (fun j _ => sq_nonneg ‖X j i‖) (Finset.mem_univ i)
  rwa [← hre, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hsingle

private theorem norm_sq_mul_real_diagonal (X : Mat) (w : n → ℝ) :
    ‖X * diagonal (fun i => (w i : ℂ))‖ ^ 2 =
      ∑ i, w i ^ 2 * ∑ j, ‖X j i‖ ^ 2 := by
  rw [norm_sq_columns]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.mul_diagonal, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  exact mul_comm _ _

private theorem norm_sq_real_diagonal (w : n → ℝ) :
    ‖(diagonal (fun i => (w i : ℂ)) : Mat)‖ ^ 2 = ∑ i, w i ^ 2 := by
  rw [norm_sq_columns]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · intro j _ hj
    simp [Matrix.diagonal_apply_ne _ hj]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- The two Loewner bounds absorb the resolvent weight in the Frobenius square.
The eigenvalues of `W` may have either sign. -/
theorem resolvent_weight_absorption (A W : Mat) (hA : A.IsHermitian) (hW : W.IsHermitian)
    {t ε : ℝ}
    (hLower : -(ε • A) ≤ t • W) (hUpper : t • W ≤ ε • A) :
    t ^ 2 * ‖W ^ 2‖ ^ 2 ≤ ε ^ 2 * ‖A * W‖ ^ 2 := by
  let U := hW.eigenvectorUnitary
  let B := inBasis U A
  let w := hW.eigenvalues
  let D : Mat := diagonal (fun i => (w i : ℂ))
  have hD : inBasis U W = D := inBasis_self hW
  have hB : B.IsHermitian := by
    change (inBasis U A)ᴴ = inBasis U A
    rw [← show inBasis U Aᴴ = (inBasis U A)ᴴ from map_star (inBasis U) A, hA.eq]
  have hL : (t • D - -(ε • B)).PosSemidef := by
    simpa only [map_sub, map_neg, inBasis_real_smul, hD, B] using
      posSemidef_inBasis U (Matrix.le_iff.mp hLower)
  have hU : (ε • B - t • D).PosSemidef := by
    simpa only [map_sub, inBasis_real_smul, hD, B] using
      posSemidef_inBasis U (Matrix.le_iff.mp hUpper)
  have hInterval (i : n) : |t * w i| ≤ ε * (B i i).re := by
    have hlo := (Complex.nonneg_iff.mp (hL.diag_nonneg (i := i))).1
    have hup := (Complex.nonneg_iff.mp (hU.diag_nonneg (i := i))).1
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Complex.sub_re,
      Complex.neg_re, Complex.smul_re, smul_eq_mul,
      D, Matrix.diagonal_apply_eq, Complex.ofReal_re] at hlo hup
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hDsq : D ^ 2 = diagonal (fun i => ((w i ^ 2 : ℝ) : ℂ)) := by
    simp only [D, pow_two, Matrix.diagonal_mul_diagonal, Complex.ofReal_mul]
  have hWnorm : ‖W ^ 2‖ ^ 2 = ∑ i, (w i ^ 2) ^ 2 := by
    rw [← norm_sq_inBasis U (W ^ 2), map_pow, hD, hDsq, norm_sq_real_diagonal]
  have hAWnorm : ‖A * W‖ ^ 2 = ∑ i, w i ^ 2 * ((B * B) i i).re := by
    rw [← norm_sq_inBasis U (A * W), map_mul, hD]
    change ‖B * D‖ ^ 2 = _
    simp only [D, norm_sq_mul_real_diagonal, square_diag_eq_column B hB]
  rw [hWnorm, hAWnorm, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hdiag := sq_re_diag_le_square_diag B hB i
  have hi := hInterval i
  have hs : (t * w i) ^ 2 ≤ (ε * (B i i).re) ^ 2 := by
    have h := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hi)).mpr hi
    simpa only [sq_abs] using h
  calc
    t ^ 2 * (w i ^ 2) ^ 2 = w i ^ 2 * (t * w i) ^ 2 := by ring
    _ ≤ w i ^ 2 * (ε * (B i i).re) ^ 2 :=
      mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = (ε ^ 2 * w i ^ 2) * (B i i).re ^ 2 := by ring
    _ ≤ (ε ^ 2 * w i ^ 2) * ((B * B) i i).re := by gcongr
    _ = ε ^ 2 * (w i ^ 2 * ((B * B) i i).re) := by ring

/-- The two mixed products with `P = A + t I` have the same dimension-free
Frobenius bound. The smallness condition on `W` uses the L2 operator norm. -/
theorem resolvent_product_bounds (A W : Mat) (hA : A.IsHermitian) (hW : W.IsHermitian)
    {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 ≤ ε)
    (hLower : -(ε • A) ≤ t • W) (hUpper : t • W ≤ ε • A)
    (hOp : opNorm W ≤ ε) :
    ‖(A + t • 1) * W ^ 2‖ ≤ 2 * ε * ‖A * W‖ ∧
      ‖W * (A + t • 1) * W‖ ≤ 2 * ε * ‖A * W‖ := by
  let := Matrix.frobeniusNormSMulClass (m := n) (n := n) (R := ℝ) (α := ℂ)
  have htW : t * ‖W ^ 2‖ ≤ ε * ‖A * W‖ := by
    apply (sq_le_sq₀ (mul_nonneg ht (norm_nonneg _))
      (mul_nonneg hε (norm_nonneg _))).mp
    simpa only [mul_pow] using resolvent_weight_absorption A W hA hW hLower hUpper
  have hright : ‖A * W ^ 2‖ ≤ ε * ‖A * W‖ := by
    rw [pow_two, ← mul_assoc, ← Matrix.frobenius_norm_conjTranspose ((A * W) * W),
      Matrix.conjTranspose_mul, hW.eq]
    exact (frobenius_mul_le_op W (A * W)ᴴ).trans (by
      rw [Matrix.frobenius_norm_conjTranspose]
      exact mul_le_mul_of_nonneg_right hOp (norm_nonneg _))
  have hleft : ‖W * A * W‖ ≤ ε * ‖A * W‖ := by
    rw [mul_assoc]
    exact (frobenius_mul_le_op W (A * W)).trans
      (mul_le_mul_of_nonneg_right hOp (norm_nonneg _))
  have htNorm : ‖t • W ^ 2‖ = t * ‖W ^ 2‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  have hp : (A + t • 1) * W ^ 2 = A * W ^ 2 + t • W ^ 2 := by
    simp only [add_mul, Matrix.smul_mul, one_mul]
  have hwp : W * (A + t • 1) * W = W * A * W + t • W ^ 2 := by
    simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, pow_two]
  constructor
  · rw [hp]
    calc
      _ ≤ ‖A * W ^ 2‖ + ‖t • W ^ 2‖ := norm_add_le _ _
      _ ≤ 2 * ε * ‖A * W‖ := by rw [htNorm]; linarith
  · rw [hwp]
    calc
      _ ≤ ‖W * A * W‖ + ‖t • W ^ 2‖ := norm_add_le _ _
      _ ≤ 2 * ε * ‖A * W‖ := by rw [htNorm]; linarith

end Frobenius

private theorem cubic_polynomial (A P W : Mat) (u : ℝ) (hPA : P * A = A * P) :
    (A + u • (W * P)) ^ 2 * W +
        (A + u • (W * P)) * W * (A + u • (P * W)) +
        W * (A + u • (P * W)) ^ 2 =
      (A ^ 2 * W + A * W * A + W * A ^ 2) +
        u • ((2 : ℕ) • (A * W * P * W + W * P * W * A) +
          (2 : ℕ) • (W * P * A * W)) +
        (u ^ 2) • ((3 : ℕ) • (W * P * W * P * W)) := by
  have hAPW : A * (P * W) = P * (A * W) := by
    rw [← mul_assoc A P W, ← mul_assoc P A W, hPA]
  have hThree (X : Mat) : (3 : ℕ) • X = X + X + X := by
    rw [show (3 : ℕ) = 2 + 1 by decide, add_nsmul, one_nsmul, two_nsmul]
  simp only [pow_two, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
    smul_smul, hThree, two_nsmul, mul_assoc, hAPW]
  abel

/-- Conjugate the exact cube variation by the half-resolvent. Here
`S` and `T` are inverse factors and `T * T = A + t I`. -/
theorem radial_cube_variation (A Y S T : Mat) (t u : ℝ)
    (hST : S * T = 1) (hTS : T * S = 1) (hP : T * T = A + t • 1) :
    let N := A + u • Y
    let P := A + t • (1 : Mat)
    let W := S * Y * S
    S * (N ^ 2 * Y + N * Y * N + Y * N ^ 2) * S =
      (A ^ 2 * W + A * W * A + W * A ^ 2) +
        u • ((2 : ℕ) • (A * W * P * W + W * P * W * A) +
          (2 : ℕ) • (W * P * A * W)) +
        (u ^ 2) • ((3 : ℕ) • (W * P * W * P * W)) := by
  let N := A + u • Y
  let P := A + t • (1 : Mat)
  let W := S * Y * S
  change S * (N ^ 2 * Y + N * Y * N + Y * N ^ 2) * S =
    (A ^ 2 * W + A * W * A + W * A ^ 2) +
      u • ((2 : ℕ) • (A * W * P * W + W * P * W * A) +
        (2 : ℕ) • (W * P * A * W)) +
      (u ^ 2) • ((3 : ℕ) • (W * P * W * P * W))
  have hA : A = T * T - t • 1 := by rw [hP, add_sub_cancel_right]
  have commutes (X : Mat) (hX : X * (T * T) = (T * T) * X) : X * A = A * X :=
    calc
      X * A = X * (T * T - t • 1) := congrArg (fun Z => X * Z) hA
      _ = (T * T - t • 1) * X := by
        simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, hX]
      _ = A * X := congrArg (fun Z => Z * X) hA.symm
  have hSA : S * A = A * S := commutes S (by
    rw [← mul_assoc S T T, hST, mul_assoc T T S, hTS, one_mul, mul_one])
  have hTA : T * A = A * T := commutes T (mul_assoc T T T).symm
  have hPA : P * A = A * P := by
    simp only [P, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  have hLY : S * Y * T = W * P := by
    change S * Y * T = (S * Y * S) * (A + t • 1)
    rw [← hP]
    simp only [mul_assoc]
    rw [← mul_assoc S T T, hST, one_mul]
  have hRY : T * Y * S = P * W := by
    change T * Y * S = (A + t • 1) * (S * Y * S)
    rw [← hP]
    calc
      _ = (T * (T * S)) * Y * S := by rw [hTS, mul_one]
      _ = _ := by simp only [mul_assoc]
  have hL : S * N * T = A + u • (W * P) := by
    have hBase : S * A * T = A := by rw [hSA, mul_assoc, hST, mul_one]
    simp only [N, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, hBase, hLY]
  have hR : T * N * S = A + u • (P * W) := by
    have hBase : T * A * S = A := by rw [hTA, mul_assoc, hTS, mul_one]
    simp only [N, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, hBase, hRY]
  calc
    _ = (S * N * T) ^ 2 * W + (S * N * T) * W * (T * N * S) +
          W * (T * N * S) ^ 2 := by
      simp only [W, pow_two, add_mul, mul_add, mul_assoc]
      simp only [← mul_assoc T S, ← mul_assoc S T, hST, hTS, one_mul]
    _ = _ := by rw [hL, hR]; exact cubic_polynomial A P W u hPA

section Derivative

open scoped Matrix.Norms.L2Operator
open Filter

private theorem log_cube {A : Mat} (hA : A.IsHermitian) :
    cfc Real.log (A ^ 3) = (3 : ℝ) • cfc Real.log A := by
  have hc (f : ℝ → ℝ) := A.finite_real_spectrum.continuousOn f
  have hp : ContinuousOn Real.log ((fun x : ℝ => x ^ 3) '' spectrum ℝ A) :=
    (A.finite_real_spectrum.image _).continuousOn _
  rw [← cfc_comp_pow Real.log 3 A hp hA.isSelfAdjoint, ← cfc_const_mul 3 Real.log A (hc _)]
  exact cfc_congr (fun z _ => by simpa only [Nat.cast_ofNat] using Real.log_pow z 3)

/-- The radial derivative of the unnormalized relative entropy of the cubes.
The trace of the cube variation from differentiating trace entropy cancels
the derivative of the mass term. -/
theorem hasDerivAt_radial_trace_entropy (A Y : Mat) (hA : A.IsHermitian)
    (hY : Y.IsHermitian) (u : ℝ) (hN : (A + u • Y).PosDef) :
    let M := fun v : ℝ => A + v • Y
    let N := M u
    let V := N ^ 2 * Y + N * Y * N + Y * N ^ 2
    HasDerivAt
      (fun v => ((M v) ^ 3 * cfc Real.log ((M v) ^ 3)).trace.re -
        ((M v) ^ 3 * cfc Real.log (A ^ 3)).trace.re -
        ((M v) ^ 3).trace.re + (A ^ 3).trace.re)
      (3 * (V * (cfc Real.log N - cfc Real.log A)).trace.re) u := by
  let M := fun v : ℝ => A + v • Y
  let N := M u
  let V := N ^ 2 * Y + N * Y * N + Y * N ^ 2
  change HasDerivAt
    (fun v => ((M v) ^ 3 * cfc Real.log ((M v) ^ 3)).trace.re -
      ((M v) ^ 3 * cfc Real.log (A ^ 3)).trace.re -
      ((M v) ^ 3).trace.re + (A ^ 3).trace.re)
    (3 * (V * (cfc Real.log N - cfc Real.log A)).trace.re) u
  have hM : HasDerivAt M Y u := by
    simpa only [M, one_smul, id_eq] using ((hasDerivAt_id u).smul_const Y).const_add A
  have hCube : HasDerivAt (fun v => (M v) ^ 3) V u := by
    convert (hM.fun_mul hM).fun_mul hM using 1 <;>
      simp only [V, N, show (3 : ℕ) = 2 + 1 by decide, pow_succ, pow_zero, one_mul]
    all_goals noncomm_ring
  have hHerm (v : ℝ) : (M v).IsHermitian :=
    hA.add (hY.smul (star_trivial v))
  have hCubePos : (N ^ 3).PosDef :=
    ((hN.posSemidef.pow 3).posDef_iff_isUnit).mpr (hN.isUnit.pow 3)
  have hLog := D5.S3.Quantum.Divergence.TraceEntropyCalculus.hasDerivAt_trace_mul_log
    (fun v => (M v) ^ 3) V u hCube
    (Eventually.of_forall fun v => (hHerm v).pow 3) hCubePos
  let Tr : Mat →L[ℝ] ℝ :=
    Complex.reCLM.comp (Matrix.traceLinearMap n ℝ ℂ).toContinuousLinearMap
  have hRef : HasDerivAt (fun v => ((M v) ^ 3 * cfc Real.log (A ^ 3)).trace.re)
      (V * cfc Real.log (A ^ 3)).trace.re u :=
    Tr.hasFDerivAt.comp_hasDerivAt u (hCube.mul_const _)
  have hMass : HasDerivAt (fun v => ((M v) ^ 3).trace.re) V.trace.re u :=
    Tr.hasFDerivAt.comp_hasDerivAt u hCube
  have h := (((hLog.fun_sub hRef).fun_sub hMass).add_const (A ^ 3).trace.re)
  have hCancel :
      (V * (cfc Real.log (N ^ 3) + 1)).trace.re -
        (V * cfc Real.log (A ^ 3)).trace.re - V.trace.re =
      3 * (V * (cfc Real.log N - cfc Real.log A)).trace.re := by
    have hNH : N.IsHermitian := hHerm u
    rw [log_cube hNH, log_cube hA]
    simp only [mul_add, mul_one, mul_sub, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re, Complex.smul_re,
      smul_eq_mul]
    ring
  change HasDerivAt _ ((V * (cfc Real.log (N ^ 3) + 1)).trace.re -
    (V * cfc Real.log (A ^ 3)).trace.re - V.trace.re) u at h
  rw [hCancel] at h
  exact h

end Derivative

/-- The exact complex trace coefficient at the base of the radial path.
Its summands use the unnormalized Frobenius entry weights in an eigenbasis of
`A`. The resolvent factors remain valid when eigenvalues coincide. -/
theorem radial_trace_resolvent_coefficient (A Y : Mat) (hA : A.PosDef)
    (hY : Y.IsHermitian) (t : ℝ) (ht : 0 ≤ t) :
    let R := (A + t • (1 : Mat))⁻¹
    let a := hA.isHermitian.eigenvalues
    let Z := (Unitary.conjStarAlgAut ℂ Mat hA.isHermitian.eigenvectorUnitary).symm Y
    ((A ^ 2 * Y + A * Y * A + Y * A ^ 2) * (R * Y * R)).trace.re =
      ∑ i, ∑ j, ((a i ^ 2 + a i * a j + a j ^ 2) /
        ((a i + t) * (a j + t))) * ‖Z i j‖ ^ 2 := by
  let U := hA.isHermitian.eigenvectorUnitary
  let a := hA.isHermitian.eigenvalues
  let R := (A + t • (1 : Mat))⁻¹
  let Z := inBasis U Y
  let D : Mat := diagonal (fun i => (a i : ℂ))
  let E : Mat := diagonal (fun i => (((a i + t)⁻¹ : ℝ) : ℂ))
  have hD : inBasis U A = D := inBasis_self hA.isHermitian
  have hR : inBasis U R = E := by
    change inBasis U ((A + t • (1 : Mat))⁻¹) = E
    rw [D5.S3.Divergence.LogDerivTrace.resolvent_eq_spectral A hA t ht,
      inBasis, Unitary.conjStarAlgAut_symm_apply]
    let B : Mat := U
    change Bᴴ * (B * diagonal (fun i => ((a i + t : ℝ) : ℂ)⁻¹) * Bᴴ) * B = E
    have hB : Bᴴ * B = 1 := Unitary.coe_star_mul_self U
    calc
      _ = (Bᴴ * B) * diagonal (fun i => ((a i + t : ℝ) : ℂ)⁻¹) * (Bᴴ * B) := by
        noncomm_ring
      _ = E := by simp only [hB, one_mul, mul_one, E, Complex.ofReal_inv]
  have hZ : Z.IsHermitian := by
    change (inBasis U Y)ᴴ = inBasis U Y
    rw [← show inBasis U Yᴴ = (inBasis U Y)ᴴ from map_star (inBasis U) Y, hY.eq]
  have hFramedY : inBasis U Y = Z := rfl
  let Q := D ^ 2 * Z + D * Z * D + Z * D ^ 2
  let K := E * Z * E
  have hQ (i j : n) :
      Q i j = ((a i ^ 2 + a i * a j + a j ^ 2 : ℝ) : ℂ) * Z i j := by
    simp only [Q, D, pow_two, Matrix.diagonal_mul_diagonal, Matrix.add_apply,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  have hK (i j : n) :
      K i j = (((a i + t)⁻¹ * (a j + t)⁻¹ : ℝ) : ℂ) * Z i j := by
    simp only [K, E, Matrix.diagonal_mul, Matrix.mul_diagonal, Complex.ofReal_mul]
    ring
  change ((A ^ 2 * Y + A * Y * A + Y * A ^ 2) * (R * Y * R)).trace.re =
    ∑ i, ∑ j, ((a i ^ 2 + a i * a j + a j ^ 2) / ((a i + t) * (a j + t))) * ‖Z i j‖ ^ 2
  calc
    _ = (inBasis U ((A ^ 2 * Y + A * Y * A + Y * A ^ 2) * (R * Y * R))).trace.re := by
      rw [trace_inBasis]
    _ = (Q * K).trace.re := by
      simp only [map_mul, map_add, map_pow, hD, hR, hFramedY, Q, K]
    _ = _ := by
      change ((∑ i, ∑ j, Q i j * K j i) : ℂ).re = _
      simp only [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      have hZZ : Z i j * Z j i = ((‖Z i j‖ ^ 2 : ℝ) : ℂ) := by
        calc
          _ = star (Z i j) * Z i j := by rw [hZ.apply j i, mul_comm]
          _ = _ := by rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hQ, hK, mul_mul_mul_comm, hZZ]
      simp only [← Complex.ofReal_mul, Complex.ofReal_re, div_eq_mul_inv, _root_.mul_inv_rev]

open MeasureTheory

/-- Integrability and exact spectral evaluation of the base trace coefficient.
The repeated-eigenvalue factor is the continuous logarithmic divided difference. -/
theorem integral_radial_trace_resolvent_coefficient (A Y : Mat) (hA : A.PosDef)
    (hY : Y.IsHermitian) :
    let J₀ := fun t : ℝ =>
      let R := (A + t • (1 : Mat))⁻¹
      ((A ^ 2 * Y + A * Y * A + Y * A ^ 2) * (R * Y * R)).trace.re
    let a := hA.isHermitian.eigenvalues
    let Z := (Unitary.conjStarAlgAut ℂ Mat hA.isHermitian.eigenvectorUnitary).symm Y
    IntegrableOn J₀ (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0 : ℝ), J₀ t) = ∑ i, ∑ j,
        (a i ^ 2 + a i * a j + a j ^ 2) *
          (if a i = a j then 1 / a i else (Real.log (a i) - Real.log (a j)) / (a i - a j)) *
          ‖Z i j‖ ^ 2 := by
  let J₀ := fun t : ℝ =>
    let R := (A + t • (1 : Mat))⁻¹
    ((A ^ 2 * Y + A * Y * A + Y * A ^ 2) * (R * Y * R)).trace.re
  let a := hA.isHermitian.eigenvalues
  let Z := inBasis hA.isHermitian.eigenvectorUnitary Y
  let g (i j : n) (t : ℝ) :=
    (a i ^ 2 + a i * a j + a j ^ 2) * (1 / ((a i + t) * (a j + t))) * ‖Z i j‖ ^ 2
  have hEq (t : ℝ) (ht : t ∈ Set.Ioi (0 : ℝ)) : J₀ t = ∑ i, ∑ j, g i j t := by
    have ht' : 0 < t := ht
    simpa only [J₀, g, a, Z, inBasis, div_eq_mul_inv, one_mul] using
      radial_trace_resolvent_coefficient A Y hA hY t ht'.le
  have hG (i j : n) : IntegrableOn (g i j) (Set.Ioi 0) :=
    ((D5.S3.Divergence.LogDerivTrace.pairKernel_integrable (a i) (a j)
      (hA.eigenvalues_pos i) (hA.eigenvalues_pos j)).const_mul _).mul_const _
  have hRow (i : n) : IntegrableOn (fun t => ∑ j, g i j t) (Set.Ioi 0) :=
    integrable_finsetSum Finset.univ fun j _ => hG i j
  refine ⟨IntegrableOn.congr_fun (integrable_finsetSum Finset.univ fun i _ => hRow i)
    (fun t ht => (hEq t ht).symm) measurableSet_Ioi, ?_⟩
  calc
    _ = ∫ t in Set.Ioi (0 : ℝ), ∑ i, ∑ j, g i j t :=
      setIntegral_congr_fun measurableSet_Ioi hEq
    _ = ∑ i, ∑ j, ∫ t in Set.Ioi (0 : ℝ), g i j t := by
      rw [integral_finsetSum Finset.univ (fun i _ => hRow i)]
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum Finset.univ fun j _ => hG i j
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [g]
      rw [integral_mul_const, integral_const_mul,
        D5.S3.Quantum.Divergence.UmegakiRareFlagBKM.pair_kernel_eval _ _
          (hA.eigenvalues_pos i) (hA.eigenvalues_pos j)]

end D5.S3.Quantum.Divergence.TraceEntropy.WuCubicRadialResolvent
