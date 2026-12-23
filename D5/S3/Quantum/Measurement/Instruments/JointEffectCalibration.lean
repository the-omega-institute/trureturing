/- GID: D5/S3/Quantum/Measurement/Instruments/JointEffectCalibration
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Instruments/JointEffectCalibration
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive preparation floors bound the squared calibration error of a fixed detector effect. -/

import D5.S3.Weil.ZetaLinear.RankTrace
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Abel

open scoped MatrixOrder ComplexOrder

set_option autoImplicit false

namespace D5.S3.Quantum.Measurement.Instruments.JointEffectCalibration

private theorem squareSub_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E P : Matrix ι ι ℂ} (hE : 0 ≤ E) (hE₁ : E ≤ 1)
    (hP : IsStarProjection P) :
    (E - P) * (E - P) ≤ P * (1 - E) * P + (1 - P) * E * (1 - P) := by
  have hPP : P * P = P := hP.isIdempotentElem.eq
  have hdecomp :
      P * (1 - E) * P + (1 - P) * E * (1 - P) - (E - P) * (E - P) =
        E - E * E := by
    simp only [mul_sub, sub_mul, mul_one, one_mul, hPP]
    abel
  have hcomm : Commute E (1 - E) :=
    (Commute.one_right E).sub_right (Commute.refl E)
  have hdefect : (E - E * E).PosSemidef := by
    apply Matrix.nonneg_iff_posSemidef.mp
    simpa only [mul_sub, mul_one] using
      Commute.mul_nonneg hE (sub_nonneg.mpr hE₁) hcomm
  rw [Matrix.le_iff, hdecomp]
  exact hdefect


private theorem effectCompression_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E P X : Matrix ι ι ℂ} {lam : ℝ}
    (hE : 0 ≤ E) (hE₁ : E ≤ 1) (hP : IsStarProjection P)
    (hLam : 0 < lam) (hFloor : lam • P ≤ X) :
    P * E * P ≤ min 1 ((E * X).trace.re / lam) • P := by
  have hPP : P * P = P := hP.isIdempotentElem.eq
  let r : ℝ := (E * X).trace.re / lam
  change P * E * P ≤ min 1 r • P
  by_cases hCap : 1 ≤ r
  · rw [min_eq_left hCap, one_smul]
    simpa only [mul_one, hPP] using hP.isSelfAdjoint.conjugate_le_conjugate hE₁
  rw [min_eq_right (le_of_not_ge hCap)]
  let B := P * E * P
  have hB : B.PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (hP.isSelfAdjoint.conjugate_nonneg hE)
  have hTrace : B.trace = (E * P).trace := by
    dsimp only [B]
    rw [Matrix.trace_mul_cycle, hPP, Matrix.trace_mul_comm]
  have hSlack := RHLinalg.trace_mul_nonneg_of_posSemidef
    (Matrix.nonneg_iff_posSemidef.mp hE) (Matrix.le_iff.mp hFloor)
  change 0 ≤ (E * (X - lam • P)).trace.re at hSlack
  have hSmulRe (z : ℂ) : (lam • z).re = lam * z.re := RCLike.smul_re lam z
  have hTraceFloor : 0 ≤ (E * X).trace.re - lam * B.trace.re := by
    simpa only [mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
      Complex.sub_re, hSmulRe, ← hTrace] using hSlack
  have hTraceBound : B.trace.re ≤ r :=
    (le_div_iff₀' hLam).mpr (sub_nonneg.mp hTraceFloor)
  have hEigenBound (i : ι) : hB.isHermitian.eigenvalues i ≤ r := by
    apply le_trans _ hTraceBound
    rw [hB.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    exact Finset.single_le_sum (fun j _ => hB.eigenvalues_nonneg j) (Finset.mem_univ i)
  have hDiagOne :
      Matrix.diagonal (fun _ : ι => (r : ℂ)) = r • (1 : Matrix ι ι ℂ) := by
    calc
      _ = Matrix.diagonal (r • (fun _ : ι => (1 : ℂ))) := by
        congr 1
        funext i
        change (r : ℂ) = r • (1 : ℂ)
        rw [RCLike.real_smul_eq_coe_mul, mul_one]
        rfl
      _ = _ := by rw [Matrix.diagonal_smul, Matrix.diagonal_one]
  have hDiag :
      Matrix.diagonal (RCLike.ofReal ∘ hB.isHermitian.eigenvalues) ≤
        (r • (1 : Matrix ι ι ℂ)) := by
    rw [← hDiagOne, Matrix.le_iff, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
    intro i
    exact sub_nonneg.mpr ((RCLike.ofReal_le_ofReal (K := ℂ)).mpr (hEigenBound i))
  let U : Matrix ι ι ℂ := hB.isHermitian.eigenvectorUnitary
  have hUU : U * star U = 1 :=
    Unitary.mul_star_self_of_mem hB.isHermitian.eigenvectorUnitary.property
  have hUpper : B ≤ r • (1 : Matrix ι ι ℂ) := by
    rw [hB.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
    simpa only [Matrix.mul_smul, Matrix.smul_mul, mul_one, hUU] using
      star_right_conjugate_le_conjugate hDiag U
  have hSupported : P * B * P = B := by
    dsimp only [B]
    rw [← mul_assoc P (P * E) P, ← mul_assoc P P E, hPP, mul_assoc (P * E), hPP]
  simpa only [hSupported, Matrix.mul_smul, Matrix.smul_mul, mul_one, hPP] using
    hP.isSelfAdjoint.conjugate_le_conjugate hUpper


/-- Joint calibration bounds the squared detector error in Loewner order.
Zero wrong weights identify the detector effect with the target projection. -/
theorem sq_sub_le_of_joint_calibration
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E P Xplus Xminus : Matrix ι ι ℂ} {lamPlus lamMinus : ℝ}
    (hE : 0 ≤ E) (hE₁ : E ≤ 1) (hP : IsStarProjection P)
    (hLamPlus : 0 < lamPlus) (hLamMinus : 0 < lamMinus)
    (hFloorPlus : lamPlus • P ≤ Xplus) (hFloorMinus : lamMinus • (1 - P) ≤ Xminus) :
    let ePlus := ((1 - E) * Xplus).trace.re
    let eMinus := (E * Xminus).trace.re
    ((E - P) * (E - P) ≤
      min 1 (max (ePlus / lamPlus) (eMinus / lamMinus)) •
        (1 : Matrix ι ι ℂ)) ∧
      (ePlus = 0 → eMinus = 0 → E = P) := by
  dsimp only
  let rPlus := ((1 - E) * Xplus).trace.re / lamPlus
  let rMinus := (E * Xminus).trace.re / lamMinus
  let cap := min 1 (max rPlus rMinus)
  have hPlus : P * (1 - E) * P ≤ cap • P :=
    (effectCompression_le (sub_nonneg.mpr hE₁) (sub_le_self 1 hE)
      hP hLamPlus hFloorPlus).trans
      (smul_le_smul_of_nonneg_right (min_le_min_left 1 (le_max_left rPlus rMinus)) hP.nonneg)
  have hMinus : (1 - P) * E * (1 - P) ≤ cap • (1 - P) :=
    (effectCompression_le hE hE₁ hP.one_sub hLamMinus hFloorMinus).trans
      (smul_le_smul_of_nonneg_right (min_le_min_left 1 (le_max_right rPlus rMinus))
        hP.one_sub.nonneg)
  have hBound : (E - P) * (E - P) ≤ cap • (1 : Matrix ι ι ℂ) := calc
    (E - P) * (E - P) ≤ P * (1 - E) * P + (1 - P) * E * (1 - P) :=
      squareSub_le hE hE₁ hP
    _ ≤ cap • P + cap • (1 - P) := add_le_add hPlus hMinus
    _ = cap • (1 : Matrix ι ι ℂ) := by
      rw [← smul_add, show P + (1 - P) = 1 by abel]

  refine ⟨hBound, ?_⟩
  intro hPlusZero hMinusZero
  have hCapZero : cap = 0 := by
    dsimp [cap, rPlus, rMinus]
    rw [hPlusZero, hMinusZero]
    norm_num
  have hD : (E - P).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp hE).isHermitian.sub hP.isSelfAdjoint
  have hGram : (E - P).conjTranspose * (E - P) = 0 := by
    apply le_antisymm
    · rw [hD.eq]
      simpa only [hCapZero, zero_smul] using hBound
    · exact Matrix.nonneg_iff_posSemidef.mpr
        (Matrix.posSemidef_conjTranspose_mul_self (E - P))
  exact sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    (by rw [hGram, Matrix.trace_zero]))

#print axioms sq_sub_le_of_joint_calibration

end D5.S3.Quantum.Measurement.Instruments.JointEffectCalibration
