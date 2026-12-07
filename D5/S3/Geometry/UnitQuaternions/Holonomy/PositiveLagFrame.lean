/- GID: D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrame
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrame
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Native quarter-turn frame gains and their Frobenius condition. -/

import D5.S3.Geometry.UnitQuaternions.Holonomy.PositiveLagFrameDesign
import D5.S3.Geometry.UnitQuaternions.Holonomy.SingularTangentContinuation.Conditioning

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open D5.S3.Geometry.UnitQuaternions.Holonomy.PositiveLagFrameDesign
open D5.S3.Geometry.UnitQuaternions.Holonomy.SingularTangentContinuation.Kernel
open scoped BigOperators

namespace D5.S3.Geometry.UnitQuaternions.Holonomy.PositiveLagFrame

noncomputable def orientedTurns (A : Frame) : Frame :=
  xQuarterᵀ * A * xQuarter + xQuarter * A * xQuarterᵀ +
  yQuarterᵀ * A * yQuarter + yQuarter * A * yQuarterᵀ +
  zQuarterᵀ * A * zQuarter + zQuarter * A * zQuarterᵀ

noncomputable def pooledResponse (g : ℝ) (A : Frame) : Frame :=
  ((1+g)/2) • A + ((1-g)/12) • orientedTurns A

noncomputable def scalarPart (A : Frame) : Frame := (A.trace/3) • 1
noncomputable def traceFreeDiagonal (A : Frame) : Frame := Matrix.diagonal A.diag - scalarPart A
noncomputable def skewPart (A : Frame) : Frame := (1/2 : ℝ) • (A - Aᵀ)
noncomputable def symmetricOffDiagonal (A : Frame) : Frame :=
  (1/2 : ℝ) • (A+Aᵀ) - Matrix.diagonal A.diag

/-- The actual six oriented turns and the identity have the four stated gains. -/
theorem pooled_response_decomposition (g : ℝ) (A : Frame) :
    pooledResponse g A = scalarPart A + ((1+g)/2) • traceFreeDiagonal A +
      ((2+g)/3) • skewPart A + ((1+2*g)/3) • symmetricOffDiagonal A := by
  ext i j
  have series := congrFun (congrFun (singular_average_eq_read A) i) j
  change ((1/4 : ℝ) • A + (1/8 : ℝ) • orientedTurns A) i j = singularRead A i j at series
  by_cases diag : i = j
  · subst j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply_eq, Matrix.diag_apply, Matrix.one_apply_eq,
      Matrix.transpose_apply, singularRead, ite_true, pooledResponse, scalarPart,
      traceFreeDiagonal, skewPart, symmetricOffDiagonal] at series ⊢
    linear_combination (2*(1-g)/3)*series
  · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply_ne _ diag, Matrix.one_apply_ne diag,
      Matrix.transpose_apply, singularRead, ite_eq_right diag, pooledResponse, scalarPart,
      traceFreeDiagonal, skewPart, symmetricOffDiagonal] at series ⊢
    linear_combination (2*(1-g)/3)*series

open D5.S3.Geometry.UnitQuaternions.Holonomy.SingularTangentContinuation.Conditioning (frameEnergy)

noncomputable def content (a b c d : ℝ) (A : Frame) : Frame :=
  a • scalarPart A + b • traceFreeDiagonal A + c • skewPart A + d • symmetricOffDiagonal A

set_option maxHeartbeats 2000000 in
/-- The four subspaces are orthogonal in the Frobenius energy. -/
theorem frame_energy_decomposition (a b c d : ℝ) (A : Frame) :
    frameEnergy (content a b c d A) = a^2 * frameEnergy (scalarPart A) +
      b^2 * frameEnergy (traceFreeDiagonal A) + c^2 * frameEnergy (skewPart A) +
      d^2 * frameEnergy (symmetricOffDiagonal A) := by
  norm_num [frameEnergy, content, scalarPart, traceFreeDiagonal, skewPart, symmetricOffDiagonal,
    Fin.sum_univ_succ, Matrix.trace, Matrix.diag_apply, Matrix.transpose_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
  ring

private theorem recovers (A : Frame) : content 1 1 1 1 A = A := by
  ext i j
  simp only [content, one_smul, traceFreeDiagonal, skewPart, symmetricOffDiagonal,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

private theorem nonnegativeEnergy (A : Frame) : 0 ≤ frameEnergy A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Sharp Frobenius energy bounds on the closed visibility range, including its singular endpoint. -/
theorem pooled_energy_bounds (g : ℝ) (lower : -(1/2 : ℝ) ≤ g) (upper : g ≤ 1) (A : Frame) :
    ((1+2*g)/3)^2 * frameEnergy A ≤ frameEnergy (pooledResponse g A) ∧
    frameEnergy (pooledResponse g A) ≤ frameEnergy A := by
  have base := frame_energy_decomposition 1 1 1 1 A
  rw [recovers] at base
  norm_num only [one_pow, one_mul] at base
  have response : pooledResponse g A = content 1 ((1+g)/2) ((2+g)/3) ((1+2*g)/3) A := by
    simpa [content] using pooled_response_decomposition g A
  rw [response, frame_energy_decomposition, base]
  have low : 0 ≤ (1+2*g)/3 := by linarith
  have l1 : ((1+2*g)/3)^2 ≤ 1^2 := pow_le_pow_left₀ low (by linarith) _
  have l2 : ((1+2*g)/3)^2 ≤ ((1+g)/2)^2 := pow_le_pow_left₀ low (by linarith) _
  have l3 : ((1+2*g)/3)^2 ≤ ((2+g)/3)^2 := pow_le_pow_left₀ low (by linarith) _
  have u2 : ((1+g)/2)^2 ≤ 1^2 := pow_le_pow_left₀ (by linarith) (by linarith) _
  have u3 : ((2+g)/3)^2 ≤ 1^2 := pow_le_pow_left₀ (by linarith) (by linarith) _
  have energy0 := nonnegativeEnergy (scalarPart A)
  have energy1 := nonnegativeEnergy (traceFreeDiagonal A)
  have energy2 := nonnegativeEnergy (skewPart A)
  have energy3 := nonnegativeEnergy (symmetricOffDiagonal A)
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right l1 energy0,
      mul_le_mul_of_nonneg_right l2 energy1, mul_le_mul_of_nonneg_right l3 energy2]
  · nlinarith only [mul_le_mul_of_nonneg_right u2 energy1,
      mul_le_mul_of_nonneg_right u3 energy2, mul_le_mul_of_nonneg_right l1 energy3]

noncomputable def squaredGains (g : ℝ) : Set ℝ :=
  {x | ∃ A : Frame, 0 < frameEnergy A ∧ x = frameEnergy (pooledResponse g A) / frameEnergy A}

private theorem identity_fixed (g : ℝ) : pooledResponse g (1 : Frame) = 1 := by
  rw [pooled_response_decomposition]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [scalarPart, traceFreeDiagonal, skewPart,
    symmetricOffDiagonal, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.diagonal_apply,
    Matrix.ofNat_apply, Fin.sum_univ_succ]

private theorem kernel_scaled (g : ℝ) :
    pooledResponse g (kernelShape 1 0 0) = ((1+2*g)/3) • kernelShape 1 0 0 := by
  rw [pooled_response_decomposition]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [scalarPart, traceFreeDiagonal, skewPart,
    symmetricOffDiagonal, kernelShape, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.trace, Matrix.diag_apply, Matrix.transpose_apply, Matrix.one_apply,
    Matrix.diagonal_apply, Fin.sum_univ_succ]

theorem pooled_sharp_squared_gains (g : ℝ) (lower : -(1/2 : ℝ) ≤ g) (upper : g ≤ 1) :
    IsLeast (squaredGains g) (((1+2*g)/3)^2) ∧ IsGreatest (squaredGains g) 1 := by
  have identityPositive : 0 < frameEnergy (1 : Frame) := by
    norm_num [frameEnergy, Matrix.one_apply, Fin.sum_univ_succ]
  have kernelPositive : 0 < frameEnergy (kernelShape 1 0 0) := by
    norm_num [frameEnergy, kernelShape, Fin.sum_univ_succ]
  constructor
  · constructor
    · refine ⟨kernelShape 1 0 0, kernelPositive, ?_⟩
      rw [kernel_scaled]
      norm_num [frameEnergy, kernelShape, Fin.sum_univ_succ, Matrix.smul_apply, smul_eq_mul]
    · rintro x ⟨A, hp, rfl⟩
      exact (le_div_iff₀ hp).2 (pooled_energy_bounds g lower upper A).1
  · constructor
    · exact ⟨1, identityPositive, by rw [identity_fixed, div_self identityPositive.ne']⟩
    · rintro x ⟨A, hp, rfl⟩
      exact (div_le_iff₀ hp).2 (by simpa using (pooled_energy_bounds g lower upper A).2)

noncomputable def frobeniusCondition (g : ℝ) : WithTop ℝ :=
  if sInf (squaredGains g) = 0 then ⊤
  else (↑(Real.sqrt (sSup (squaredGains g)) / Real.sqrt (sInf (squaredGains g)) : ℝ) : WithTop ℝ)

/-- The scalar condition used for the optimization is the actual ratio of
extreme Frobenius gains of the matrix response, including the singular endpoint. -/
theorem frobenius_condition_eq (g : ℝ) (lower : -(1/2 : ℝ) ≤ g) (upper : g ≤ 1) :
    frobeniusCondition g = condition g := by
  have extrema := pooled_sharp_squared_gains g lower upper
  have minGain : 0 ≤ (1+2*g)/3 := by linarith
  unfold frobeniusCondition condition
  rw [extrema.1.csInf_eq, extrema.2.csSup_eq, minimumGain_formula lower upper]
  by_cases zero : (1+2*g)/3 = 0
  · simp [zero]
  · have squareNonzero : ((1+2*g)/3)^2 ≠ 0 := pow_ne_zero _ zero
    rw [ite_eq_right squareNonzero, ite_eq_right zero, Real.sqrt_one, Real.sqrt_sq minGain,
      one_div]

end D5.S3.Geometry.UnitQuaternions.Holonomy.PositiveLagFrame
