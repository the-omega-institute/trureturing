/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPClosedCubeMatrixCancellation
   generality: G
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPClosedCubeMatrixCancellation
   mirror-E: none(waiver:universal-matrix-identity)
   anchors: []
   utility: none
   digest: Exact diagonal cancellation of normalized inverse differential at a normalized Gram pair. -/

import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPClosedCubeMatrixCancellation

open Matrix

theorem normalized_inverse_cancellation
    {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]
    (G E : Matrix ι ι K) (v : ι → K)
    (hv : ∀ i, v i ≠ 0) (hG : ∀ i, G i i = 1) :
    let V := Matrix.diagonal v
    let Vi := Matrix.diagonal (fun i => (v i)⁻¹)
    let C := V * G * V
    let P := -(C * E * C)
    let W := Matrix.diagonal (fun i => P i i / (2 * C i i))
    let Q := G * V * E * V * G
    let Qd := Matrix.diagonal (fun i => Q i i)
    Vi * (P - W * C - C * W) * Vi =
      -Q + (1/2 : K) • (Qd * G + G * Qd) := by
  dsimp only
  let V := Matrix.diagonal v
  let Vi := Matrix.diagonal (fun i => (v i)⁻¹)
  let C := V * G * V
  let P := -(C * E * C)
  let W := Matrix.diagonal (fun i => P i i / (2 * C i i))
  let Q := G * V * E * V * G
  let Qd := Matrix.diagonal (fun i => Q i i)
  change Vi * (P - W * C - C * W) * Vi =
      -Q + (1/2 : K) • (Qd * G + G * Qd)
  have hp : P = -(V * Q * V) := by
    dsimp only [P,C,Q]
    simp only [Matrix.mul_assoc]
  have hc (i j : ι) : C i j = v i * G i j * v j := by
    dsimp only [C,V]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hpij (i j : ι) : P i j = -(v i * Q i j * v j) := by
    rw [hp]
    simp only [Matrix.neg_apply, V, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hw : W = Matrix.diagonal (fun i => -(Q i i)/2) := by
    dsimp only [W]
    congr 1
    funext i
    rw [hpij, hc, hG]
    field_simp [hv i]
  ext i j
  dsimp only [Vi]
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
    smul_eq_mul, hpij, hw, Matrix.diagonal_mul, Matrix.mul_diagonal, hc, Qd]
  field_simp [hv i, hv j]
  ring


end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPClosedCubeMatrixCancellation
