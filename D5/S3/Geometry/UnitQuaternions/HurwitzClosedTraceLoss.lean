/- GID: D5/S3/Geometry/UnitQuaternions/HurwitzClosedTraceLoss
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/HurwitzClosedTraceLoss
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Convex native Hurwitz words lose at least six times each axial skew coordinate in trace. -/

import D5.S3.Geometry.UnitQuaternions.HurwitzComountedClick
import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Closed native conjugations have a linear trace deficit under convex averaging. -/

noncomputable section

namespace D5.S3.Geometry.UnitQuaternions.HurwitzClosedTraceLoss

open HurwitzAxisCovariance HurwitzEndpointMoment HurwitzComountedClick
open scoped BigOperators

open private act negative scalar word_frame
  from D5.S3.Geometry.UnitQuaternions.HurwitzComountedClick

abbrev TangentMatrix := Matrix (Fin 3) (Fin 3) ℝ

/-- Axial coordinates of the skew part of a tangent action. -/
def axialSkew (matrix : TangentMatrix) : Axis :=
  ![(matrix 2 1 - matrix 1 2) / 2,
    (matrix 0 2 - matrix 2 0) / 2,
    (matrix 1 0 - matrix 0 1) / 2]

private def coordinateVector (column : Fin 3) : Axis :=
  fun row => if row = column then 1 else 0

/-- The native word acting by quaternion conjugation on the imaginary coordinates. -/
def wordMatrix (addresses : List Address) : TangentMatrix :=
  fun row column => word addresses (coordinateVector column) row

/-- The linear first moment of finite, individually closed tangent words. -/
def mean {ι : Type*} [Fintype ι] (words : ι → List Address) (weights : ι → ℝ) :
    TangentMatrix :=
  ∑ index, weights index • wordMatrix (words index)

private def frameMatrix (frame : Frame) : TangentMatrix :=
  fun row column => act frame (coordinateVector column) row

private theorem frame_bound (frame : Frame) (coordinate : Fin 3) :
    6 * |axialSkew (frameMatrix frame) coordinate| ≤ 3 - Matrix.trace (frameMatrix frame) := by
  obtain ⟨shift, left, right⟩ := frame
  fin_cases shift <;> cases left <;> cases right <;> fin_cases coordinate <;>
    norm_num [axialSkew, frameMatrix, act, negative, scalar, coordinateVector,
      Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Fin.reduceAdd]

private theorem word_bound (addresses : List Address) (coordinate : Fin 3) :
    6 * |axialSkew (wordMatrix addresses) coordinate| ≤ 3 - Matrix.trace (wordMatrix addresses) := by
  obtain ⟨frame, representation⟩ := word_frame addresses
  have same : wordMatrix addresses = frameMatrix frame := by
    ext row column
    exact congrFun (representation (coordinateVector column)) row
  rw [same]
  exact frame_bound frame coordinate

private theorem axialSkew_add (left right : TangentMatrix) (coordinate : Fin 3) :
    axialSkew (left + right) coordinate =
      axialSkew left coordinate + axialSkew right coordinate := by
  fin_cases coordinate <;> simp [axialSkew] <;> ring

private theorem axialSkew_smul (weight : ℝ) (matrix : TangentMatrix) (coordinate : Fin 3) :
    axialSkew (weight • matrix) coordinate = weight * axialSkew matrix coordinate := by
  fin_cases coordinate <;> simp [axialSkew, smul_eq_mul] <;> ring

private theorem axialSkew_sum {ι : Type*} (indices : Finset ι) (family : ι → TangentMatrix)
    (coordinate : Fin 3) :
    axialSkew (∑ index ∈ indices, family index) coordinate =
      ∑ index ∈ indices, axialSkew (family index) coordinate := by
  classical
  induction indices using Finset.induction_on with
  | empty => fin_cases coordinate <;> simp [axialSkew]
  | @insert index indices hindex ih => simp [Finset.sum_insert, hindex, axialSkew_add, ih]

/-- A convex average of native conjugation words pays a linear trace deficit for
every retained skew coordinate, irrespective of word length. -/
theorem trace_loss_of_mean {ι : Type*} [Fintype ι]
    (words : ι → List Address) (weights : ι → ℝ) (coordinate : Fin 3)
    (nonnegative : ∀ index, 0 ≤ weights index) (normalized : ∑ index, weights index = 1) :
    6 * |axialSkew (mean words weights) coordinate| ≤
      3 - Matrix.trace (mean words weights) := by
  have skew_eq : axialSkew (mean words weights) coordinate =
      ∑ index, weights index * axialSkew (wordMatrix (words index)) coordinate := by
    simp [mean, axialSkew_sum, axialSkew_smul]
  have total : (∑ index, weights index * (3 - Matrix.trace (wordMatrix (words index)))) =
      3 - Matrix.trace (mean words weights) := by
    simp only [mean, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, normalized, one_mul]
  rw [skew_eq, ← total]
  calc
    _ ≤ 6 * ∑ index, |weights index * axialSkew (wordMatrix (words index)) coordinate| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ = ∑ index, weights index * (6 * |axialSkew (wordMatrix (words index)) coordinate|) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro index _
      rw [abs_mul, abs_of_nonneg (nonnegative index)]
      ring
    _ ≤ _ := Finset.sum_le_sum (fun index _ =>
      mul_le_mul_of_nonneg_left (word_bound (words index) coordinate) (nonnegative index))

end D5.S3.Geometry.UnitQuaternions.HurwitzClosedTraceLoss
