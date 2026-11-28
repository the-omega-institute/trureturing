import D5.S3.VertexAlgebra.Lattice.Orbifold.P48qSignedProjectiveAction
import D5.S3.VertexAlgebra.Lattice.Orbifold.P48qSyndromeFrame
import Mathlib.LinearAlgebra.Matrix.Reindex

import OmegaBuild.Commands

/-!
# The signed action in the P48q pairing frame

The slope chart puts the signed projective action in the order of the checked
pairing frame. Explicit inverse columns verify the divisibility by twelve
needed to transport the two elementary transvections integrally.
-/

compile_only_with_mathlib

set_option autoImplicit false
set_option maxRecDepth 4096

namespace D5.S3.VertexAlgebra.Lattice.Orbifold.P48qFrameAction

open Matrix Matrix.SpecialLinearGroup
open scoped Matrix
open ExtremalC48 (SL47)
open P48qSignedProjectiveAction
open P48qSyndromeFrame (p48qPairingFrame)

open private dotOfFn_eq from D5.S3.VertexAlgebra.Lattice.Orbifold.P48qGramCertificate

local instance : Fact (Nat.Prime 47) := ⟨by decide⟩

abbrev ChargeMatrix := Matrix (Fin 48) (Fin 48) ℤ

local notation "P" => p48qPairingFrame

/- The slope code 47 denotes infinity. The ordering follows the existing columns
of the pairing frame and was recovered from Nebe's catalogue generators. -/
private def slopeCodes : Array ℕ := #[
  47, 21, 33, 20, 28, 9, 36, 23, 12, 2, 37, 44,
  39, 8, 3, 38, 45, 5, 13, 25, 26, 27, 0, 14,
  24, 19, 7, 35, 15, 43, 16, 32, 30, 34, 4, 46,
  1, 31, 11, 18, 22, 17, 6, 29, 42, 41, 40, 10]

private def columnCodes : Array ℕ := #[
  22, 36, 9, 14, 34, 17, 42, 26, 13, 5, 47, 38,
  8, 18, 23, 28, 30, 41, 39, 25, 3, 1, 40, 7,
  24, 19, 20, 21, 4, 43, 32, 37, 31, 2, 33, 27,
  6, 10, 15, 12, 46, 45, 44, 29, 11, 16, 35, 0]

private def columnToSlopeCode : Fin 48 ≃ Fin 48 where
  toFun i := Fin.ofNat 48 (slopeCodes.getD i.val 0)
  invFun i := Fin.ofNat 48 (columnCodes.getD i.val 0)
  left_inv i := by fin_cases i <;> decide +kernel
  right_inv i := by fin_cases i <;> decide +kernel

/-- Projective direction of each column of the checked pairing frame. -/
def frameDirection : Fin 48 ≃ Direction :=
  columnToSlopeCode.trans (finSuccEquivLast : Fin 48 ≃ Option (Fin 47))

/-- The signed row action written in the order of the checked pairing frame. -/
def frameAction : SL47 →* ChargeMatrix :=
  (Matrix.reindexRingEquiv ℤ frameDirection.symm).toMonoidHom.comp projectiveAction

theorem frameAction_injective : Function.Injective frameAction :=
  (Matrix.reindexRingEquiv ℤ frameDirection.symm).injective.comp projectiveAction_injective

theorem frameAction_inv_transpose (g : SL47) :
    frameAction g⁻¹ = (frameAction g)ᵀ := by
  change Matrix.reindex _ _ (projectiveAction g⁻¹) =
    (Matrix.reindex _ _ (projectiveAction g))ᵀ
  rw [projectiveAction_inv_transpose]
  rfl

private def frameTarget (g : SL47) (j : Fin 48) : Fin 48 :=
  frameDirection.symm (projectiveStep g (frameDirection j)).1

private def frameSign (g : SL47) (j : Fin 48) : ℤ :=
  if (projectiveStep g (frameDirection j)).2 ^ 23 = 1 then 1 else -1

private theorem frameAction_apply (g : SL47) (i j : Fin 48) :
    frameAction g i j = if frameTarget g i = j then frameSign g i else 0 := by
  change projectiveAction g (frameDirection.symm.symm i) (frameDirection.symm.symm j) = _
  simp only [Equiv.symm_symm, projectiveAction_apply, projectiveStep_char, frameSign, frameTarget,
    Equiv.symm_apply_eq]

private theorem pairing_mul_frameAction (g : SL47) (i j : Fin 48) :
    (P * frameAction g) i j = P i (frameTarget g⁻¹ j) * frameSign g⁻¹ j := by
  have ht : frameAction g = (frameAction g⁻¹)ᵀ := by
    simpa only [inv_inv] using frameAction_inv_transpose g⁻¹
  rw [ht, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, frameAction_apply]
  rw [Finset.sum_eq_single (frameTarget g⁻¹ j)]
  · rw [ite_eq_left rfl]
  · intro k _ hk
    rw [ite_eq_right (Ne.symm hk), mul_zero]
  · simp

/-- The upper elementary transvection of coefficient one. -/
def upper : SL47 := transvection (zero_ne_one : (0 : Fin 2) ≠ 1) 1

/-- The lower elementary transvection of coefficient one. -/
def lower : SL47 := transvection (one_ne_zero : (1 : Fin 2) ≠ 0) 1

/- Each inverse column code is the source column plus 48 for a negative sign. -/
private def upperColumns : Array ℕ := #[
  0, 3, 31, 25, 21, 13, 27, 40, 38, 36, 6, 29,
  15, 26, 9, 10, 11, 34, 8, 24, 19, 20, 35, 18,
  7, 39, 42, 33, 23, 44, 28, 37, 43, 2, 14, 16,
  22, 32, 47, 41, 1, 30, 17, 4, 45, 46, 12, 5]

private def lowerColumns : Array ℕ := #[
  83, 42, 49, 45, 60, 94, 14, 37, 30, 64, 91, 38,
  3, 73, 88, 79, 28, 81, 92, 59, 71, 13, 22, 41,
  36, 56, 63, 52, 53, 87, 24, 9, 2, 6, 80, 7,
  0, 27, 18, 95, 58, 77, 21, 82, 26, 20, 17, 67]

private def columnSource (codes : Array ℕ) (j : Fin 48) : Fin 48 :=
  Fin.ofNat 48 (codes.getD j.val 0)

private def columnSign (codes : Array ℕ) (j : Fin 48) : ℤ :=
  if codes.getD j.val 0 < 48 then 1 else -1

private theorem upper_columns (j : Fin 48) :
    frameTarget upper⁻¹ j = columnSource upperColumns j ∧
      frameSign upper⁻¹ j = columnSign upperColumns j := by
  fin_cases j <;> decide +kernel

private theorem lower_columns (j : Fin 48) :
    frameTarget lower⁻¹ j = columnSource lowerColumns j ∧
      frameSign lower⁻¹ j = columnSign lowerColumns j := by
  fin_cases j <;> decide +kernel

private def pairingResidues (codes : Array ℕ) (i : Fin 48) : List ℤ :=
  let row := List.ofFn fun j : Fin 48 => P i (columnSource codes j) * columnSign codes j
  List.ofFn fun k : Fin 48 => (List.zipWith (· * ·) row (List.ofFn (P k))).sum % 12

set_option maxHeartbeats 6000000 in
-- The kernel evaluates one list of 48 dot products per pairing row.
private theorem upper_residues (i : Fin 48) :
    pairingResidues upperColumns i = List.ofFn (fun _ : Fin 48 => (0 : ℤ)) := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 6000000 in
-- The kernel evaluates one list of 48 dot products per pairing row.
private theorem lower_residues (i : Fin 48) :
    pairingResidues lowerColumns i = List.ofFn (fun _ : Fin 48 => (0 : ℤ)) := by
  fin_cases i <;> decide +kernel

private theorem frame_divisibility (g : SL47) (codes : Array ℕ)
    (hcol : ∀ j, frameTarget g⁻¹ j = columnSource codes j ∧
      frameSign g⁻¹ j = columnSign codes j)
    (hres : ∀ i, pairingResidues codes i = List.ofFn (fun _ : Fin 48 => (0 : ℤ))) :
    ∀ i j, (12 : ℤ) ∣ (P * frameAction g * Pᵀ) i j := by
  intro i j
  apply Int.dvd_of_emod_eq_zero
  have h := congrFun (List.ofFn_injective (hres i)) j
  rw [dotOfFn_eq] at h
  rw [Matrix.mul_apply]
  simpa only [dotProduct, Matrix.transpose_apply, pairing_mul_frameAction,
    fun k => (hcol k).1, fun k => (hcol k).2] using h


theorem upper_frame_divisibility :
    ∀ i j, (12 : ℤ) ∣ (P * frameAction upper * Pᵀ) i j :=
  frame_divisibility upper upperColumns upper_columns upper_residues

theorem lower_frame_divisibility :
    ∀ i j, (12 : ℤ) ∣ (P * frameAction lower * Pᵀ) i j :=
  frame_divisibility lower lowerColumns lower_columns lower_residues

end D5.S3.VertexAlgebra.Lattice.Orbifold.P48qFrameAction
