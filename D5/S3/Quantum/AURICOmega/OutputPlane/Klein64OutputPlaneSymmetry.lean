/- GID: D5/S3/Quantum/AURICOmega/OutputPlane/Klein64OutputPlaneSymmetry
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/OutputPlane/Klein64OutputPlaneSymmetry
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Equal trace purity is rational orthogonal conjugacy on the Klein64 two-sheet outputs. -/

import D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace D5.S3.Quantum.AURICOmega.OutputPlane.Klein64OutputPlaneSymmetry

open Klein64TwoSheetPurity
open scoped Kronecker Matrix

abbrev PlaneMatrix := Matrix Bool Bool ℚ
abbrev PlaneOrthogonal := Matrix.orthogonalGroup Bool ℚ
abbrev StateOrthogonal := Matrix.orthogonalGroup Index ℚ
abbrev PayloadOrthogonal := Matrix.orthogonalGroup Axis ℚ

/-! ### Sheet matrices

The sheet coordinates are ordered `false, true`. The centered sheet block of
`output X Z` is `B X Z`, with diagonal `(Z, -Z)` and off-diagonal entry `X`. -/

private def B (X Z : ℚ) : PlaneMatrix := fun s t =>
  if s = t then (if s then -Z else Z) else X

private theorem output_eq (X Z : ℚ) :
    output X Z = (1 / 8 : ℚ) • ((1 + B X Z) ⊗ₖ (1 : Mat)) := by
  ext ⟨s, i⟩ ⟨t, j⟩
  by_cases hij : i = j <;> cases s <;> cases t <;>
    simp [output, sheet, B, hij] <;> ring

private theorem B_add (X Z Y W : ℚ) : B X Z + B Y W = B (X + Y) (Z + W) := by
  ext s t
  cases s <;> cases t <;> simp [B, add_comm]

private theorem B_transpose (X Z : ℚ) : (B X Z)ᵀ = B X Z := by
  ext s t
  cases s <;> cases t <;> rfl

private theorem B_sq (X Z : ℚ) : B X Z * B X Z = (X ^ 2 + Z ^ 2) • (1 : PlaneMatrix) := by
  ext s t
  cases s <;> cases t <;>
    simp [Matrix.mul_apply, B] <;> ring

private def quarterTurn : PlaneMatrix := fun s t =>
  if s = t then 0 else if s then 1 else -1

private theorem quarterTurn_orthogonal : quarterTurnᵀ * quarterTurn = 1 := by
  ext s t
  cases s <;> cases t <;>
    norm_num [Matrix.mul_apply, quarterTurn]

private theorem quarterTurn_intertwines (X Z : ℚ) :
    quarterTurn * B X Z = B (-X) (-Z) * quarterTurn := by
  ext s t
  cases s <;> cases t <;>
    simp [Matrix.mul_apply, quarterTurn, B]

/-- The first Boolean selects the diagonal payload block and the second its coordinate. -/
private def payloadIndex : Bool × Bool ≃ Axis :=
  (Equiv.prodCongr finTwoEquiv.symm finTwoEquiv.symm).trans finProdFinEquiv

/-- Two copies of a sheet matrix on the payload diagonal. -/
private def payload (A : PlaneMatrix) : Mat :=
  Matrix.reindexAlgEquiv ℚ ℚ payloadIndex ((1 : PlaneMatrix) ⊗ₖ A)

private theorem payload_norm (A : PlaneMatrix) (d : ℚ) (h : Aᵀ * A = d • 1) :
    (payload A)ᵀ * payload A = d • 1 := by
  have ht : (payload A)ᵀ = payload Aᵀ := by
    simp only [payload, Matrix.coe_reindexAlgEquiv, Matrix.transpose_reindex,
      ← Matrix.kroneckerMap_transpose, Matrix.transpose_one]
  rw [ht]
  unfold payload
  rw [← map_mul, ← Matrix.mul_kronecker_mul, one_mul, h, Matrix.kronecker_smul,
    Matrix.one_kronecker_one, map_smul, map_one]

/-! ### Purity and rational orthogonal conjugacy -/

private theorem purity_output (X Z : ℚ) :
    (output X Z * output X Z).trace = (1 + X ^ 2 + Z ^ 2) / 8 := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    output, sheet, Fin.sum_univ_four]
  ring

/-- Rational orthogonal similarity of two full state matrices. -/
def OrthogonallySimilar (M N : State) : Prop :=
  ∃ Q : State, Qᵀ * Q = 1 ∧ Q * M * Qᵀ = N

private theorem lift_similarity (X Z Y W c : ℚ) (A : PlaneMatrix) (P : Mat)
    (hA : Aᵀ * A = c • 1) (hP : Pᵀ * P = c • 1) (hc : c ≠ 0)
    (hB : A * B X Z = B Y W * A) :
    OrthogonallySimilar (output X Z) (output Y W) := by
  let Q : State := c⁻¹ • (A ⊗ₖ P)
  have hQ : Qᵀ * Q = 1 := by
    dsimp only [Q]
    rw [Matrix.transpose_smul, ← Matrix.kroneckerMap_transpose, smul_mul_assoc,
      mul_smul_comm, ← Matrix.mul_kronecker_mul, hA, hP, Matrix.smul_kronecker,
      Matrix.kronecker_smul, Matrix.one_kronecker_one]
    simp only [← mul_smul]
    rw [← mul_assoc c⁻¹ c c, inv_mul_cancel₀ hc, one_mul, inv_mul_cancel₀ hc, one_smul]
  refine ⟨Q, hQ, ?_⟩
  have hI : Q * Qᵀ = 1 := (mul_eq_one_comm.mp hQ)
  have hcomm : Q * output X Z = output Y W * Q := by
    rw [output_eq, output_eq]
    dsimp only [Q]
    simp only [smul_mul_assoc, mul_smul_comm, ← Matrix.mul_kronecker_mul,
      one_mul, mul_one, mul_add, add_mul, hB, ← mul_smul]
    rw [mul_comm c⁻¹ (1 / 8 : ℚ)]
  rw [hcomm, mul_assoc, hI, mul_one]

/-- Equal squared radii yield a rational orthogonal conjugator, antipodes included. -/
private theorem orthogonallySimilar_of_radius_eq (X Z Y W : ℚ)
    (hr : X ^ 2 + Z ^ 2 = Y ^ 2 + W ^ 2) :
    OrthogonallySimilar (output X Z) (output Y W) := by
  let d := (X + Y) ^ 2 + (Z + W) ^ 2
  by_cases hd : d = 0
  · have hd' : (X + Y) ^ 2 + (Z + W) ^ 2 = 0 := hd
    have hx0 := sq_nonneg (X + Y)
    have hz0 := sq_nonneg (Z + W)
    have hX : X + Y = 0 := by
      apply sq_eq_zero_iff.mp
      linarith only [hd', hx0, hz0]
    have hZ : Z + W = 0 := by
      apply sq_eq_zero_iff.mp
      linarith only [hd', hx0, hz0]
    have hY : Y = -X := by linarith only [hX]
    have hW : W = -Z := by linarith only [hZ]
    rw [hY, hW]
    exact lift_similarity X Z (-X) (-Z) 1 quarterTurn 1
      (by simpa using quarterTurn_orthogonal) (by simp) one_ne_zero
      (quarterTurn_intertwines X Z)
  · let S := B X Z + B Y W
    have hS : Sᵀ * S = d • 1 := by
      dsimp [S, d]
      rw [B_add, B_transpose, B_sq]
    have hB : S * B X Z = B Y W * S := by
      dsimp [S]
      rw [add_mul, mul_add, B_sq X Z, B_sq Y W, hr, add_comm]
    exact lift_similarity X Z Y W d S (payload S) hS (payload_norm S d hS) hd hB

/-- Orthogonal conjugation preserves the trace of the square. -/
private theorem purity_eq_of_orthogonallySimilar {M N : State} (h : OrthogonallySimilar M N) :
    (M * M).trace = (N * N).trace := by
  obtain ⟨Q, hQ, rfl⟩ := h
  have hsq : (Q * M * Qᵀ) * (Q * M * Qᵀ) = Q * (M * M) * Qᵀ := by
    calc
      _ = Q * M * (Qᵀ * Q) * M * Qᵀ := by simp only [mul_assoc]
      _ = _ := by rw [hQ, mul_one, mul_assoc Q M M]
  rw [hsq, Matrix.trace_mul_comm (Q * (M * M)) Qᵀ, ← mul_assoc, hQ, one_mul]

/-- Two outputs with arbitrary rational coordinates have equal trace purity exactly when
some rational orthogonal matrix conjugates one into the other. -/
theorem purity_eq_iff_orthogonallySimilar (X Z Y W : ℚ) :
    (output X Z * output X Z).trace = (output Y W * output Y W).trace ↔
      OrthogonallySimilar (output X Z) (output Y W) := by
  constructor
  · intro h
    rw [purity_output, purity_output] at h
    exact orthogonallySimilar_of_radius_eq X Z Y W (by linarith only [h])
  · exact purity_eq_of_orthogonallySimilar

end D5.S3.Quantum.AURICOmega.OutputPlane.Klein64OutputPlaneSymmetry
