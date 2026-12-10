/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/ParallelOperatorProducts
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/ParallelOperatorProducts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Multiply parallel address operators in their eight equal- and unequal-corner coordinates. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants
import Mathlib.Data.Matrix.Basis

/-! The eight orbit-sum coordinates and their multiplication. -/

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.ParallelOperatorProducts

open Matrix
open D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants
open scoped Kronecker

abbrev SideMatrix := Matrix (Fin 2) (Fin 2) ℚ

/-- The adjacency matrix that changes the tetrahedral corner. -/
def cornerChange : Matrix Corner Corner ℚ := fun a b => if a = b then 0 else 1

theorem corner_change_square :
    cornerChange * cornerChange = (3 : ℚ) • (1 : Matrix Corner Corner ℚ) +
      (2 : ℚ) • cornerChange := by
  have h : ∀ ab : Corner × Corner,
      (cornerChange * cornerChange) ab.1 ab.2 =
        ((3 : ℚ) • (1 : Matrix Corner Corner ℚ) + (2 : ℚ) • cornerChange) ab.1 ab.2 := by
    decide +kernel
  exact Matrix.ext fun a b => h (a,b)

/-- Values on equal and on unequal corners parametrize a transported operator. -/
def assemble (same different : SideMatrix) : Operator :=
  same ⊗ₖ (1 : Matrix Corner Corner ℚ) + different ⊗ₖ cornerChange

private theorem assembled_entry (same different : SideMatrix) (i j : Fin 2) (a b : Corner) :
    assemble same different (i,a) (j,b) = if a = b then same i j else different i j := by
  by_cases h : a = b <;> simp [assemble, cornerChange, Matrix.kronecker_apply, Matrix.one_apply, h]

theorem assembled_parallel (same different : SideMatrix) :
    assemble same different ∈ fixedAlgebra (id : Equiv.Perm Corner → Equiv.Perm Corner) := by
  apply (fixed_iff _ _).2
  intro g i j a b
  simp only [id_eq, assembled_entry, EmbeddingLike.apply_eq_iff_eq]

theorem unique_assembled_parallel (A : fixedAlgebra (id : Equiv.Perm Corner → Equiv.Perm Corner)) :
    ∃! pair : SideMatrix × SideMatrix, assemble pair.1 pair.2 = A.val := by
  obtain ⟨e, evaluate⟩ := flat_coordinates.2.2
  let same : SideMatrix := fun i j => A.val (i,(0,0)) (j,(0,0))
  let different : SideMatrix := fun i j => A.val (i,(0,0)) (j,(0,1))
  refine ⟨(same,different), ?_, ?_⟩
  · let B : fixedAlgebra (id : Equiv.Perm Corner → Equiv.Perm Corner) :=
      ⟨assemble same different, assembled_parallel same different⟩
    suffices B = A from congrArg Subtype.val this
    apply e.injective
    funext ⟨i,j,d⟩
    rw [evaluate, evaluate]
    change assemble same different (i,(0,0)) (j,if d then (0,0) else (0,1)) = _
    cases d
    · change assemble same different (i,(0,0)) (j,(0,1)) = A.val (i,(0,0)) (j,(0,1))
      rw [assembled_entry, if_neg (show ((0,0) : Corner) ≠ (0,1) by decide)]
    · change assemble same different (i,(0,0)) (j,(0,0)) = A.val (i,(0,0)) (j,(0,0))
      rw [assembled_entry, if_pos rfl]
  · intro candidate h
    apply Prod.ext
    · apply Matrix.ext
      intro i j
      simpa [assembled_entry, same] using congrFun (congrFun h (i,(0,0))) (j,(0,0))
    · apply Matrix.ext
      intro i j
      simpa [assembled_entry, different] using congrFun (congrFun h (i,(0,0))) (j,(0,1))

/-- Multiplication in the eight orbit-sum coordinates, retaining the side order. -/
theorem assembled_mul (a b c d : SideMatrix) :
    assemble a b * assemble c d =
      assemble (a*c + (3 : ℚ) • (b*d)) (a*d + b*c + (2 : ℚ) • (b*d)) := by
  unfold assemble
  rw [add_mul, mul_add, mul_add]
  simp only [← Matrix.mul_kronecker_mul, one_mul, mul_one, corner_change_square]
  rw [Matrix.kronecker_add, Matrix.add_kronecker, Matrix.add_kronecker, Matrix.add_kronecker]
  simp only [Matrix.smul_kronecker, Matrix.kronecker_smul]
  abel

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.ParallelOperatorProducts
