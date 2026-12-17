/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/ParallelOperatorProducts
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/ParallelOperatorProducts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Multiply parallel address operators in their eight equal- and unequal-corner coordinates. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants
import Mathlib.Data.Matrix.Basis
import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.LinearAlgebra.Basis.Defs

/-! The literal orbit basis for the parallel algebra and its multiplication. -/

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.ParallelOperatorProducts

open Matrix
open D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants
open scoped Kronecker

abbrev SideMatrix := Matrix (Fin 2) (Fin 2) ℚ

/-- The adjacency matrix that changes the tetrahedral corner. -/
def cornerChange : Matrix Corner Corner ℚ := fun a b => if a = b then 0 else 1

private theorem corner_change_square :
    cornerChange * cornerChange = (3 : ℚ) • (1 : Matrix Corner Corner ℚ) +
      (2 : ℚ) • cornerChange := by
  have square := (SimpleGraph.IsSRGWith.top (V := Corner) (μ := 0)).matrix_eq (α := ℚ)
  have adjacency : (⊤ : SimpleGraph Corner).adjMatrix ℚ = cornerChange := by
    rw [SimpleGraph.adjMatrix_top]
    rfl
  have cardinal : Fintype.card Corner = 4 := by norm_num [Corner, Fintype.card_prod]
  rw [adjacency, pow_two, cardinal] at square
  simpa only [Nat.reduceSub, zero_nsmul, add_zero,
    ← Nat.cast_smul_eq_nsmul (R := ℚ), Nat.cast_ofNat, Nat.cast_zero, zero_smul] using square

/-- Values on equal and on unequal corners parametrize a transported operator. -/
def assemble (same different : SideMatrix) : Operator :=
  same ⊗ₖ (1 : Matrix Corner Corner ℚ) + different ⊗ₖ cornerChange

private theorem assembled_entry (same different : SideMatrix) (i j : Fin 2) (a b : Corner) :
    assemble same different (i,a) (j,b) = if a = b then same i j else different i j := by
  by_cases h : a = b <;> simp [assemble, cornerChange, Matrix.kronecker_apply, Matrix.one_apply, h]

private theorem assembled_parallel (same different : SideMatrix) :
    assemble same different ∈ fixedAlgebra (id : Equiv.Perm Corner → Equiv.Perm Corner) := by
  apply (fixed_iff _ _).2
  intro g i j a b
  simp only [id_eq, assembled_entry, EmbeddingLike.apply_eq_iff_eq]

private theorem unique_assembled_parallel (A : fixedAlgebra (id : Equiv.Perm Corner → Equiv.Perm Corner)) :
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
private theorem assembled_mul (a b c d : SideMatrix) :
    assemble a b * assemble c d =
      assemble (a*c + (3 : ℚ) • (b*d)) (a*d + b*c + (2 : ℚ) • (b*d)) := by
  unfold assemble
  rw [add_mul, mul_add, mul_add]
  simp only [← Matrix.mul_kronecker_mul, one_mul, mul_one, corner_change_square]
  rw [Matrix.kronecker_add, Matrix.add_kronecker, Matrix.add_kronecker, Matrix.add_kronecker]
  simp only [Matrix.smul_kronecker, Matrix.kronecker_smul]
  abel

abbrev Orbit := Fin 2 × Fin 2 × Bool

abbrev Parallel := fixedAlgebra (id : Equiv.Perm Corner → Equiv.Perm Corner)

private def cornerOrbit (equal : Bool) : Matrix Corner Corner ℚ :=
  if equal then 1 else cornerChange

def orbital (q : Orbit) : Operator :=
  Matrix.single q.1 q.2.1 1 ⊗ₖ cornerOrbit q.2.2

/-- The literal orbit sums form a basis. Coordinates of multiplication in this basis
are the two matrix products determined by the corner-change relation. -/
theorem orbit_basis_with_multiplication :
    ∃ b : Module.Basis Orbit ℚ Parallel,
      (∀ q, (b q).val = orbital q) ∧
      (∀ A B : Parallel, ∀ i j : Fin 2, ∀ d : Bool,
        b.repr (A*B) (i,j,d) =
          ∑ k : Fin 2,
            if d then
              b.repr A (i,k,true) * b.repr B (k,j,true) +
                3 * b.repr A (i,k,false) * b.repr B (k,j,false)
            else
              b.repr A (i,k,true) * b.repr B (k,j,false) +
                b.repr A (i,k,false) * b.repr B (k,j,true) +
                2 * b.repr A (i,k,false) * b.repr B (k,j,false)) := by
  obtain ⟨e, evaluate⟩ := flat_coordinates.2.2
  refine ⟨Module.Basis.ofEquivFun e, ?_, ?_⟩
  · rintro ⟨i,j,d⟩
    let side : SideMatrix := Matrix.single i j 1
    let pair : SideMatrix × SideMatrix := if d then (side,0) else (0,side)
    let B : Parallel := ⟨assemble pair.1 pair.2, assembled_parallel _ _⟩
    have h : e B = Pi.single (i,j,d) 1 := by
      funext ⟨s,t,c⟩
      rw [evaluate, show B.val = assemble pair.1 pair.2 from rfl]
      cases c <;> cases d <;>
        simp [assembled_entry, pair, side, Matrix.single_apply, Pi.single_apply, Prod.mk.injEq,
          and_left_comm, eq_comm]
    have hb : (Module.Basis.ofEquivFun e) (i,j,d) = B := by
      rw [Module.Basis.coe_ofEquivFun]
      exact e.injective (by simpa using h.symm)
    rw [hb]
    cases d <;> simp [B, pair, side, assemble, orbital, cornerOrbit]
  · intro A B i j d
    obtain ⟨a, ha, _⟩ := unique_assembled_parallel A
    obtain ⟨b, hb, _⟩ := unique_assembled_parallel B
    simp only [Module.Basis.ofEquivFun_repr_apply, evaluate]
    change (A.val * B.val) (i,(0,0)) (j,if d then (0,0) else (0,1)) = _
    rw [← ha, ← hb, assembled_mul]
    cases d <;>
      simp [assembled_entry, Matrix.mul_apply, Finset.sum_add_distrib, mul_assoc] <;> ring

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.ParallelOperatorProducts
