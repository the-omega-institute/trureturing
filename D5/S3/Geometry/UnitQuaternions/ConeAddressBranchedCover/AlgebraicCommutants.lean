/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/AlgebraicCommutants
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/AlgebraicCommutants
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A single meridian gives two rational matrix summands and global fixed operators have an orbit-sum basis. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants
import Mathlib.LinearAlgebra.StdBasis

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.AlgebraicCommutants

open D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants
open scoped Kronecker

noncomputable section
set_option autoImplicit false

private abbrev Full := fixedAlgebra (id : Equiv.Perm Corner → Equiv.Perm Corner)

private theorem fixed_of_invariant {H : Type} (moves : H → Equiv.Perm Corner) (A : Operator)
    (invariant : ∀ h (i j : Fin 2) (x y : Corner),
      A (i, moves h x) (j, moves h y) = A (i,x) (j,y)) :
    A ∈ fixedAlgebra moves := by
  rw [fixedAlgebra, Subalgebra.mem_centralizer_iff]
  rintro _ ⟨h, rfl⟩
  change (transport (moves h)).toPEquiv.toMatrix * A = A * (transport (moves h)).toPEquiv.toMatrix
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext ⟨i,x⟩ ⟨j,y⟩
  simpa [Matrix.submatrix, transport] using invariant h i j x ((moves h).symm y)

private abbrev MeridianIndex := Fin 2 × Fin 2
private abbrev MeridianMatrix := Matrix MeridianIndex MeridianIndex ℚ
private abbrev MeridianFixed := fixedAlgebra coneMove

private def meridianBlock (D O : MeridianMatrix) : Operator :=
  fun a b => if a.2.1 = b.2.1 then D (a.1,a.2.2) (b.1,b.2.2) else O (a.1,a.2.2) (b.1,b.2.2)

private theorem meridianBlock_fixed (D O : MeridianMatrix) :
    meridianBlock D O ∈ MeridianFixed := by
  apply fixed_of_invariant
  rintro h i j ⟨x,u⟩ ⟨y,v⟩
  simp [meridianBlock, coneMove]

private def meridianDiagonal (A : Operator) : MeridianMatrix :=
  fun a b => A (a.1,0,a.2) (b.1,0,b.2)

private def meridianOff (A : Operator) : MeridianMatrix :=
  fun a b => A (a.1,0,a.2) (b.1,1,b.2)

private theorem meridian_entries (A : MeridianFixed) :
    meridianBlock (meridianDiagonal A.val) (meridianOff A.val) = A.val := by
  obtain ⟨coordinates, entry⟩ := flat_coordinates.1
  let reconstructed : MeridianFixed :=
    ⟨meridianBlock (meridianDiagonal A.val) (meridianOff A.val), meridianBlock_fixed _ _⟩
  have same : reconstructed = A := by
    apply coordinates.injective
    funext ⟨i,j,s,t,d⟩
    rw [entry, entry]
    fin_cases d <;> rfl
  exact congrArg (fun X : MeridianFixed => X.val) same

private theorem meridianBlock_mul (P Q R S : MeridianMatrix) :
    meridianBlock P Q * meridianBlock R S =
      meridianBlock (P*R+Q*S) (P*S+Q*R) := by
  ext ⟨i,x,u⟩ ⟨j,y,v⟩
  fin_cases x <;> fin_cases y <;>
    norm_num [meridianBlock,Matrix.mul_apply,Matrix.add_apply,Fintype.sum_prod_type,
      Fin.sum_univ_two] <;> ring

private def meridianLift (blocks : MeridianMatrix × MeridianMatrix) : Operator :=
  meridianBlock ((1/2:ℚ) • (blocks.1+blocks.2)) ((1/2:ℚ) • (blocks.1-blocks.2))

/-- A single meridian has two rational sign spaces with four coordinates
each. Its commuting algebra is the product of their two matrix algebras. -/
theorem cone_commutant_alg_equiv :
    Nonempty (MeridianFixed ≃ₐ[ℚ] (MeridianMatrix × MeridianMatrix)) :=
  ⟨(show (MeridianMatrix × MeridianMatrix) ≃ₐ[ℚ] MeridianFixed from
    { toFun := fun X => ⟨meridianLift X, meridianBlock_fixed _ _⟩
      invFun := fun A => (meridianDiagonal A.val + meridianOff A.val,
        meridianDiagonal A.val - meridianOff A.val)
      left_inv := by
        intro X
        apply Prod.ext <;> ext i j <;>
          norm_num [meridianDiagonal,meridianOff,meridianLift,meridianBlock,Matrix.add_apply,
            Matrix.sub_apply,Matrix.smul_apply] <;> ring
      right_inv := by
        intro A
        apply Subtype.ext
        change meridianLift _ = A.val
        rw [← meridian_entries A]
        ext ⟨i,x,u⟩ ⟨j,y,v⟩
        by_cases h : x = y <;>
          norm_num [meridianDiagonal,meridianOff,meridianLift,meridianBlock,Matrix.add_apply,
            Matrix.sub_apply,Matrix.smul_apply,h] <;> ring
      map_mul' := by
        intro X Y
        apply Subtype.ext
        change meridianLift (X*Y) = meridianLift X * meridianLift Y
        unfold meridianLift
        rw [meridianBlock_mul]
        ext ⟨i,x,u⟩ ⟨j,y,v⟩
        by_cases h : x=y <;>
          norm_num [meridianBlock,Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,
            Matrix.smul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,h] <;> ring
      map_add' := by
        intro X Y
        apply Subtype.ext
        change meridianLift (X+Y) = meridianLift X + meridianLift Y
        ext ⟨i,x,u⟩ ⟨j,y,v⟩
        by_cases h : x=y <;>
          norm_num [meridianLift,meridianBlock,Matrix.add_apply,Matrix.sub_apply,
            Matrix.smul_apply,h] <;> ring
      commutes' := by
        intro q
        apply Subtype.ext
        ext ⟨i,x,u⟩ ⟨j,y,v⟩
        fin_cases i <;> fin_cases x <;> fin_cases u <;> fin_cases j <;>
          fin_cases y <;> fin_cases v <;>
          norm_num [meridianLift,meridianBlock,Algebra.algebraMap_eq_smul_one,
            Matrix.one_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply] <;> ring }).symm⟩

/-- Adjacency of two distinct corners in the four-corner address model. -/
def cornerSwitch : Matrix Corner Corner ℚ :=
  fun x y => if x = y then 0 else 1

/-- The eight global orbit sums are the side matrix units tensored with
the identity or the complete-graph adjacency on the four corners.
Two corner changes have three returns and two paths to any other corner. -/
theorem global_orbit_sum_basis :
    (∃ b : Module.Basis (Fin 2 × Fin 2 × Bool) ℚ Full,
      ∀ s t d, (b (s,t,d)).val =
        Matrix.single s t (1 : ℚ) ⊗ₖ (if d then 1 else cornerSwitch)) ∧
      cornerSwitch * cornerSwitch = (3 : ℚ) • (1 : Matrix Corner Corner ℚ) + (2 : ℚ) • cornerSwitch := by
  obtain ⟨coordinates, entry⟩ := flat_coordinates.2.2
  refine ⟨⟨(Pi.basisFun ℚ (Fin 2 × Fin 2 × Bool)).map coordinates.symm, ?_⟩, ?_⟩
  · intro s t d
    let block : Operator := Matrix.single s t (1 : ℚ) ⊗ₖ (if d then 1 else cornerSwitch)
    have invariant : block ∈ Full := by
      apply fixed_of_invariant
      intro g i j x y
      change block (i,g x) (j,g y) = block (i,x) (j,y)
      cases d <;> simp [block, Matrix.one_apply, cornerSwitch]
    change ((Pi.basisFun ℚ (Fin 2 × Fin 2 × Bool)).map coordinates.symm (s,t,d)).val = block
    rw [Module.Basis.map_apply, Pi.basisFun_apply]
    have matched : coordinates.symm (Pi.single (s,t,d) (1 : ℚ)) =
        (⟨block, invariant⟩ : Full) := by
      apply coordinates.injective
      rw [LinearEquiv.apply_symm_apply]
      funext ⟨i,j,b⟩
      rw [entry]
      change (Pi.single (s,t,d) (1 : ℚ) : (Fin 2 × Fin 2 × Bool) → ℚ) (i,j,b) =
        block (i,(0,0)) (j,if b then (0,0) else (0,1))
      cases b <;> cases d <;> by_cases hi : i = s <;> by_cases hj : j = t <;>
        simp [block, Matrix.single_apply, cornerSwitch,
          Pi.single_apply, hi, hj, eq_comm]
    exact congrArg (fun A : Full => A.val) matched
  · ext ⟨a,b⟩ ⟨c,d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [cornerSwitch, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.one_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two]

end
end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.AlgebraicCommutants
