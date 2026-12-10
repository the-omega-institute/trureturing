/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/AlgebraicCommutants
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/AlgebraicCommutants
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The rational single-meridian commutant is a product of two four-by-four matrix algebras. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.AlgebraicCommutants

open D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants
noncomputable section
set_option autoImplicit false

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

end
end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.AlgebraicCommutants
