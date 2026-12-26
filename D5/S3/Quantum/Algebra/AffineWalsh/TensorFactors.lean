/- GID: D5/S3/Quantum/Algebra/AffineWalsh/TensorFactors
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/TensorFactors
   mirror-E: none(waiver:exact-affine-tensor-factorization)
   anchors: []
   utility: none
   digest: The ordered tensor product of the one-axis affine algebras is the three-axis affine matrix algebra. -/

import D5.S3.Quantum.Algebra.AffineWalsh.ImageDimension
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace D5.S3.Quantum.Algebra.AffineWalsh
open Matrix
open scoped TensorProduct Kronecker

section Kronecker
variable {K I J : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private def generatedKronHom (X : Set (Matrix I I K)) (Y : Set (Matrix J J K)) :
    (↥(Algebra.adjoin K X) ⊗[K] ↥(Algebra.adjoin K Y)) →ₐ[K] Matrix (I × J) (I × J) K :=
  (Matrix.kroneckerAlgEquiv I J K).toAlgHom.comp
    (Algebra.TensorProduct.map (Algebra.adjoin K X).val (Algebra.adjoin K Y).val)

private theorem generatedKronHom_tmul (X : Set (Matrix I I K)) (Y : Set (Matrix J J K))
    (a : Algebra.adjoin K X) (b : Algebra.adjoin K Y) :
    generatedKronHom X Y (a ⊗ₜ[K] b) =
      (a : Matrix I I K) ⊗ₖ (b : Matrix J J K) := by
  simp [generatedKronHom]

private theorem generatedKronHom_injective (X : Set (Matrix I I K)) (Y : Set (Matrix J J K)) :
    Function.Injective (generatedKronHom X Y) := by
  have h := TensorProduct.map_injective_of_flat_flat
    (Algebra.adjoin K X).val.toLinearMap (Algebra.adjoin K Y).val.toLinearMap
    Subtype.val_injective Subtype.val_injective
  exact (Matrix.kroneckerAlgEquiv I J K).injective.comp h

private theorem generatedKronHom_range (X : Set (Matrix I I K)) (Y : Set (Matrix J J K))
    (hX : 1 ∈ X) (hY : 1 ∈ Y) :
    (generatedKronHom X Y).range = Algebra.adjoin K (Set.image2 (· ⊗ₖ ·) X Y) := by
  let e := (Matrix.kroneckerAlgEquiv I J K).toAlgHom
  let left : Matrix I I K →ₐ[K] Matrix (I × J) (I × J) K :=
    e.comp Algebra.TensorProduct.includeLeft
  let right : Matrix J J K →ₐ[K] Matrix (I × J) (I × J) K :=
    e.comp Algebra.TensorProduct.includeRight
  apply le_antisymm
  · have hl : (Algebra.adjoin K X).map left ≤ Algebra.adjoin K (Set.image2 (· ⊗ₖ ·) X Y) := by
      rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
      rintro _ ⟨a, ha, rfl⟩
      exact Algebra.subset_adjoin (Set.mem_image2_of_mem ha hY)
    have hr : (Algebra.adjoin K Y).map right ≤ Algebra.adjoin K (Set.image2 (· ⊗ₖ ·) X Y) := by
      rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
      rintro _ ⟨b, hb, rfl⟩
      exact Algebra.subset_adjoin (Set.mem_image2_of_mem hX hb)
    change (e.comp (Algebra.TensorProduct.map (Algebra.adjoin K X).val
      (Algebra.adjoin K Y).val)).range ≤ _
    rw [AlgHom.range_comp, Algebra.TensorProduct.map_range, Algebra.map_sup,
      ← AlgHom.range_comp, ← AlgHom.range_comp,
      ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, Subalgebra.range_comp_val, Subalgebra.range_comp_val]
    exact sup_le hl hr
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨⟨a, Algebra.subset_adjoin ha⟩ ⊗ₜ[K] ⟨b, Algebra.subset_adjoin hb⟩,
      generatedKronHom_tmul X Y _ _⟩

private noncomputable def generatedKronEquiv (X : Set (Matrix I I K)) (Y : Set (Matrix J J K))
    (hX : 1 ∈ X) (hY : 1 ∈ Y) :
    ↥(Algebra.adjoin K X) ⊗[K] ↥(Algebra.adjoin K Y) ≃ₐ[K]
      Algebra.adjoin K (Set.image2 (· ⊗ₖ ·) X Y) :=
  (AlgEquiv.ofInjective (generatedKronHom X Y) (generatedKronHom_injective X Y)).trans
    (Subalgebra.equivOfEq _ _ (generatedKronHom_range X Y hX hY))

private theorem generatedKronEquiv_tmul (X : Set (Matrix I I K)) (Y : Set (Matrix J J K))
    (hX : 1 ∈ X) (hY : 1 ∈ Y) (a : Algebra.adjoin K X) (b : Algebra.adjoin K Y) :
    ↑(generatedKronEquiv X Y hX hY (a ⊗ₜ[K] b)) = (a : Matrix I I K) ⊗ₖ (b : Matrix J J K) :=
  generatedKronHom_tmul X Y a b

end Kronecker

section Affine
variable (K : Type*) [Field K] [CharZero K]

private abbrev Axis := Fin 4
private abbrev AxisMatrix := Matrix Axis Axis K
private abbrev forwardAxisGenerators : Set (AxisMatrix K) :=
  Set.range fun ab : Axis × Axis => (Algebra.ofId ℚ K).mapMatrix (affineAxis ab.1 ab.2)

abbrev axisAffineAlgebra : Subalgebra K (AxisMatrix K) := Algebra.adjoin K (forwardAxisGenerators K)

private abbrev pairGen : Set (Matrix (Axis × Axis) (Axis × Axis) K) :=
  Set.image2 (· ⊗ₖ ·) (forwardAxisGenerators K) (forwardAxisGenerators K)
private abbrev tripleGen : Set (Matrix Cell Cell K) :=
  Set.image2 (· ⊗ₖ ·) (forwardAxisGenerators K) (pairGen K)

private theorem forwardAxisOneMem : (1 : AxisMatrix K) ∈ forwardAxisGenerators K := by
  have h : affineAxis 1 0 = 1 := by decide +kernel
  refine ⟨(1, 0), ?_⟩
  change (Algebra.ofId ℚ K).mapMatrix (affineAxis 1 0) = 1
  rw [h, map_one]

private theorem pairOneMem : (1 : Matrix (Axis × Axis) (Axis × Axis) K) ∈ pairGen K := by
  rw [← Matrix.one_kronecker_one (α := K)]
  exact Set.mem_image2_of_mem (forwardAxisOneMem K) (forwardAxisOneMem K)

private theorem lift_forwardAffine_eq_tensor (a b : Cell) :
    (Algebra.ofId ℚ K).mapMatrix (forwardAffine a b) =
      (Algebra.ofId ℚ K).mapMatrix (affineAxis a.1 b.1) ⊗ₖ
        ((Algebra.ofId ℚ K).mapMatrix (affineAxis a.2.1 b.2.1) ⊗ₖ
          (Algebra.ofId ℚ K).mapMatrix (affineAxis a.2.2 b.2.2)) := by
  rw [forwardAffine_eq_tensor]
  ext i j
  simp [map_mul]

private theorem tripleGen_eq : tripleGen K = (Algebra.ofId ℚ K).mapMatrix '' forwardGenerators := by
  ext M
  constructor
  · rintro ⟨_, ⟨⟨a1, b1⟩, rfl⟩, _, ⟨_, ⟨⟨a2, b2⟩, rfl⟩, _, ⟨⟨a3, b3⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨forwardAffine (a1, a2, a3) (b1, b2, b3), ⟨((a1, a2, a3), (b1, b2, b3)), rfl⟩, lift_forwardAffine_eq_tensor K ..⟩
  · rintro ⟨_, ⟨⟨a, b⟩, rfl⟩, rfl⟩
    rw [lift_forwardAffine_eq_tensor]
    exact Set.mem_image2_of_mem ⟨(a.1, b.1), rfl⟩
      (Set.mem_image2_of_mem ⟨(a.2.1, b.2.1), rfl⟩ ⟨(a.2.2, b.2.2), rfl⟩)

/-- The concrete one-axis affine operator algebras tensor to the three-axis affine algebra. -/
private noncomputable def affineTensorAdjoinEquiv :
    ↥(axisAffineAlgebra K) ⊗[K] (↥(axisAffineAlgebra K) ⊗[K] ↥(axisAffineAlgebra K)) ≃ₐ[K]
      Algebra.adjoin K ((Algebra.ofId ℚ K).mapMatrix '' forwardGenerators) :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : axisAffineAlgebra K ≃ₐ[K] axisAffineAlgebra K)
    (generatedKronEquiv (forwardAxisGenerators K) (forwardAxisGenerators K)
      (forwardAxisOneMem K) (forwardAxisOneMem K))).trans
    ((generatedKronEquiv (forwardAxisGenerators K) (pairGen K)
      (forwardAxisOneMem K) (pairOneMem K)).trans
      (Subalgebra.equivOfEq _ _ (congrArg (Algebra.adjoin K) (tripleGen_eq K))))

private theorem affineTensorAdjoinEquiv_tmul (x y z : axisAffineAlgebra K) :
    (affineTensorAdjoinEquiv K (x ⊗ₜ[K] (y ⊗ₜ[K] z)) : Matrix Cell Cell K) =
      (x : AxisMatrix K) ⊗ₖ ((y : AxisMatrix K) ⊗ₖ (z : AxisMatrix K)) := by
  simp [affineTensorAdjoinEquiv, generatedKronEquiv_tmul]

theorem finrank_axisAffineAlgebra : Module.finrank K (axisAffineAlgebra K) = 13 := by
  have h := (affineTensorAdjoinEquiv K).toLinearEquiv.finrank_eq
  rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct, finrank_affine_algebra] at h
  apply Nat.pow_left_injective (n := 3) (by decide)
  simpa [pow_succ, mul_comm, mul_left_comm] using h


end Affine

/-- The target is the represented quotient algebra of the actual encoded affine monoid. -/
noncomputable def affineTensorAlgebraEquiv (K : Type*) [Field K] [CharZero K] :
    ↥(axisAffineAlgebra K) ⊗[K] (↥(axisAffineAlgebra K) ⊗[K] ↥(axisAffineAlgebra K)) ≃ₐ[K]
      (affineMonoidAlgebraHom K).range :=
  (affineTensorAdjoinEquiv K).trans
    (Subalgebra.equivOfEq _ _ (affineMonoidAlgebraHom_algebraRange K).symm)

theorem affineTensorAlgebraEquiv_tmul (K : Type*) [Field K] [CharZero K]
    (x y z : axisAffineAlgebra K) :
    (affineTensorAlgebraEquiv K (x ⊗ₜ[K] (y ⊗ₜ[K] z)) : Matrix Cell Cell K) =
      (x : AxisMatrix K) ⊗ₖ ((y : AxisMatrix K) ⊗ₖ (z : AxisMatrix K)) :=
  affineTensorAdjoinEquiv_tmul K x y z


end D5.S3.Quantum.Algebra.AffineWalsh
