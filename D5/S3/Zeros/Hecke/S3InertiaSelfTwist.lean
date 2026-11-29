/- GID: D5/S3/Zeros/Hecke/S3InertiaSelfTwist
   generality: G
   mirror-B: D5/B/S3/Zeros/Hecke/S3InertiaSelfTwist
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: S3 sign self-twists preserve inertia Frobenius characteristic polynomials. -/

import D5.S3.Zeros.Hecke.S3MaskCriterion
import Mathlib.RepresentationTheory.Invariants
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! The explicit sign intertwiner transports inertia invariants and their Frobenius operators. -/

namespace D5.S3.Zeros.Hecke.S3InertiaSelfTwist

open S3MaskCriterion

noncomputable section

set_option maxRecDepth 10000

private abbrev S3 := Equiv.Perm (Fin 3)
private abbrev V := Fin 2 → ℚ

/-- The ordinary standard action multiplied by the rational sign character. -/
def signTwist : Representation ℚ (Equiv.Perm (Fin 3)) (Fin 2 → ℚ) where
  toFun σ := (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℚ) • standardRepresentation σ
  map_one' := by simp
  map_mul' σ τ := by
    simp only [map_mul, Units.val_mul, Int.cast_mul, smul_mul_smul_comm]

private def jMatrix : Matrix (Fin 2) (Fin 2) ℚ := !![1, 2; -2, -1]
private def jInverse : Matrix (Fin 2) (Fin 2) ℚ := !![-1 / 3, -2 / 3; 2 / 3, 1 / 3]

private def signIntertwiner : V ≃ₗ[ℚ] V :=
  Matrix.toLin'OfInv (M := jInverse) (M' := jMatrix)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1000000 in
-- Reduce all six permutation matrices and their rational coordinates in the kernel.
private theorem matrix_intertwines :
    ∀ σ : S3, jMatrix * LinearMap.toMatrix' (standardRepresentation σ) =
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℚ) •
        (LinearMap.toMatrix' (standardRepresentation σ) * jMatrix) := by
  decide +kernel

private theorem intertwines (σ : S3) (v : V) :
    signIntertwiner (standardRepresentation σ v) =
      signTwist σ (signIntertwiner v) := by
  have h : signIntertwiner.toLinearMap.comp (standardRepresentation σ) =
      (signTwist σ).comp signIntertwiner.toLinearMap := by
    change jMatrix.toLin'.comp (standardRepresentation σ) =
      ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℚ) • standardRepresentation σ).comp
        jMatrix.toLin'
    apply LinearMap.toMatrix'.injective
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, map_smul,
      LinearMap.toMatrix'_toLin', smul_mul_assoc]
    exact matrix_intertwines σ
  exact congrArg (fun f : Module.End ℚ V => f v) h

private def inertiaIntertwiner {G : Type*} [Group G]
    (π : G →* S3) (I : Subgroup G) :
    Representation.invariants ((standardRepresentation.comp π).comp I.subtype) ≃ₗ[ℚ]
      Representation.invariants ((signTwist.comp π).comp I.subtype) where
  toFun v := ⟨signIntertwiner (v : V), fun i => by
    change signTwist (π i) (signIntertwiner (v : V)) = signIntertwiner (v : V)
    rw [← intertwines]
    exact congrArg signIntertwiner (v.property i)⟩
  invFun w := ⟨signIntertwiner.symm (w : V), fun i => by
    change standardRepresentation (π i) (signIntertwiner.symm (w : V)) =
      signIntertwiner.symm (w : V)
    apply signIntertwiner.injective
    rw [intertwines, signIntertwiner.apply_symm_apply]
    exact w.property i⟩
  left_inv v := Subtype.ext (signIntertwiner.symm_apply_apply (v : V))
  right_inv w := Subtype.ext (signIntertwiner.apply_symm_apply (w : V))
  map_add' v w := Subtype.ext (signIntertwiner.map_add (v : V) (w : V))
  map_smul' c v := Subtype.ext (signIntertwiner.map_smul c (v : V))

/-- An element normalizing the inertia image acts on the actual invariant subspace. -/
def inertiaFrobenius {G : Type*} [Group G]
    (ρ : Representation ℚ (Equiv.Perm (Fin 3)) (Fin 2 → ℚ))
    (π : G →* Equiv.Perm (Fin 3)) (I : Subgroup G)
    (φ : G) (hφ : π φ ∈ Subgroup.normalizer (I.map π : Set (Equiv.Perm (Fin 3)))) :
    Module.End ℚ (Representation.invariants ((ρ.comp π).comp I.subtype)) :=
  (ρ (π φ)).restrict fun v hv i => by
    have hpi : π (i : G) ∈ I.map π := ⟨i, i.property, rfl⟩
    have hi : (π φ)⁻¹ * π (i : G) * π φ ∈ I.map π :=
      ((Subgroup.mem_normalizer_iff''.mp hφ) _).mp hpi
    rcases hi with ⟨j, hj, hjπ⟩
    have hfix := hv ⟨j, hj⟩
    change ρ (π j) v = v at hfix
    rw [hjπ] at hfix
    change ρ (π (i : G)) (ρ (π φ) v) = ρ (π φ) v
    calc
      ρ (π (i : G)) (ρ (π φ) v) = ρ (π (i : G) * π φ) v := by rw [map_mul]; rfl
      _ = ρ (π φ * ((π φ)⁻¹ * π (i : G) * π φ)) v := by simp [← mul_assoc]
      _ = ρ (π φ) (ρ ((π φ)⁻¹ * π (i : G) * π φ) v) := by rw [map_mul]; rfl
      _ = ρ (π φ) v := by rw [hfix]

/-- The sign self-twist preserves the full Frobenius characteristic polynomial,
including when inertia acts nontrivially. Neither group needs to be finite. -/
theorem inertia_frobenius_charpoly_eq {G : Type*} [Group G]
    (π : G →* Equiv.Perm (Fin 3)) (I : Subgroup G)
    (φ : G) (hφ : π φ ∈ Subgroup.normalizer (I.map π : Set (Equiv.Perm (Fin 3)))) :
    (inertiaFrobenius standardRepresentation π I φ hφ).charpoly =
      (inertiaFrobenius signTwist π I φ hφ).charpoly := by
  let e := inertiaIntertwiner π I
  have hconj : e.conj (inertiaFrobenius standardRepresentation π I φ hφ) =
      inertiaFrobenius signTwist π I φ hφ := by
    ext w : 1
    apply Subtype.ext
    change signIntertwiner
        (standardRepresentation (π φ) (signIntertwiner.symm (w : V))) =
      signTwist (π φ) (w : V)
    rw [intertwines, signIntertwiner.apply_symm_apply]
  rw [← hconj, e.charpoly_conj]

#print axioms inertia_frobenius_charpoly_eq

end
end D5.S3.Zeros.Hecke.S3InertiaSelfTwist
