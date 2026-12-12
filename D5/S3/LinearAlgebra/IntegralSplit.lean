/- GID: D5/S3/LinearAlgebra/IntegralSplit
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/IntegralSplit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Integral splitting and matrix changes of basis for maps with free cokernel. -/

module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Integral splitting with free cokernel

Over a principal ideal domain, the range and cokernel supply projective targets
for the two surjections associated with a linear map. Splitting both gives a
common range coordinate on which the original map acts as the identity.
-/

set_option autoImplicit false

public section

namespace D5.S3.LinearAlgebra.IntegralSplit

open LinearMap

variable {R M N : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The domain and codomain split with the same range summand.
The first domain coordinate is the range restriction, and the second
codomain coordinate is the quotient map. -/
theorem exists_split [Module.Free R N] [Module.Finite R N]
    (f : M →ₗ[R] N) [Module.Free R (N ⧸ range f)] :
    ∃ (eM : M ≃ₗ[R] range f × ker f) (eN : N ≃ₗ[R] range f × (N ⧸ range f)),
      (∀ x, (eM x).1 = f.rangeRestrict x) ∧
      (∀ y, (eN y).2 = (range f).mkQ y) ∧
      (∀ x, eN (f x) = ((eM x).1, 0)) := by
  let rangeBasis := (range f).basisOfPid (Module.finBasis R N)
  let _ : Module.Free R (range f) := Module.Free.of_basis rangeBasis.2
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨t, ht⟩ := (range f).mkQ.exists_rightInverse_of_surjective
    (range_eq_top.mpr (range f).mkQ_surjective)
  have hM : Function.Exact (ker f).subtype f.rangeRestrict := by
    rw [LinearMap.exact_iff, Submodule.range_subtype, ker_rangeRestrict]
  obtain ⟨e, _, he⟩ := hM.splitSurjectiveEquiv (ker f).subtype_injective ⟨s, hs⟩
  obtain ⟨eN, heN, hquot⟩ :=
    (exact_subtype_mkQ (range f)).splitSurjectiveEquiv
      (range f).subtype_injective ⟨t, ht⟩
  let eM := e.trans (LinearEquiv.prodComm R (ker f) (range f))
  have hfst (x : M) : (eM x).1 = f.rangeRestrict x := (LinearMap.congr_fun he x).symm
  refine ⟨eM, eN, hfst, fun y => (LinearMap.congr_fun hquot y).symm, ?_⟩
  intro x
  rw [hfst]
  have h := LinearMap.congr_fun heN (f.rangeRestrict x)
  change f x = eN.symm (f.rangeRestrict x, 0) at h
  exact (congrArg eN h).trans (eN.apply_symm_apply _)

/-- In any finite source and target bases, the matrix of `f` becomes an identity
block with zero off-block entries. The changes of basis have two-sided inverses
over the same ring. The new indices are ordered by range, then kernel or cokernel. -/
theorem exists_block_matrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (f : M →ₗ[R] N) [Module.Free R (N ⧸ range f)]
    (bM : Module.Basis ι R M) (bN : Module.Basis κ R N) :
    let r := Module.finrank R (range f)
    let k := Module.finrank R (ker f)
    let c := Module.finrank R (N ⧸ range f)
    ∃ (L : Matrix (Fin r ⊕ Fin c) κ R) (L' : Matrix κ (Fin r ⊕ Fin c) R)
      (S : Matrix ι (Fin r ⊕ Fin k) R) (S' : Matrix (Fin r ⊕ Fin k) ι R),
      L * L' = 1 ∧ L' * L = 1 ∧ S * S' = 1 ∧ S' * S = 1 ∧
      L * f.toMatrix bM bN * S = Matrix.fromBlocks 1 0 0 0 := by
  let _ : Module.Free R N := Module.Free.of_basis bN
  let _ : Module.Finite R N := Module.Finite.of_basis bN
  obtain ⟨eM, eN, _, _, hsplit⟩ := exists_split f
  obtain ⟨r, bRange⟩ := (range f).basisOfPid bN
  obtain ⟨k, bKer⟩ := (ker f).basisOfPid bM
  have hr : Module.finrank R (range f) = r := by
    simpa using Module.finrank_eq_card_basis bRange
  have hk : Module.finrank R (ker f) = k := by
    simpa using Module.finrank_eq_card_basis bKer
  subst r k
  let bCoker := Module.finBasis R (N ⧸ range f)
  let bSource := (bRange.prod bKer).map eM.symm
  let bTarget := (bRange.prod bCoker).map eN.symm
  refine ⟨bTarget.toMatrix bN, bN.toMatrix bTarget,
    bM.toMatrix bSource, bSource.toMatrix bM, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try exact Module.Basis.toMatrix_mul_toMatrix_flip _ _
  rw [basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  have hcoord (x : range f × ker f) : eN (f (eM.symm x)) = (x.1, 0) := by
    rw [hsplit, eM.apply_symm_apply]
  ext i j
  simp only [LinearMap.toMatrix_apply, bSource, bTarget, Module.Basis.map_apply,
    Module.Basis.map_repr, LinearEquiv.symm_symm, LinearEquiv.trans_apply]
  rw [hcoord]
  cases i <;> cases j <;>
    simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Finsupp.single_apply, eq_comm]

end D5.S3.LinearAlgebra.IntegralSplit
