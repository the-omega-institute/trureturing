/- GID: D5/S3/Combinatorics/SubspaceCodes/ProjectiveMultiplierTransport
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SubspaceCodes/ProjectiveMultiplierTransport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Projective changes of multiplier preserve scalar-intersection dimensions. -/

import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Ring

/-! # Projective transport of scalar intersections

For an `F`-subspace `U` of a field extension `K`, the vectors `x ∈ U` with
`α * x ∈ U` form a subspace. A fractional linear change of `α` transports this
subspace by multiplication with its nonzero denominator.

This gives an orbit reduction for the multiplier search associated with the
cyclic subspace-code existence problem in §9(2) of
https://arxiv.org/html/2501.03802v1#S9. It does not settle that existence problem.
-/

namespace D5.S3.Combinatorics.SubspaceCodes.ProjectiveMultiplierTransport

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- The vectors of `U` whose product with `α` also belongs to `U`. -/
def multiplierSubspace (U : Submodule F K) (α : K) : Submodule F K :=
  U ⊓ U.comap (LinearMap.mulLeft F α)

/-- Multiplication by the denominator of a projective change of multiplier,
restricted to the corresponding scalar-intersection subspaces. -/
noncomputable def projectiveMultiplierEquiv (U : Submodule F K) (α : K)
    (a b c e : F) (hdet : a * e - b * c ≠ 0)
    (hu : c • α + algebraMap F K e ≠ 0) :
    multiplierSubspace U α ≃ₗ[F]
      multiplierSubspace U ((a • α + algebraMap F K b) /
        (c • α + algebraMap F K e)) := by
  let u := c • α + algebraMap F K e
  let β := (a • α + algebraMap F K b) / u
  let E : K ≃ₗ[F] K := (Units.mk0 u hu).mulLeftLinearEquiv F K
  have hβ (x : K) : β * (u * x) = a • (α * x) + b • x := by
    dsimp [β]
    rw [← mul_assoc, div_mul_cancel₀ _ hu]
    simp only [Algebra.smul_def, add_mul, mul_assoc]
  have hmem (x : K) : x ∈ multiplierSubspace U α ↔
      u * x ∈ multiplierSubspace U β := by
    change (x ∈ U ∧ α * x ∈ U) ↔ (u * x ∈ U ∧ β * (u * x) ∈ U)
    constructor
    · rintro ⟨hx, hαx⟩
      constructor
      · simpa only [u, Algebra.smul_def, add_mul, mul_assoc] using
          U.add_mem (U.smul_mem c hαx) (U.smul_mem e hx)
      · rw [hβ]
        exact U.add_mem (U.smul_mem a hαx) (U.smul_mem b hx)
    · rintro ⟨hy, hβy⟩
      have hx : (a * e - b * c) • x ∈ U := by
        convert U.sub_mem (U.smul_mem a hy) (U.smul_mem c hβy) using 1
        rw [hβ]
        simp only [u, Algebra.smul_def, map_sub, map_mul]
        ring
      have hαx : (a * e - b * c) • (α * x) ∈ U := by
        convert U.sub_mem (U.smul_mem e hβy) (U.smul_mem b hy) using 1
        rw [hβ]
        simp only [u, Algebra.smul_def, map_sub, map_mul]
        ring
      exact ⟨(U.smul_mem_iff hdet).mp hx, (U.smul_mem_iff hdet).mp hαx⟩
  refine E.ofSubmodules (multiplierSubspace U α) (multiplierSubspace U β) ?_
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hmem x).mp hx
  · intro hy
    refine ⟨E.symm y, ?_, E.apply_symm_apply y⟩
    apply (hmem (E.symm y)).mpr
    change E (E.symm y) ∈ multiplierSubspace U β
    simpa only [E.apply_symm_apply] using hy

/-- The explicit projective transport acts by multiplication with `cα + e`
and preserves finrank. No finite-dimensionality hypothesis is needed. -/
theorem projective_multiplier_transport (U : Submodule F K) (α : K)
    (a b c e : F) (hdet : a * e - b * c ≠ 0)
    (hu : c • α + algebraMap F K e ≠ 0) :
    (∀ x : multiplierSubspace U α,
      (projectiveMultiplierEquiv U α a b c e hdet hu x : K) =
        (c • α + algebraMap F K e) * (x : K)) ∧
    Module.finrank F (multiplierSubspace U α) =
      Module.finrank F (multiplierSubspace U
        ((a • α + algebraMap F K b) / (c • α + algebraMap F K e))) :=
  ⟨fun _ => rfl, (projectiveMultiplierEquiv U α a b c e hdet hu).finrank_eq⟩

end D5.S3.Combinatorics.SubspaceCodes.ProjectiveMultiplierTransport
