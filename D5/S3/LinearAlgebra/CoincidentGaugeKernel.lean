/- GID: D5/S3/LinearAlgebra/CoincidentGaugeKernel
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/CoincidentGaugeKernel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The rank of the residual gauge map is the exact coincident kernel defect. -/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-! # The kernel defect at coincident auxiliary gauge roots -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.LinearAlgebra.CoincidentGaugeKernel

section Module

variable {R V W G : Type*} [Ring R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [AddCommGroup G] [Module R G]

/-- In source and target splittings, both auxiliary factors vanish at a shared root. -/
def coincidentSymbol (P : V ≃ₗ[R] W) (A : G →ₗ[R] W) (C : V →ₗ[R] G) :
    (V × G) →ₗ[R] (W × G) :=
  ((P.toLinearMap + A.comp C).comp (LinearMap.fst R V G)).prod 0

/-- The remaining compatibility equation for the gauge-condition amplitude. -/
def gaugeResidual (P : V ≃ₗ[R] W) (A : G →ₗ[R] W) (C : V →ₗ[R] G) : G →ₗ[R] G :=
  LinearMap.id + C.comp (P.symm.toLinearMap.comp A)

private theorem lift_constraint (P : V ≃ₗ[R] W) (A : G →ₗ[R] W) (C : V →ₗ[R] G)
    (x : (coincidentSymbol P A C).ker) :
    x.1.1 = -P.symm (A (C x.1.1)) := by
  have hx := congrArg Prod.fst (LinearMap.mem_ker.mp x.2)
  change P x.1.1 + A (C x.1.1) = 0 at hx
  apply P.injective
  rw [map_neg, LinearEquiv.apply_symm_apply]
  exact eq_neg_of_add_eq_zero_left hx

/-- Recover the shared-root kernel from the residual kernel and the free gauge parameter. -/
def kernelEquiv (P : V ≃ₗ[R] W) (A : G →ₗ[R] W) (C : V →ₗ[R] G) :
    (coincidentSymbol P A C).ker ≃ₗ[R] (gaugeResidual P A C).ker × G where
  toFun x :=
    (⟨C x.1.1, by
      rw [LinearMap.mem_ker]
      change C x.1.1 + C (P.symm (A (C x.1.1))) = 0
      nth_rw 1 [lift_constraint P A C x]
      rw [map_neg, neg_add_cancel]⟩, x.1.2)
  invFun y :=
    ⟨(-P.symm (A y.1.1), y.2), by
      have hy := LinearMap.mem_ker.mp y.1.2
      change y.1.1 + C (P.symm (A y.1.1)) = 0 at hy
      have hC : C (-P.symm (A y.1.1)) = y.1.1 := by
        simpa only [map_neg] using (eq_neg_of_add_eq_zero_left hy).symm
      rw [LinearMap.mem_ker]
      change (P (-P.symm (A y.1.1)) + A (C (-P.symm (A y.1.1))), (0 : G)) = 0
      simp [hC]⟩
  left_inv x := by
    apply Subtype.ext
    exact Prod.ext (lift_constraint P A C x).symm rfl
  right_inv y := by
    refine Prod.ext (Subtype.ext ?_) rfl
    have hy := LinearMap.mem_ker.mp y.1.2
    change y.1.1 + C (P.symm (A y.1.1)) = 0 at hy
    change C (-P.symm (A y.1.1)) = y.1.1
    simpa only [map_neg] using (eq_neg_of_add_eq_zero_left hy).symm
  map_add' x y := by
    exact Prod.ext (Subtype.ext (map_add C x.1.1 y.1.1)) rfl
  map_smul' r x := by
    exact Prod.ext (Subtype.ext (map_smul C r x.1.1)) rfl

end Module

/-- Each residual rank costs one of the twice-gauge-dimension polarizations. -/
theorem kernel_rank_defect {K V W G : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup G] [Module K G] [FiniteDimensional K G]
    (P : V ≃ₗ[K] W) (A : G →ₗ[K] W) (C : V →ₗ[K] G) :
    Module.finrank K (coincidentSymbol P A C).ker +
      Module.finrank K (gaugeResidual P A C).range = 2 * Module.finrank K G := by
  rw [(kernelEquiv P A C).finrank_eq, Module.finrank_prod]
  have h := (gaugeResidual P A C).finrank_range_add_finrank_ker
  omega

end D5.S3.LinearAlgebra.CoincidentGaugeKernel
