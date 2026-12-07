/- GID: D5/S3/VertexAlgebra/TwistedGround/RotationSeamFilter
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/TwistedGround/RotationSeamFilter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact finite rotation filtering and four ordered heterogeneous seam defects. -/

import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Abel

/-! The finite rotation average preserves precisely the sampled character whose
exponent is divisible by the sample count. This does not identify all preserved
characters with the ground space: positive multiples of the sample count alias.
The four-stage identity keeps the incoming average before every seam and splits
its transport defect into four separately propagated differences. No covariance
of the actual Q134 attachments, analytic convergence or ground extraction is
assumed or established here.

proof_shape: content; admission_basis: escape-witness. The exact character
filter combines the primitive-root divisibility criterion with geometric-sum
cancellation on arbitrary vectors. The heterogeneous four-stage identity
retains each seam's own averaged difference and its ordered propagation.
averaged_difference_eq is a consumed bind-only helper for that identity.
Finite Fourier filtering and telescoping are classical; no novelty is asserted.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace D5.S3.VertexAlgebra.TwistedGround.RotationSeamFilter

universe u₀ u₁ u₂ u₃ u₄

variable {E : Type u₀} {F : Type u₁}
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-- The first `N` samples, with the complex normalization `1/N`. -/
def rotationAverage (N : ℕ) (U : ℕ → E →ₗ[ℂ] F) : E →ₗ[ℂ] F :=
  (N : ℂ)⁻¹ • ∑ j ∈ Finset.range N, U j

/-- Exact rejection or preservation of an arbitrary sampled character vector. -/
theorem rotationAverage_character (N e : ℕ) (hN : 0 < N)
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ N) (U : ℕ → E →ₗ[ℂ] E) (x : E)
    (hx : ∀ j < N, U j x = (ζ ^ e) ^ j • x) :
    rotationAverage N U x = if N ∣ e then x else 0 := by
  classical
  have hcast : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have heval : rotationAverage N U x =
      ((N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, (ζ ^ e) ^ j) • x := by
    simp only [rotationAverage, LinearMap.smul_apply, LinearMap.sum_apply]
    rw [Finset.sum_congr rfl (fun j hj => hx j (Finset.mem_range.mp hj)),
      ← Finset.sum_smul, smul_smul]
  rw [heval]
  by_cases he : N ∣ e
  · rw [ite_eq_left he, (hζ.pow_eq_one_iff_dvd e).mpr he]
    simp [hcast]
  · have hne : ζ ^ e ≠ 1 := fun h => he ((hζ.pow_eq_one_iff_dvd e).mp h)
    have hperiod : (ζ ^ e) ^ N = 1 := by
      rw [← pow_mul, Nat.mul_comm e N, pow_mul, hζ.pow_eq_one, one_pow]
    have hsum : ∑ j ∈ Finset.range N, (ζ ^ e) ^ j = 0 := by
      have h := mul_neg_geom_sum (ζ ^ e) N
      rw [hperiod, sub_self] at h
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne.symm)
    simp [he, hsum]

/-- Average the outgoing-minus-incoming rotation discrepancy at one seam. -/
def averagedDifference (N : ℕ) (L : E →ₗ[ℂ] F)
    (Uout : ℕ → F →ₗ[ℂ] F) (Uin : ℕ → E →ₗ[ℂ] E) : E →ₗ[ℂ] F :=
  rotationAverage N (fun j => (Uout j).comp L - L.comp (Uin j))

theorem averaged_difference_eq (N : ℕ) (L : E →ₗ[ℂ] F)
    (Uout : ℕ → F →ₗ[ℂ] F) (Uin : ℕ → E →ₗ[ℂ] E) :
    averagedDifference N L Uout Uin =
      (rotationAverage N Uout).comp L - L.comp (rotationAverage N Uin) := by
  ext x
  simp [averagedDifference, rotationAverage, LinearMap.sum_apply,
    Finset.sum_sub_distrib, smul_sub, map_sum]

variable {E₀ : Type u₀} {E₁ : Type u₁} {E₂ : Type u₂}
  {E₃ : Type u₃} {E₄ : Type u₄}
  [AddCommGroup E₀] [Module ℂ E₀] [AddCommGroup E₁] [Module ℂ E₁]
  [AddCommGroup E₂] [Module ℂ E₂] [AddCommGroup E₃] [Module ℂ E₃]
  [AddCommGroup E₄] [Module ℂ E₄]

/-- Four consecutive seams, in the original order `L₄ L₃ L₂ L₁`.
No covariance or invertibility hypothesis is needed. -/
theorem four_stage_transport (N : ℕ)
    (L₁ : E₀ →ₗ[ℂ] E₁) (L₂ : E₁ →ₗ[ℂ] E₂)
    (L₃ : E₂ →ₗ[ℂ] E₃) (L₄ : E₃ →ₗ[ℂ] E₄)
    (U₀ : ℕ → E₀ →ₗ[ℂ] E₀) (U₁ : ℕ → E₁ →ₗ[ℂ] E₁)
    (U₂ : ℕ → E₂ →ₗ[ℂ] E₂) (U₃ : ℕ → E₃ →ₗ[ℂ] E₃)
    (U₄ : ℕ → E₄ →ₗ[ℂ] E₄) :
    (rotationAverage N U₄).comp (L₄.comp (L₃.comp (L₂.comp L₁))) -
      (L₄.comp (L₃.comp (L₂.comp L₁))).comp (rotationAverage N U₀) =
    (averagedDifference N L₄ U₄ U₃).comp (L₃.comp (L₂.comp L₁)) +
      L₄.comp ((averagedDifference N L₃ U₃ U₂).comp (L₂.comp L₁)) +
      L₄.comp (L₃.comp ((averagedDifference N L₂ U₂ U₁).comp L₁)) +
      L₄.comp (L₃.comp (L₂.comp (averagedDifference N L₁ U₁ U₀))) := by
  simp only [averaged_difference_eq]
  ext x
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, map_sub]
  abel

#print axioms rotationAverage_character
#print axioms averaged_difference_eq
#print axioms four_stage_transport

end D5.S3.VertexAlgebra.TwistedGround.RotationSeamFilter
