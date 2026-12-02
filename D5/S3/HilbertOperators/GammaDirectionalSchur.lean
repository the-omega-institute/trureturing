/- GID: D5/S3/HilbertOperators/GammaDirectionalSchur
   generality: G
   mirror-B: D5/B/S3/HilbertOperators/GammaDirectionalSchur
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Analysis.InnerProductSpace.Projection.Basic]
   utility: none
   digest: Original zero-cell means control complete signed coupling after Gamma normalization. -/

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

namespace D5.S3.HilbertOperators.GammaDirectionalSchur

open RCLike
open scoped InnerProductSpace

variable {𝕜 H X : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private theorem re_inner_lower (u v : H) :
    -(‖u‖ * ‖v‖) ≤ re (inner 𝕜 u v) := by
  simpa only [norm_neg, inner_neg_left, map_neg, neg_neg] using
    (neg_le_neg (re_inner_le_norm (-u) v))

/-- Orthogonality to the image of the retained space tests the zero means of the
original vector after applying the symmetric change of coordinates. -/
private theorem apply_mem_orthogonal (S : Submodule 𝕜 H) (B : H →ₗ[𝕜] H)
    (hB : ∀ u v, inner 𝕜 (B u) v = inner 𝕜 u (B v))
    {w : H} (hw : w ∈ (S.map B)ᗮ) :
    B w ∈ Sᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  rw [← hB]
  exact Submodule.inner_right_of_mem_orthogonal
    (show B u ∈ S.map B from ⟨u, hu, rfl⟩) hw

/-- The zero-mean lower bound in the original coordinates pays the complete signed
coupling to the tail in the normalized form. The certificate keeps the joint
residual Gram of the coarse variable and the retained finite detail variable. -/
theorem nonnegative_of_directional_schur_bound
    (S : Submodule 𝕜 H) (B K : H →ₗ[𝕜] H)
    [(S.map B).HasOrthogonalProjection]
    (coarse : X → ℝ) (residual : X → H) (β τ : ℝ)
    (hτ : β < τ)
    (hB : ∀ u v, inner 𝕜 (B u) v = inner 𝕜 u (B v))
    (hK : ∀ u v, inner 𝕜 (K u) v = inner 𝕜 u (K v))
    (hKFloor : ∀ u, -(β * ‖u‖ ^ 2) ≤ re (inner 𝕜 u (K u)))
    (hMean : ∀ w, B w ∈ Sᗮ → τ * ‖B w‖ ^ 2 ≤ ‖w‖ ^ 2)
    (hFinite : ∀ x (y : S),
      let solution := B (B y)
      ‖residual x + K solution‖ ^ 2 / (τ - β) ≤
        coarse x + re (inner 𝕜 (y : H) solution) +
          re (inner 𝕜 solution (K solution)) + 2 * re (inner 𝕜 solution (residual x))) :
    ∀ x z, 0 ≤ coarse x + ‖z‖ ^ 2 +
      re (inner 𝕜 (B z) (K (B z))) + 2 * re (inner 𝕜 (B z) (residual x)) := by
  intro x z
  let v : H := (S.map B).starProjection z
  let w : H := z - v
  have hv : v ∈ S.map B := ((S.map B).orthogonalProjectionOnto z).property
  have hw : w ∈ (S.map B)ᗮ := (S.map B).sub_starProjection_mem_orthogonal z
  have hsplit : v + w = z := by simp [w]
  have hnorm : ‖v + w‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
    simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero v w
      (Submodule.inner_right_of_mem_orthogonal hv hw)
  let coupling := residual x + K (B v)
  have hdiag := hMean w (apply_mem_orthogonal S B hB hw)
  have hKdiag := hKFloor (B w)
  have hbudget : 2 * ‖B w‖ * ‖coupling‖ ≤
      (τ - β) * ‖B w‖ ^ 2 + ‖coupling‖ ^ 2 / (τ - β) := by
    simpa only [div_eq_mul_inv, mul_comm ((τ - β)⁻¹)] using
      (two_mul_le_add_mul_sq (a := ‖B w‖) (b := ‖coupling‖) (sub_pos.mpr hτ))
  have hcross := re_inner_lower (𝕜 := 𝕜) (B w) coupling
  have hfinite : ‖coupling‖ ^ 2 / (τ - β) ≤ coarse x + ‖v‖ ^ 2 +
      re (inner 𝕜 (B v) (K (B v))) + 2 * re (inner 𝕜 (B v) (residual x)) := by
    obtain ⟨y, hy, hyv⟩ := hv
    have hcomputed := hFinite x ⟨y, hy⟩
    change ‖residual x + K (B (B y))‖ ^ 2 / (τ - β) ≤ _ at hcomputed
    rw [← hB y (B y), inner_self_eq_norm_sq, hyv] at hcomputed
    exact hcomputed
  have hsymm : re (inner 𝕜 (B v) (K (B w))) = re (inner 𝕜 (B w) (K (B v))) := by
    rw [← hK (B v) (B w)]
    exact inner_re_symm _ _
  have hidentity :
      coarse x + ‖z‖ ^ 2 + re (inner 𝕜 (B z) (K (B z))) +
        2 * re (inner 𝕜 (B z) (residual x)) =
      coarse x + ‖v‖ ^ 2 + re (inner 𝕜 (B v) (K (B v))) +
        2 * re (inner 𝕜 (B v) (residual x)) +
      ‖w‖ ^ 2 + re (inner 𝕜 (B w) (K (B w))) +
        2 * re (inner 𝕜 (B w) coupling) := by
    rw [← hsplit, hnorm]
    simp only [coupling, map_add, inner_add_left, inner_add_right]
    linarith only [hsymm]
  rw [hidentity]
  rw [sub_mul] at hbudget
  linarith only [hfinite, hdiag, hKdiag, hbudget, hcross]

#print axioms nonnegative_of_directional_schur_bound


end D5.S3.HilbertOperators.GammaDirectionalSchur
