/- GID: D5/S3/Geometry/WrappedGyroscope/MatchedRowCollision
   generality: G
   mirror-B: D5/B/S3/Geometry/WrappedGyroscope/MatchedRowCollision
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One matched row aligns independent fixed projections on a subspace of controlled codimension. -/
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

noncomputable section

namespace D5.S3.Geometry.WrappedGyroscope.MatchedRowCollision

open Module Submodule
open scoped InnerProductSpace

/-- One equal-length pair aligns all signed readings on a subspace of codimension
at most the number of other row pairs. When fewer other rows than dimensions
are measured, the subspace contains a unit orientation. -/
theorem aligned_collision (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (m : ℕ) (a b : E) (A B : Fin m → E)
    (hab : ‖a‖ = ‖b‖) (hdim : m < finrank ℝ E) :
    ∃ (R : E ≃ₗᵢ[ℝ] E) (K : Submodule ℝ E), R a = b ∧
      finrank ℝ E ≤ finrank ℝ K + m ∧ (∃ x ∈ K, ‖x‖ = 1) ∧
      ∀ x ∈ K, inner ℝ a x = inner ℝ b (R x) ∧
        ∀ i, inner ℝ (A i) x = inner ℝ (B i) (R x) := by
  classical
  let R := (ℝ ∙ (a - b))ᗮ.reflection
  have align : R a = b := reflection_sub hab
  let F : E →ₗ[ℝ] (Fin m → ℝ) := LinearMap.pi fun i =>
    (innerSL ℝ (A i)).toLinearMap - (innerSL ℝ (B i)).toLinearMap.comp R.toLinearEquiv.toLinearMap
  have rank : finrank ℝ (Fin m → ℝ) = m := by simp
  have bound := F.finrank_range_add_finrank_ker
  have range_le := F.range.finrank_le
  rw [rank] at range_le
  have ker_live : F.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (rank.trans_lt hdim)
  obtain ⟨v, hv, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ker_live
  refine ⟨R, F.ker, align, by omega, ?_, ?_⟩
  · exact ⟨(‖v‖⁻¹ : ℝ) • v, F.ker.smul_mem _ hv, norm_smul_inv_norm ne⟩
  · intro x hx
    refine ⟨?_, ?_⟩
    · rw [← align, R.inner_map_map]
    · intro i
      have h := congrFun (LinearMap.mem_ker.mp hx) i
      exact sub_eq_zero.mp h

end D5.S3.Geometry.WrappedGyroscope.MatchedRowCollision
