import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic

namespace D5.S3.Geometry.WrappedGyroscope.RationalWaistTangentNorm

open Matrix
open scoped Matrix

/-- Nonzero rational perpendicular tangent vectors at a rational unit vector
have squared lengths in the same rational square class. -/
theorem tangent_ratio (base incoming outgoing : Fin 3 → ℚ)
    (base_unit : base ⬝ᵥ base = 1)
    (incoming_tangent : base ⬝ᵥ incoming = 0)
    (outgoing_tangent : base ⬝ᵥ outgoing = 0)
    (right_join : incoming ⬝ᵥ outgoing = 0)
    (incoming_nonzero : incoming ⬝ᵥ incoming ≠ 0)
    (outgoing_nonzero : outgoing ⬝ᵥ outgoing ≠ 0) :
    ∃ scale : ℚ, scale ≠ 0 ∧
      (outgoing ⬝ᵥ outgoing) = scale ^ 2 * (incoming ⬝ᵥ incoming) := by
  have cross_norm : (base ⨯₃ incoming) ⬝ᵥ (base ⨯₃ incoming) = incoming ⬝ᵥ incoming := by
    rw [cross_dot_cross, base_unit, incoming_tangent]
    ring
  have cross_nonzero : base ⨯₃ incoming ≠ 0 := by
    intro vanish
    rw [vanish, zero_dotProduct] at cross_norm
    exact incoming_nonzero cross_norm.symm
  have cross_vanish : (base ⨯₃ incoming) ⨯₃ outgoing = 0 := by
    rw [cross_cross_eq_smul_sub_smul, outgoing_tangent, right_join]
    simp
  have dependent : ¬ LinearIndependent ℚ ![base ⨯₃ incoming, outgoing] := by
    intro independent
    exact (crossProduct_ne_zero_iff_linearIndependent.mpr independent) cross_vanish
  obtain ⟨scale, scale_cross⟩ : ∃ scale : ℚ, scale • (base ⨯₃ incoming) = outgoing := by
    simpa only [LinearIndependent.pair_iff' cross_nonzero, not_forall_not] using dependent
  have scale_nonzero : scale ≠ 0 := by
    intro vanish
    rw [vanish, zero_smul] at scale_cross
    apply outgoing_nonzero
    rw [← scale_cross, zero_dotProduct]
  refine ⟨scale, scale_nonzero, ?_⟩
  rw [← scale_cross, ← cross_norm]
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro index _
  ring

end D5.S3.Geometry.WrappedGyroscope.RationalWaistTangentNorm
