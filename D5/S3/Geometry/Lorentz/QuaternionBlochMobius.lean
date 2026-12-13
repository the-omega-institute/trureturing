/- GID: D5/S3/Geometry/Lorentz/QuaternionBlochMobius
   generality: I
   mirror-B: D5/B/S3/Geometry/Lorentz/QuaternionBlochMobius
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A positive Möbius denominator and the two ordered quaternion quotient identities. -/

import D5.S3.Geometry.Lorentz.QuaternionBlochCenter

open scoped Quaternion InnerProductSpace
open D5.S3.Geometry.Lorentz.QuaternionBlochCenter (BlochVec xyz)
open D5.S3.Geometry.Lorentz.QuaternionBoostFactor (ordered_polar_factor)

namespace D5.S3.Geometry.Lorentz.QuaternionBlochMobius

noncomputable section

def mobiusDen (a b : BlochVec) : ℝ :=
  1 + 2 * ⟪a, b⟫_ℝ + ‖a‖ ^ 2 * ‖b‖ ^ 2

def mobius (a b : BlochVec) : BlochVec :=
  (mobiusDen a b)⁻¹ •
    ((1 + 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2) • a + (1 - ‖a‖ ^ 2) • b)

/-- The pure imaginary quaternion with Pauli coordinates `v`. -/
def pure (v : BlochVec) : ℍ[ℝ] := ⟨0, v 0, v 1, v 2⟩

/-- With the second filter acting first, the pre-rotation and outgoing parameters
are the left and right quotients, respectively. -/
theorem ordered_quotients (w₁ w₂ : ℍ[ℝ]) (h₁ : w₁.re = 0) (h₂ : w₂.re = 0)
    (hn₁ : Quaternion.normSq w₁ < 1) (hn₂ : Quaternion.normSq w₂ < 1) :
    let c := 1 - w₁ * w₂
    let s := w₁ + w₂
    0 < mobiusDen (xyz w₁) (xyz w₂) ∧
      c⁻¹ * s = pure (mobius (xyz w₂) (xyz w₁)) ∧
      s * c⁻¹ = pure (mobius (xyz w₁) (xyz w₂)) := by
  dsimp only
  have hden : Quaternion.normSq (1 - w₁ * w₂) = mobiusDen (xyz w₁) (xyz w₂) := by
    rw [sub_eq_add_neg, Quaternion.normSq_add, Quaternion.normSq_neg, map_mul]
    simp [mobiusDen, xyz, EuclideanSpace.real_norm_sq_eq, Quaternion.normSq_def',
      PiLp.inner_apply, Fin.sum_univ_three, h₁, h₂]
    ring
  have hsym : mobiusDen (xyz w₂) (xyz w₁) = mobiusDen (xyz w₁) (xyz w₂) := by
    rw [mobiusDen, mobiusDen, real_inner_comm (xyz w₂), mul_comm (‖xyz w₂‖ ^ 2)]
  have hc := (ordered_polar_factor w₁ w₂ h₁ h₂ hn₁ hn₂).1
  refine ⟨hden ▸ Quaternion.normSq_nonneg.lt_of_ne' (Quaternion.normSq_ne_zero.mpr hc), ?_⟩
  constructor <;>
    simp only [mobius, hsym, ← hden, Quaternion.inv_def,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm] <;>
    apply Quaternion.ext <;>
      simp [pure, xyz, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply,
        Fin.sum_univ_three, h₁, h₂, hc] <;> ring

#print axioms ordered_quotients

end

end D5.S3.Geometry.Lorentz.QuaternionBlochMobius
