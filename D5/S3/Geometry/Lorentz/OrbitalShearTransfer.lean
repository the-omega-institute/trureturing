/- GID: D5/S3/Geometry/Lorentz/OrbitalShearTransfer
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/OrbitalShearTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fixed-momentum axial orbital recoil and cross-shear realizability. -/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Geometry.Lorentz.OrbitalShearTransfer

/-- At a fixed squared momentum, the normalized orbital charge fixes one
transverse component. The signed cross shear can be realized exactly
when its square satisfies the resulting product constraint. -/
theorem orbital_shear_iff (momentumSq axial shear : ℝ) :
    (∃ transverse : ℝ, transverse * transverse + axial * axial = momentumSq ∧
      transverse * axial = shear) ↔
    (axial * axial ≤ momentumSq ∧
      shear * shear = axial * axial * (momentumSq - axial * axial)) := by
  constructor
  · rintro ⟨transverse, hmomentum, rfl⟩
    refine ⟨by linarith [mul_self_nonneg transverse], ?_⟩
    calc
      (transverse * axial) * (transverse * axial) =
          axial * axial * (transverse * transverse) := by ring
      _ = axial * axial * (momentumSq - axial * axial) := by
        rw [show transverse * transverse = momentumSq - axial * axial by linarith]
  · rintro ⟨hbound, hshear⟩
    by_cases haxial : axial = 0
    · subst axial
      have hmomentum : 0 ≤ momentumSq := by simpa using hbound
      have hzero : shear = 0 := by
        have hproduct : shear * shear = 0 := by simpa using hshear
        exact (mul_eq_zero.mp hproduct).elim id id
      refine ⟨Real.sqrt momentumSq, ?_, by simp [hzero]⟩
      simpa [pow_two] using Real.sq_sqrt hmomentum
    · let transverse := shear / axial
      have hproduct : transverse * axial = shear := div_mul_cancel₀ _ haxial
      have hdifference :
          (transverse * transverse - (momentumSq - axial * axial)) * (axial * axial) = 0 := by
        calc
          _ = (transverse * axial) * (transverse * axial) -
                axial * axial * (momentumSq - axial * axial) := by ring
          _ = 0 := by rw [hproduct, hshear, sub_self]
      have hzero := (mul_eq_zero.mp hdifference).resolve_right (mul_ne_zero haxial haxial)
      exact ⟨transverse, by linarith, hproduct⟩

end D5.S3.Geometry.Lorentz.OrbitalShearTransfer
