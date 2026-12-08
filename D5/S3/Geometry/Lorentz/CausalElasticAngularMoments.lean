/- GID: D5/S3/Geometry/Lorentz/CausalElasticAngularMoments
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/CausalElasticAngularMoments
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Weighted angular moments of transverse traceless elastic scattering. -/

module

public import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Geometry.Lorentz.CausalElasticAngularMoments

/-- A real transverse traceless quadratic in the plane orthogonal to the
longitudinal velocity axis. -/
def quadrupole (a b x y : ℝ) : ℝ := a * (x ^ 2 - y ^ 2) + 2 * b * x * y

/-- Averaging a transverse traceless quadratic over a quarter-turn orbit
eliminates its weighted scalar and vector moments. The scalar weight and
longitudinal velocity are common to the four points. The odd part under
a single transverse reflection gives the surviving cross-stress contrast. -/
theorem weighted_moments_and_cross (a b x y longitudinal weight : ℝ) :
    weight * (quadrupole a b x y + quadrupole a b (-y) x +
      quadrupole a b (-x) (-y) + quadrupole a b y (-x)) = 0 ∧
    weight * (longitudinal * quadrupole a b x y + longitudinal * quadrupole a b (-y) x +
      longitudinal * quadrupole a b (-x) (-y) + longitudinal * quadrupole a b y (-x)) = 0 ∧
    weight * (x * quadrupole a b x y - y * quadrupole a b (-y) x -
      x * quadrupole a b (-x) (-y) + y * quadrupole a b y (-x)) = 0 ∧
    weight * (y * quadrupole a b x y + x * quadrupole a b (-y) x -
      y * quadrupole a b (-x) (-y) - x * quadrupole a b y (-x)) = 0 ∧
    weight * (x * y * quadrupole a b x y - x * y * quadrupole a b x (-y)) =
      4 * weight * b * x ^ 2 * y ^ 2 := by
  unfold quadrupole
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

end D5.S3.Geometry.Lorentz.CausalElasticAngularMoments
