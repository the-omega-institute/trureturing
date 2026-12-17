/- GID: D5/S3/Geometry/UnitQuaternions/SignedRadialEdgeCoordinates
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/SignedRadialEdgeCoordinates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.Quaternion]
   utility: none
   digest: Computes both signed radial edge coefficients before division by the chart factors. -/
import Mathlib.Algebra.Quaternion
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-! Signed radial edge coordinates over a commutative coefficient ring. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Quaternion

namespace D5.S3.Geometry.UnitQuaternions.SignedRadialEdgeCoordinates

private theorem pole_edge_numerator {Q : Type*} [Ring Q] (b v w : Q)
    (hb : b * b = -1) (hv : v * v = -1) (hw : w * w = -1) :
    (1 - b * w) * (1 - w * v) * (1 - v * b) =
      (1 - b * w) * (1 - v * b) - b * ((1 - b * w) * (1 - v * b)) * b := by
  have hw' : (1 - b * w) * w = b * (1 - b * w) := by
    calc
      _ = w - b * (w * w) := by noncomm_ring
      _ = b - (b * b) * w := by simp [hw, hb, add_comm]
      _ = _ := by noncomm_ring
  have hv' : v * (1 - v * b) = (1 - v * b) * b := by
    calc
      _ = v - (v * v) * b := by noncomm_ring
      _ = b - v * (b * b) := by simp [hv, hb, add_comm]
      _ = _ := by noncomm_ring
  calc
    _ = (1 - b * w) * (1 - v * b) - ((1 - b * w) * w) * (v * (1 - v * b)) := by
      noncomm_ring
    _ = _ := by rw [hw', hv'] <;> noncomm_ring

private theorem pure_unit_sq {R : Type*} [CommRing R] (v : ℍ[R])
    (hre : v.re = 0) (hnorm : Quaternion.normSq v = 1) : v * v = -1 := by
  have hsum : v.imI * v.imI + v.imJ * v.imJ + v.imK * v.imK = 1 := by
    simpa [Quaternion.normSq_def', hre, pow_two] using hnorm
  apply Quaternion.ext
  · simp [hre]
    linear_combination -hsum
  all_goals simp [hre] <;> ring

/-- The raw radial edge in the chart at the unit `k` axis has just its real and
axial coefficients. The latter retains the oriented area sign. -/
theorem radial_edge_coordinates {R : Type*} [CommRing R] (v w : ℍ[R])
    (hv : v.re = 0) (hw : w.re = 0)
    (hvNorm : Quaternion.normSq v = 1) (hwNorm : Quaternion.normSq w = 1) :
    let north : ℍ[R] := ⟨0, 0, 0, 1⟩
    (1 - north * w) * (1 - w * v) * (1 - v * north) =
      ⟨2 * (1 + v.imK + w.imK + v.imI * w.imI + v.imJ * w.imJ + v.imK * w.imK),
        0, 0, 2 * (v.imI * w.imJ - v.imJ * w.imI)⟩ := by
  dsimp only
  let north : ℍ[R] := ⟨0, 0, 0, 1⟩
  change (1 - north * w) * (1 - w * v) * (1 - v * north) = _
  have hn : north * north = -1 := by
    apply Quaternion.ext <;> simp [north]
  rw [pole_edge_numerator north v w hn (pure_unit_sq v hv hvNorm) (pure_unit_sq w hw hwNorm)]
  apply Quaternion.ext <;> simp [north, hv, hw] <;> ring

end D5.S3.Geometry.UnitQuaternions.SignedRadialEdgeCoordinates
