/- GID: D5/S3/Geometry/Lorentz/BallisticRetardedKernel
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/BallisticRetardedKernel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive retarded radius and its weighted distance. -/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The null-cone intersection with a straight timelike source trajectory. -/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Geometry.Lorentz.BallisticRetardedKernel

/-- For a straight stream, the retarded radius is the unique positive root
of the light-cone quadratic. The second equality gives the radius multiplied
by the retarded change-of-variables determinant. -/
theorem retarded_radius_iff (subluminal projection distanceSq radius : ℝ)
    (hspeed : 0 < subluminal) (hdistance : 0 < distanceSq) :
    (0 < radius ∧ subluminal * radius ^ 2 - 2 * projection * radius = distanceSq) ↔
    radius = (projection + Real.sqrt (projection ^ 2 + subluminal * distanceSq)) / subluminal ∧
      subluminal * radius - projection = Real.sqrt (projection ^ 2 + subluminal * distanceSq) := by
  let root := Real.sqrt (projection ^ 2 + subluminal * distanceSq)
  have hproduct : 0 < subluminal * distanceSq := mul_pos hspeed hdistance
  have hdisc : 0 ≤ projection ^ 2 + subluminal * distanceSq :=
    add_nonneg (sq_nonneg _) hproduct.le
  have hroot₀ : 0 ≤ root := Real.sqrt_nonneg _
  have hrootSq : root ^ 2 = projection ^ 2 + subluminal * distanceSq := Real.sq_sqrt hdisc
  have hsum : 0 < projection + root := by
    by_contra! h
    have hnegative : 0 ≤ -projection := by linarith
    have hmul := mul_nonneg (show 0 ≤ -projection - root by linarith) (add_nonneg hnegative hroot₀)
    nlinarith only [hmul, hrootSq, hproduct]
  constructor
  · rintro ⟨hradius, hnull⟩
    have hnegativeSide : 0 < subluminal * radius - 2 * projection := by
      by_contra! h
      have hmul := mul_nonpos_of_nonpos_of_nonneg h hradius.le
      nlinarith only [hmul, hnull, hdistance]
    have hposSide : 0 < subluminal * radius - projection := by
      have h := mul_pos hspeed hradius
      linarith
    have hsq : (subluminal * radius - projection) ^ 2 = root ^ 2 := by
      have h := congrArg (fun x : ℝ => subluminal * x) hnull
      nlinarith only [h, hrootSq]
    have hj : subluminal * radius - projection = root := by
      rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsq) with h | h
      · exact h
      · linarith
    refine ⟨(eq_div_iff hspeed.ne').mpr ?_, hj⟩
    linarith [mul_comm subluminal radius]
  · rintro ⟨hradius, hj⟩
    refine ⟨by rw [hradius]; exact div_pos hsum hspeed, ?_⟩
    have h := congrArg (fun x : ℝ => x ^ 2) hj
    rw [hrootSq] at h
    have hscaled : subluminal *
        (subluminal * radius ^ 2 - 2 * projection * radius - distanceSq) = 0 := by
      nlinarith only [h]
    have hzero := (mul_eq_zero.mp hscaled).resolve_left hspeed.ne'
    linarith

end D5.S3.Geometry.Lorentz.BallisticRetardedKernel
