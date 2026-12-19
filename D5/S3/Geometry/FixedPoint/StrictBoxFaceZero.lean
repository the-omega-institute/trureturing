/- GID: D5/S3/Geometry/FixedPoint/StrictBoxFaceZero
   generality: G
   mirror-B: D5/B/S3/Geometry/FixedPoint/StrictBoxFaceZero
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A continuous vector field strict on opposite cube faces has an interior zero. -/

import D5.S3.Geometry.Hyperideal.FourCycleExistence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace CFMPBoxExistence
noncomputable section
open scoped BigOperators

open D5.S3.Geometry.Hyperideal.FourCycleExistence (Cube cube_fixed_point clamp_fixed_zero)

theorem strict_face_zero (n : ℕ) (F : Cube n → Fin n → ℝ)
    (hc : ∀ i, Continuous (fun x => F x i))
    (hlo : ∀ x i, x.1 i = 0 → 0 < F x i)
    (hhi : ∀ x i, x.1 i = 1 → F x i < 0) :
    ∃ x, ∀ i, 0 < x.1 i ∧ x.1 i < 1 ∧ F x i = 0 := by
  let G : Cube n → Cube n := fun x =>
    ⟨fun i => max 0 (min 1 (x.1 i + F x i)),
      fun _ => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
  have hG : Continuous G := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact continuous_const.max (continuous_const.min
      (((continuous_apply i).comp continuous_subtype_val).add (hc i)))
  obtain ⟨x, hx⟩ := cube_fixed_point n G hG
  refine ⟨x, fun i => clamp_fixed_zero _ _ (x.2 i) ?_ (hlo x i) (hhi x i)⟩
  exact congrArg (fun z : Cube n => z.1 i) hx
end
end CFMPBoxExistence
