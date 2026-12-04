/- GID: D5/S3/Geometry/UnitQuaternions/OctantLaunchSlopeBinaryObstruction
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/OctantLaunchSlopeBinaryObstruction
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Basic.Real.Basic, mathlib/module/Mathlib.Tactic.NormNum]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Geometry/UnitQuaternions/OctantLaunchSlopeBinaryObstruction.claim; result=D5/S3/Geometry/UnitQuaternions/OctantLaunchSlopeBinaryObstruction.result; claim=D5/S3/Geometry/UnitQuaternions/OctantLaunchSlopeBinaryObstruction.claim
   digest: Three native equal-clock mirror pairs obstruct every fixed Boolean encoding of the real launch slope. -/

import D5.S3.Geometry.UnitQuaternions.OctantLaunchLabelCollision
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-! The three conflicting slopes in the native equal-outer-leg catalogue. -/

set_option autoImplicit false

namespace D5.S3.Geometry.UnitQuaternions.OctantLaunchSlopeBinaryObstruction

open OctantEdgeSumFrame (Vertex)
open OctantLaunchLabelCollision (eligibleSchedules mirrorSchedule exchangeXY)

/-- The scalar departure slope of an octant pivot, whose second coordinate is positive
on the catalogue. -/
noncomputable def launchSlope (v : Vertex) : ℝ :=
  (v.z : ℝ) / (v.y : ℝ)

/-- A single Boolean encoding of the real slope separates all eligible mirror pairs. -/
def claim : Prop :=
  ∃ encode : ℝ → Bool, ∀ s ∈ eligibleSchedules,
    encode (launchSlope s.1) ≠ encode (launchSlope (mirrorSchedule s).1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem result : ¬ claim := by
  intro ⟨encode, separates⟩
  -- Addresses 100, 333, 211 and 200 in the frozen four-child order.
  let low : Vertex := ⟨5, 7, 1⟩
  let central : Vertex := ⟨8, 8, 8⟩
  let finish : Vertex := ⟨1, 5, 7⟩
  let high : Vertex := ⟨5, 1, 7⟩
  have member (s : Vertex × Vertex)
      (h : eligibleSchedules.any (fun t => decide (t = s)) = true) :
      s ∈ eligibleSchedules := by
    obtain ⟨t, ht, heq⟩ := List.any_eq_true.mp h
    exact of_decide_eq_true heq ▸ ht
  have lowCentral := separates (low, central) (member _ (by decide +kernel))
  have highCentral := separates (high, central) (member _ (by decide +kernel))
  have lowHigh := separates (low, finish) (member _ (by decide +kernel))
  have hlow : launchSlope low = 1 / 7 := by
    norm_num [launchSlope, low]
  have hcentral : launchSlope central = 1 := by
    norm_num [launchSlope, central]
  have hcentralMirror : launchSlope (exchangeXY central) = 1 := by
    exact hcentral
  have hhigh : launchSlope high = 7 := by
    norm_num [launchSlope, high]
  have hfinish : launchSlope (exchangeXY finish) = 7 := by
    exact hhigh
  change encode (launchSlope low) ≠ encode (launchSlope (exchangeXY central)) at lowCentral
  change encode (launchSlope high) ≠ encode (launchSlope (exchangeXY central)) at highCentral
  change encode (launchSlope low) ≠ encode (launchSlope (exchangeXY finish)) at lowHigh
  rw [hlow, hcentralMirror] at lowCentral
  rw [hhigh, hcentralMirror] at highCentral
  rw [hlow, hfinish] at lowHigh
  cases hlo : encode (1 / 7) <;> cases hmid : encode 1 <;> cases hhi : encode 7 <;>
    first | exact lowCentral (hlo.trans hmid.symm)
          | exact highCentral (hhi.trans hmid.symm)
          | exact lowHigh (hlo.trans hhi.symm)

end D5.S3.Geometry.UnitQuaternions.OctantLaunchSlopeBinaryObstruction
