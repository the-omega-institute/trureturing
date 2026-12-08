/- GID: D5/S3/Geometry/AngularReadouts/SecondGateSearch
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SecondGateSearch
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The reflected primitive-coordinate checks exclude every candidate having gate nine in its second frame. -/
import D5.S3.Geometry.AngularReadouts.SecondGateCoordinates

namespace D5.S3.Geometry.AngularReadouts.SecondGateSearch
open EarlyGateCoordinates SecondGateCoordinates IntervalSlotReader ShiftedPrefixWitness
set_option autoImplicit false

private def strip (n : ℕ) := row (n/4) ⟨n%4,by omega⟩

certify_coordinate_slices secondRows using strip below 824

theorem excluded (g : Gate) (tail : List Gate) (len : tail.length=4) : ¬candidate (g::9::tail) := by
  apply excluded_of_rows _ g tail len
  intro x r
  have h := visit strip 824 (4*x.val+r.val) (by omega) secondRows
  unfold strip at h
  simpa only [show (4*x.val+r.val)/4=x.val by omega,show (4*x.val+r.val)%4=r.val by omega] using h

end D5.S3.Geometry.AngularReadouts.SecondGateSearch
