/- GID: D5/S3/Geometry/UnitQuaternions/OctantLaunchLabelCollision
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/OctantLaunchLabelCollision
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Geometry/UnitQuaternions/OctantLaunchLabelCollision.claim; result=D5/S3/Geometry/UnitQuaternions/OctantLaunchLabelCollision.result; claim=D5/S3/Geometry/UnitQuaternions/OctantLaunchLabelCollision.claim
   digest: The ternary launch comparison separates every eligible depth-three octant mirror pair. -/

import D5.S3.Geometry.UnitQuaternions.OctantEdgeSumFrame

/-! The native equal-outer-leg filter and the ternary departure comparison. -/

set_option autoImplicit false

namespace D5.S3.Geometry.UnitQuaternions.OctantLaunchLabelCollision

open OctantEdgeSumFrame (Vertex frame)

/-- The vertex sums in the frozen depth-three cell order. -/
def pivots : List Vertex :=
  frame.map fun t => t.a.add (t.b.add t.c)

/-- Exchange the two endpoint axes. -/
def exchangeXY (v : Vertex) : Vertex :=
  ⟨v.y, v.x, v.z⟩

/-- Reflect a schedule and reverse its order. -/
def mirrorSchedule (s : Vertex × Vertex) : Vertex × Vertex :=
  (exchangeXY s.2, exchangeXY s.1)

private def sameRay (u v : Vertex) : Bool :=
  u.x * v.y == v.x * u.y && u.x * v.z == v.x * u.z && u.y * v.z == v.y * u.z

/-- The starting and ending arcs have equal squared normalized endpoint dot products. -/
private def equalOuterLegs (u v : Vertex) : Bool :=
  u.x * u.x * v.sqNorm == v.y * v.y * u.sqNorm

/-- Ordered distinct projective pivots with equal outer legs and a distinct mirror. -/
def eligibleSchedules : List (Vertex × Vertex) :=
  pivots.flatMap fun u =>
    (pivots.filter fun v =>
      !sameRay u v && !sameRay u (exchangeXY v) && equalOuterLegs u v).map (u, ·)

/-- Compare the departure slope with one using integer coordinates. -/
def launchLabel (v : Vertex) : Ordering :=
  compare v.z v.y

/-- Some eligible schedule has the same launch label as its reflected reverse. -/
def claim : Prop :=
  ∃ s ∈ eligibleSchedules, launchLabel s.1 = launchLabel (mirrorSchedule s).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem result : ¬ claim := by
  have checked : eligibleSchedules.any
      (fun s => decide (launchLabel s.1 = launchLabel (mirrorSchedule s).1)) = false := by
    decide +kernel
  intro ⟨s, hs, hlabel⟩
  have collision : eligibleSchedules.any
      (fun t => decide (launchLabel t.1 = launchLabel (mirrorSchedule t).1)) = true :=
    List.any_eq_true.mpr ⟨s, hs, decide_eq_true hlabel⟩
  rw [checked] at collision
  contradiction

end D5.S3.Geometry.UnitQuaternions.OctantLaunchLabelCollision
