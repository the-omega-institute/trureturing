/- GID: D5/S3/Geometry/LineAllEvenTenPoint/SixPointDeterminantSchedules
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/SixPointDeterminantExclusion.realSchedule_not_mem_paritySixSchedules; premises=D5/S3/Geometry/LineAllEvenTenPoint/SixPointDeterminantSchedules.paritySixSchedules_eq_determinantSchedules
   digest: Supporting geometry or exact sweep identities for the ten-point exclusion (Six Point Determinant Schedules). -/
import D5.S3.Geometry.LineAllEvenTenPoint.WeightedSixPointSweep

/-! The concrete schedules used by the determinant certificates. -/

namespace LineAllEven42059.Sweep

def determinantSchedule1 : Schedule :=
  [
    [[0, 1], [2, 3], [4], [5]],
    [[1], [0, 3], [2, 4], [5]],
    [[1, 3], [0, 4], [2, 5]],
    [[3], [1, 4], [0, 5], [2]],
    [[3], [4], [1, 5], [0, 2]],
    [[3, 4, 5], [1, 2], [0]]
  ]

def determinantSchedule2 : Schedule :=
  [
    [[0, 1], [2, 3], [4], [5]],
    [[1], [0, 3], [2, 4, 5]],
    [[1, 3], [0, 5], [4], [2]],
    [[3], [1, 5], [0, 4], [2]],
    [[3, 5], [1, 4], [0, 2]],
    [[5], [3, 4], [1, 2], [0]]
  ]

def determinantSchedule3 : Schedule :=
  [
    [[0], [1, 2], [3, 4], [5]],
    [[0, 2], [1, 4], [3], [5]],
    [[2], [0, 4], [1, 3, 5]],
    [[2, 4], [0, 5], [3], [1]],
    [[4], [2, 5], [0, 3], [1]],
    [[4, 5], [2, 3], [0, 1]]
  ]

def determinantSchedule4 : Schedule :=
  [
    [[0], [1, 2], [3, 4], [5]],
    [[0], [2], [1, 4], [3, 5]],
    [[0, 2, 4], [1, 5], [3]],
    [[4], [2], [0, 5], [1, 3]],
    [[4], [2, 5], [0, 3], [1]],
    [[4, 5], [2, 3], [0, 1]]
  ]

def determinantSchedule5 : Schedule :=
  [
    [[0], [1, 2], [3, 4], [5]],
    [[0, 2], [1, 4], [3, 5]],
    [[2], [0, 4], [1, 5], [3]],
    [[2, 4], [0, 5], [1], [3]],
    [[4], [2, 5], [0, 1, 3]],
    [[4, 5], [2, 3], [1], [0]]
  ]

def determinantSchedule6 : Schedule :=
  [
    [[0], [1, 2], [3, 4], [5]],
    [[0, 2], [1, 4], [3, 5]],
    [[2], [0, 4], [1, 5], [3]],
    [[2], [4], [0, 5], [1, 3]],
    [[2, 4, 5], [0, 3], [1]],
    [[5], [4], [2, 3], [0, 1]]
  ]

def determinantSchedule7 : Schedule :=
  [
    [[0, 1, 2], [3, 4], [5]],
    [[2], [1], [0, 4], [3, 5]],
    [[2], [1, 4], [0, 5], [3]],
    [[2, 4], [1, 5], [0, 3]],
    [[4], [2, 5], [1, 3], [0]],
    [[4, 5], [2, 3], [1], [0]]
  ]

def determinantSchedule8 : Schedule :=
  [
    [[0], [1], [2, 3], [4, 5]],
    [[0], [1, 3], [2, 5], [4]],
    [[0, 3], [1, 5], [2, 4]],
    [[3], [0, 5], [1, 4], [2]],
    [[3, 5], [0, 4], [1], [2]],
    [[5], [3, 4], [0, 1, 2]]
  ]

def determinantSchedule9 : Schedule :=
  [
    [[0], [1], [2, 3], [4, 5]],
    [[0, 1, 3], [2, 5], [4]],
    [[3], [1], [0, 5], [2, 4]],
    [[3], [1, 5], [0, 4], [2]],
    [[3, 5], [1, 4], [0, 2]],
    [[5], [3, 4], [1, 2], [0]]
  ]

def determinantSchedule10 : Schedule :=
  [
    [[0, 1], [2, 3], [4, 5]],
    [[1], [0, 3], [2, 5], [4]],
    [[1, 3], [0, 5], [2], [4]],
    [[3], [1, 5], [0, 2, 4]],
    [[3, 5], [1, 4], [2], [0]],
    [[5], [3, 4], [1, 2], [0]]
  ]

def determinantSchedule11 : Schedule :=
  [
    [[0, 1], [2, 3], [4, 5]],
    [[1], [0, 3], [2, 5], [4]],
    [[1], [3], [0, 5], [2, 4]],
    [[1, 3, 5], [0, 4], [2]],
    [[5], [3], [1, 4], [0, 2]],
    [[5], [3, 4], [1, 2], [0]]
  ]

def determinantSchedule12 : Schedule :=
  [
    [[0], [1, 2], [3, 4, 5]],
    [[0, 2], [1, 5], [4], [3]],
    [[2], [0, 5], [1, 4], [3]],
    [[2, 5], [0, 4], [1, 3]],
    [[5], [2, 4], [0, 3], [1]],
    [[5], [4], [2, 3], [0, 1]]
  ]

def determinantSchedules : List Schedule :=
  [
    determinantSchedule1, determinantSchedule2, determinantSchedule3, determinantSchedule4,
    determinantSchedule5, determinantSchedule6, determinantSchedule7, determinantSchedule8,
    determinantSchedule9, determinantSchedule10, determinantSchedule11, determinantSchedule12
  ]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem paritySixSchedules_eq_determinantSchedules :
    paritySixSchedules = determinantSchedules := by
  decide +kernel

end LineAllEven42059.Sweep

#print axioms LineAllEven42059.Sweep.paritySixSchedules_eq_determinantSchedules
