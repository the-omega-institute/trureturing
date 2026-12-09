/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction27
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction27.checked540
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out540 : List Schedule := []

theorem checked540 : fastSearch 5 11 [1, 3, 2, 0, 5, 7, 6, 4] = out540 := by decide +kernel

def out541 : List Schedule := []

theorem checked541 : fastSearch 5 11 [3, 1, 5, 2, 0, 7, 6, 4] = out541 := by decide +kernel

def out542 : List Schedule := []

theorem checked542 : fastSearch 5 11 [3, 1, 2, 0, 7, 5, 6, 4] = out542 := by decide +kernel

def out543 : List Schedule := []

theorem checked543 : fastSearch 5 11 [3, 1, 0, 7, 5, 2, 6, 4] = out543 := by decide +kernel

def out544 : List Schedule := []

theorem checked544 : fastSearch 5 11 [1, 3, 7, 5, 2, 0, 6, 4] = out544 := by decide +kernel

def out545 : List Schedule := []

theorem checked545 : fastSearch 5 11 [3, 1, 7, 5, 2, 0, 6, 4] = out545 := by decide +kernel

theorem next546 : fastNext 5 [1, 3, 0, 2, 5, 7, 4, 6] = [[[1, 3], [0, 2], [5], [7], [4], [6]], [[1], [3], [0], [2, 5, 7], [4], [6]], [[1, 3], [0, 2, 5, 7], [4], [6]], [[1, 3], [0], [2], [5], [7], [4, 6]], [[1], [3], [0, 2], [5], [7], [4, 6]], [[1, 3], [0, 2, 5], [7], [4, 6]], [[1, 3], [0, 2], [5, 7], [4, 6]], [[1, 3], [0], [2, 5, 7], [4, 6]], [[1], [3], [0, 2, 5, 7], [4, 6]], [[1, 3], [0, 2, 5, 7], [4, 6]]] := by decide +kernel

theorem next547 : fastNext 5 [1, 0, 3, 2, 5, 4, 7, 6] = [[[1], [0, 3], [2], [5], [4, 7], [6]]] := by decide +kernel

def out548 : List Schedule := []

theorem checked548 : fastSearch 5 13 [3, 2, 1, 0, 5, 4, 7, 6] = out548 := by decide +kernel

def out549 : List Schedule := []

theorem checked549 : fastSearch 5 13 [1, 0, 2, 5, 4, 3, 7, 6] = out549 := by decide +kernel

def out550 : List Schedule := []

theorem checked550 : fastSearch 5 13 [0, 2, 1, 5, 4, 3, 7, 6] = out550 := by decide +kernel

def out551 : List Schedule := []

theorem checked551 : fastSearch 5 13 [2, 1, 0, 5, 4, 3, 7, 6] = out551 := by decide +kernel

def out552 : List Schedule := []

theorem checked552 : fastSearch 5 13 [0, 1, 5, 4, 3, 2, 7, 6] = out552 := by decide +kernel

def out553 : List Schedule := []

theorem checked553 : fastSearch 5 13 [1, 0, 5, 4, 3, 2, 7, 6] = out553 := by decide +kernel

def out554 : List Schedule := []

theorem checked554 : fastSearch 5 13 [0, 5, 4, 3, 2, 1, 7, 6] = out554 := by decide +kernel

def out555 : List Schedule := []

theorem checked555 : fastSearch 5 13 [5, 4, 3, 2, 1, 0, 7, 6] = out555 := by decide +kernel

def out556 : List Schedule := []

theorem checked556 : fastSearch 5 11 [2, 3, 1, 7, 0, 4, 6, 5] = out556 := by decide +kernel

def out557 : List Schedule := []

theorem checked557 : fastSearch 5 11 [2, 3, 1, 0, 7, 6, 4, 5] = out557 := by decide +kernel

def out558 : List Schedule := []

theorem checked558 : fastSearch 5 11 [2, 1, 3, 7, 0, 6, 4, 5] = out558 := by decide +kernel

theorem next559 : fastNext 5 [2, 1, 3, 0, 7, 4, 6, 5] = [[[2], [1, 3], [0, 7], [4], [6], [5]], [[2], [1, 3], [0], [7], [4, 6], [5]], [[2], [1], [3], [0, 7], [4, 6], [5]]] := by decide +kernel

end MarkedDeterminantCoverage5
