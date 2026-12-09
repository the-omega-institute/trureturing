/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction27
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction27.checked540
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out540 : List Schedule := []

theorem checked540 : fastSearch 7 11 [2, 4, 0, 1, 7, 6, 5, 3] = out540 := by decide +kernel

def out541 : List Schedule := []

theorem checked541 : fastSearch 7 11 [2, 0, 4, 7, 6, 5, 3, 1] = out541 := by decide +kernel

def out542 : List Schedule := []

theorem checked542 : fastSearch 7 11 [2, 4, 0, 7, 6, 5, 3, 1] = out542 := by decide +kernel

theorem next543 : fastNext 7 [2, 0, 4, 1, 3, 5, 6, 7] = [[[2], [0, 4], [1, 3], [5], [6], [7]], [[2], [0, 4], [1], [3, 5], [6], [7]], [[2], [0], [4], [1, 3, 5], [6], [7]], [[2], [0, 4], [1], [3], [5, 6], [7]], [[2], [0], [4], [1, 3], [5, 6], [7]], [[2], [0], [4], [1], [3, 5, 6], [7]], [[2], [0], [4], [1, 3, 5], [6, 7]], [[2], [0, 4], [1, 3], [5, 6, 7]], [[2], [0, 4], [1], [3, 5, 6, 7]], [[2], [0], [4], [1, 3, 5, 6, 7]], [[2], [0, 4], [1, 3, 5, 6, 7]]] := by decide +kernel

def out544 : List Schedule := []

theorem checked544 : fastSearch 7 11 [2, 4, 1, 0, 5, 3, 6, 7] = out544 := by decide +kernel

def out545 : List Schedule := []

theorem checked545 : fastSearch 7 11 [2, 0, 5, 4, 1, 3, 6, 7] = out545 := by decide +kernel

def out546 : List Schedule := []

theorem checked546 : fastSearch 7 10 [2, 4, 0, 1, 6, 5, 3, 7] = out546 := by decide +kernel

def out547 : List Schedule := []

theorem checked547 : fastSearch 7 10 [2, 0, 4, 6, 5, 1, 3, 7] = out547 := by decide +kernel

def out548 : List Schedule := []

theorem checked548 : fastSearch 7 10 [2, 0, 4, 6, 5, 1, 7, 3] = out548 := by decide +kernel

theorem next549 : fastNext 7 [2, 0, 4, 1, 5, 6, 3, 7] = [[[2], [0, 4], [1, 5], [6], [3], [7]], [[2], [0, 4], [1], [5, 6], [3], [7]], [[2], [0], [4], [1, 5, 6], [3], [7]], [[2], [0], [4], [1, 5, 6], [3, 7]]] := by decide +kernel

def out550 : List Schedule := []

theorem checked550 : fastSearch 7 11 [2, 0, 1, 5, 4, 6, 3, 7] = out550 := by decide +kernel

def out551 : List Schedule := []

theorem checked551 : fastSearch 7 11 [2, 4, 1, 0, 5, 3, 7, 6] = out551 := by decide +kernel

def out552 : List Schedule := []

theorem checked552 : fastSearch 7 11 [2, 0, 5, 4, 1, 3, 7, 6] = out552 := by decide +kernel

def out553 : List Schedule := []

theorem checked553 : fastSearch 7 11 [2, 5, 4, 1, 0, 3, 7, 6] = out553 := by decide +kernel

def out554 : List Schedule := []

theorem checked554 : fastSearch 7 11 [2, 4, 1, 0, 5, 7, 6, 3] = out554 := by decide +kernel

def out555 : List Schedule := []

theorem checked555 : fastSearch 7 11 [2, 0, 5, 4, 1, 7, 6, 3] = out555 := by decide +kernel

def out556 : List Schedule := []

theorem checked556 : fastSearch 7 11 [2, 5, 4, 1, 0, 7, 6, 3] = out556 := by decide +kernel

theorem next557 : fastNext 7 [2, 0, 1, 4, 5, 3, 6, 7] = [[[2], [0, 1, 4], [5], [3], [6], [7]], [[2], [0, 1], [4, 5], [3], [6], [7]], [[2], [0], [1, 4, 5], [3], [6], [7]], [[2], [0, 1], [4], [5], [3, 6], [7]], [[2], [0], [1, 4], [5], [3, 6], [7]], [[2], [0], [1], [4, 5], [3, 6], [7]], [[2], [0, 1, 4], [5], [3], [6, 7]], [[2], [0], [1, 4, 5], [3], [6, 7]], [[2], [0, 1, 4, 5], [3], [6, 7]], [[2], [0, 1, 4], [5], [3, 6, 7]], [[2], [0, 1], [4, 5], [3, 6, 7]], [[2], [0], [1, 4, 5], [3, 6, 7]], [[2], [0, 1, 4, 5], [3, 6, 7]]] := by decide +kernel

def out558 : List Schedule := []

theorem checked558 : fastSearch 7 11 [4, 2, 0, 1, 5, 3, 6, 7] = out558 := by decide +kernel

def out559 : List Schedule := []

theorem checked559 : fastSearch 7 10 [2, 5, 4, 0, 1, 3, 6, 7] = out559 := by decide +kernel

end MarkedDeterminantCoverage7
