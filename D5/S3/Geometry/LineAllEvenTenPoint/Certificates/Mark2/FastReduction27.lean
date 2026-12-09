/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction27
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction27.checked540
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out540 : List Schedule := []

theorem checked540 : fastSearch 2 10 [1, 0, 5, 2, 7, 6, 4, 3] = out540 := by decide +kernel

def out541 : List Schedule := []

theorem checked541 : fastSearch 2 10 [1, 5, 2, 0, 7, 6, 4, 3] = out541 := by decide +kernel

def out542 : List Schedule := []

theorem checked542 : fastSearch 2 10 [1, 0, 7, 5, 2, 6, 4, 3] = out542 := by decide +kernel

def out543 : List Schedule := []

theorem checked543 : fastSearch 2 10 [1, 7, 5, 2, 0, 6, 4, 3] = out543 := by decide +kernel

theorem next544 : fastNext 2 [1, 0, 2, 5, 7, 3, 4, 6] = [[[1], [0, 2, 5], [7], [3], [4], [6]], [[1], [0], [2], [5, 7], [3, 4], [6]], [[1], [0, 2, 5, 7], [3, 4], [6]], [[1], [0], [2], [5, 7], [3], [4, 6]], [[1], [0, 2, 5, 7], [3], [4, 6]], [[1], [0], [2], [5], [7], [3, 4, 6]], [[1], [0, 2], [5], [7], [3, 4, 6]], [[1], [0], [2, 5], [7], [3, 4, 6]], [[1], [0, 2, 5], [7], [3, 4, 6]], [[1], [0], [2, 5, 7], [3, 4, 6]], [[1], [0, 2, 5, 7], [3, 4, 6]]] := by decide +kernel

def out545 : List Schedule := []

theorem checked545 : fastSearch 2 11 [5, 2, 1, 0, 7, 3, 4, 6] = out545 := by decide +kernel

def out546 : List Schedule := []

theorem checked546 : fastSearch 2 11 [5, 2, 1, 0, 3, 7, 6, 4] = out546 := by decide +kernel

def out547 : List Schedule := []

theorem checked547 : fastSearch 2 10 [7, 5, 2, 1, 0, 3, 6, 4] = out547 := by decide +kernel

def out548 : List Schedule := []

theorem checked548 : fastSearch 2 10 [1, 0, 2, 5, 7, 6, 3, 4] = out548 := by decide +kernel

def out549 : List Schedule := []

theorem checked549 : fastSearch 2 10 [5, 2, 1, 0, 7, 6, 3, 4] = out549 := by decide +kernel

def out550 : List Schedule := []

theorem checked550 : fastSearch 2 10 [0, 1, 2, 7, 5, 6, 3, 4] = out550 := by decide +kernel

def out551 : List Schedule := []

theorem checked551 : fastSearch 2 10 [2, 1, 0, 7, 5, 6, 3, 4] = out551 := by decide +kernel

def out552 : List Schedule := []

theorem checked552 : fastSearch 2 10 [1, 0, 7, 5, 2, 6, 3, 4] = out552 := by decide +kernel

def out553 : List Schedule := []

theorem checked553 : fastSearch 2 10 [0, 7, 5, 2, 1, 6, 3, 4] = out553 := by decide +kernel

def out554 : List Schedule := []

theorem checked554 : fastSearch 2 10 [7, 5, 2, 1, 0, 6, 3, 4] = out554 := by decide +kernel

theorem next555 : fastNext 2 [0, 1, 2, 5, 7, 3, 6, 4] = [[[0], [1, 2, 5], [7], [3], [6], [4]], [[0, 1], [2], [5, 7], [3], [6], [4]], [[0, 1, 2, 5, 7], [3], [6], [4]], [[0, 1], [2], [5], [7], [3, 6], [4]], [[0, 1, 2, 5], [7], [3, 6], [4]], [[0], [1], [2], [5, 7], [3, 6], [4]], [[0, 1, 2], [5, 7], [3, 6], [4]], [[0, 1], [2, 5, 7], [3, 6], [4]], [[0], [1, 2, 5, 7], [3, 6], [4]], [[0, 1, 2, 5, 7], [3, 6], [4]]] := by decide +kernel

def out556 : List Schedule := []

theorem checked556 : fastSearch 2 11 [2, 1, 0, 5, 7, 3, 6, 4] = out556 := by decide +kernel

def out557 : List Schedule := []

theorem checked557 : fastSearch 2 11 [1, 0, 5, 2, 7, 3, 6, 4] = out557 := by decide +kernel

def out558 : List Schedule := []

theorem checked558 : fastSearch 2 11 [0, 5, 2, 1, 7, 3, 6, 4] = out558 := by decide +kernel

def out559 : List Schedule := []

theorem checked559 : fastSearch 2 11 [5, 2, 1, 0, 7, 3, 6, 4] = out559 := by decide +kernel

end MarkedDeterminantCoverage2
