/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction27
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction27.checked540
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out540 : List Schedule := []

theorem checked540 : fastSearch 0 10 [0, 3, 1, 5, 6, 7, 4, 2] = out540 := by decide +kernel

def out541 : List Schedule := []

theorem checked541 : fastSearch 0 10 [3, 0, 1, 5, 6, 7, 4, 2] = out541 := by decide +kernel

def out542 : List Schedule := []

theorem checked542 : fastSearch 0 10 [0, 3, 6, 5, 1, 7, 4, 2] = out542 := by decide +kernel

def out543 : List Schedule := []

theorem checked543 : fastSearch 0 10 [3, 0, 6, 5, 1, 7, 4, 2] = out543 := by decide +kernel

theorem next544 : fastNext 0 [0, 3, 1, 5, 6, 2, 4, 7] = [[[0], [3], [1, 5, 6], [2], [4], [7]], [[0, 3], [1, 5, 6], [2], [4], [7]], [[0], [3], [1, 5], [6], [2, 4], [7]], [[0], [3], [1], [5, 6], [2, 4], [7]], [[0], [3], [1, 5], [6], [2], [4, 7]], [[0], [3], [1], [5, 6], [2], [4, 7]], [[0], [3], [1], [5], [6], [2, 4, 7]], [[0, 3], [1], [5], [6], [2, 4, 7]], [[0], [3], [1, 5, 6], [2, 4, 7]], [[0, 3], [1, 5, 6], [2, 4, 7]]] := by decide +kernel

def out545 : List Schedule := []

theorem checked545 : fastSearch 0 10 [0, 5, 1, 6, 3, 2, 4, 7] = out545 := by decide +kernel

def out546 : List Schedule := []

theorem checked546 : fastSearch 0 10 [0, 5, 1, 3, 6, 4, 2, 7] = out546 := by decide +kernel

def out547 : List Schedule := []

theorem checked547 : fastSearch 0 10 [0, 1, 5, 6, 3, 4, 2, 7] = out547 := by decide +kernel

def out548 : List Schedule := []

theorem checked548 : fastSearch 0 10 [5, 1, 0, 6, 3, 4, 2, 7] = out548 := by decide +kernel

def out549 : List Schedule := []

theorem checked549 : fastSearch 0 10 [0, 5, 1, 3, 6, 2, 7, 4] = out549 := by decide +kernel

def out550 : List Schedule := []

theorem checked550 : fastSearch 0 10 [0, 1, 5, 6, 3, 2, 7, 4] = out550 := by decide +kernel

def out551 : List Schedule := []

theorem checked551 : fastSearch 0 10 [5, 1, 0, 6, 3, 2, 7, 4] = out551 := by decide +kernel

def out552 : List Schedule := []

theorem checked552 : fastSearch 0 10 [0, 1, 5, 3, 6, 7, 4, 2] = out552 := by decide +kernel

def out553 : List Schedule := []

theorem checked553 : fastSearch 0 10 [1, 0, 5, 3, 6, 7, 4, 2] = out553 := by decide +kernel

def out554 : List Schedule := []

theorem checked554 : fastSearch 0 10 [5, 1, 0, 3, 6, 7, 4, 2] = out554 := by decide +kernel

def out555 : List Schedule := []

theorem checked555 : fastSearch 0 10 [0, 5, 1, 6, 3, 7, 4, 2] = out555 := by decide +kernel

def out556 : List Schedule := []

theorem checked556 : fastSearch 0 10 [5, 1, 0, 6, 3, 7, 4, 2] = out556 := by decide +kernel

theorem next557 : fastNext 0 [0, 1, 5, 3, 6, 2, 4, 7] = [[[0], [1, 5], [3, 6], [2], [4], [7]], [[0], [1, 5], [3], [6], [2, 4], [7]], [[0], [1], [5], [3, 6], [2, 4], [7]], [[0, 1, 5], [3, 6], [2, 4], [7]], [[0], [1, 5], [3], [6], [2], [4, 7]], [[0], [1], [5], [3, 6], [2], [4, 7]], [[0, 1, 5], [3, 6], [2], [4, 7]], [[0], [1], [5], [3], [6], [2, 4, 7]], [[0, 1], [5], [3], [6], [2, 4, 7]], [[0, 1, 5], [3], [6], [2, 4, 7]], [[0], [1, 5], [3, 6], [2, 4, 7]], [[0, 1, 5], [3, 6], [2, 4, 7]]] := by decide +kernel

def out558 : List Schedule := []

theorem checked558 : fastSearch 0 11 [5, 3, 1, 0, 6, 2, 4, 7] = out558 := by decide +kernel

def out559 : List Schedule := []

theorem checked559 : fastSearch 0 10 [0, 5, 1, 3, 2, 7, 6, 4] = out559 := by decide +kernel

end MarkedDeterminantCoverage0
