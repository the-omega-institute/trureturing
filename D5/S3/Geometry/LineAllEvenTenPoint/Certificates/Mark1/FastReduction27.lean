/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction27
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction27.next540
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next540 : fastNext 1 [0, 1, 4, 2, 3, 7, 5, 6] = [[[0, 1, 4], [2], [3], [7], [5], [6]], [[0], [1], [4], [2, 3, 7], [5], [6]], [[0, 1], [4], [2, 3, 7], [5], [6]], [[0], [1, 4], [2, 3, 7], [5], [6]], [[0, 1, 4], [2, 3, 7], [5], [6]], [[0], [1], [4], [2, 3], [7], [5, 6]], [[0, 1, 4], [2, 3], [7], [5, 6]], [[0], [1], [4], [2], [3, 7], [5, 6]], [[0, 1, 4], [2], [3, 7], [5, 6]], [[0, 1, 4], [2, 3, 7], [5, 6]]] := by decide +kernel

def out541 : List Schedule := []

theorem checked541 : fastSearch 1 12 [4, 2, 1, 0, 3, 7, 5, 6] = out541 := by decide +kernel

def out542 : List Schedule := []

theorem checked542 : fastSearch 1 11 [2, 1, 0, 4, 7, 5, 3, 6] = out542 := by decide +kernel

def out543 : List Schedule := []

theorem checked543 : fastSearch 1 11 [0, 1, 7, 4, 2, 5, 3, 6] = out543 := by decide +kernel

def out544 : List Schedule := []

theorem checked544 : fastSearch 1 11 [1, 0, 7, 4, 2, 5, 3, 6] = out544 := by decide +kernel

def out545 : List Schedule := []

theorem checked545 : fastSearch 1 11 [7, 4, 2, 1, 0, 5, 3, 6] = out545 := by decide +kernel

def out546 : List Schedule := []

theorem checked546 : fastSearch 1 11 [0, 1, 4, 2, 7, 5, 6, 3] = out546 := by decide +kernel

def out547 : List Schedule := []

theorem checked547 : fastSearch 1 11 [4, 2, 1, 0, 7, 5, 6, 3] = out547 := by decide +kernel

def out548 : List Schedule := []

theorem checked548 : fastSearch 1 11 [0, 1, 2, 7, 4, 5, 6, 3] = out548 := by decide +kernel

def out549 : List Schedule := []

theorem checked549 : fastSearch 1 11 [2, 1, 0, 7, 4, 5, 6, 3] = out549 := by decide +kernel

def out550 : List Schedule := []

theorem checked550 : fastSearch 1 11 [0, 7, 4, 2, 1, 5, 6, 3] = out550 := by decide +kernel

def out551 : List Schedule := []

theorem checked551 : fastSearch 1 11 [7, 4, 2, 1, 0, 5, 6, 3] = out551 := by decide +kernel

theorem next552 : fastNext 1 [0, 1, 2, 4, 7, 5, 3, 6] = [[[0, 1, 2], [4], [7], [5], [3], [6]], [[0], [1], [2, 4, 7], [5], [3], [6]], [[0, 1], [2, 4, 7], [5], [3], [6]], [[0, 1, 2, 4, 7], [5], [3], [6]], [[0], [1], [2, 4], [7], [5], [3, 6]], [[0, 1, 2, 4], [7], [5], [3, 6]], [[0], [1], [2], [4, 7], [5], [3, 6]], [[0, 1, 2], [4, 7], [5], [3, 6]], [[0], [1, 2, 4, 7], [5], [3, 6]], [[0, 1, 2, 4, 7], [5], [3, 6]]] := by decide +kernel

def out553 : List Schedule := []

theorem checked553 : fastSearch 1 11 [1, 4, 2, 0, 7, 5, 3, 6] = out553 := by decide +kernel

def out554 : List Schedule := []

theorem checked554 : fastSearch 1 11 [1, 2, 0, 7, 4, 5, 3, 6] = out554 := by decide +kernel

def out555 : List Schedule := []

theorem checked555 : fastSearch 1 11 [1, 2, 0, 4, 7, 5, 6, 3] = out555 := by decide +kernel

def out556 : List Schedule := []

theorem checked556 : fastSearch 1 11 [1, 0, 4, 2, 7, 5, 6, 3] = out556 := by decide +kernel

def out557 : List Schedule := []

theorem checked557 : fastSearch 1 11 [1, 0, 2, 7, 4, 5, 6, 3] = out557 := by decide +kernel

theorem next558 : fastNext 1 [1, 0, 2, 4, 7, 5, 3, 6] = [[[1], [0, 2, 4], [7], [5], [3], [6]], [[1], [0, 2], [4, 7], [5], [3], [6]], [[1], [0], [2, 4, 7], [5], [3], [6]], [[1], [0, 2], [4], [7], [5], [3, 6]], [[1], [0], [2, 4], [7], [5], [3, 6]], [[1], [0], [2], [4, 7], [5], [3, 6]]] := by decide +kernel

def out559 : List Schedule := []

theorem checked559 : fastSearch 1 12 [0, 2, 1, 4, 7, 5, 3, 6] = out559 := by decide +kernel

end MarkedDeterminantCoverage1
