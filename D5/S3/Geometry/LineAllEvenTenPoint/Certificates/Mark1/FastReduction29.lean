/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction29
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction29.checked580
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out580 : List Schedule := []

theorem checked580 : fastSearch 1 10 [1, 3, 0, 7, 5, 4, 2, 6] = out580 := by decide +kernel

def out581 : List Schedule := []

theorem checked581 : fastSearch 1 10 [1, 0, 7, 3, 5, 4, 2, 6] = out581 := by decide +kernel

def out582 : List Schedule := []

theorem checked582 : fastSearch 1 10 [1, 0, 7, 3, 5, 2, 6, 4] = out582 := by decide +kernel

def out583 : List Schedule := []

theorem checked583 : fastSearch 1 10 [1, 0, 3, 7, 5, 6, 4, 2] = out583 := by decide +kernel

def out584 : List Schedule := []

theorem checked584 : fastSearch 1 10 [1, 7, 3, 0, 5, 6, 4, 2] = out584 := by decide +kernel

theorem next585 : fastNext 1 [1, 0, 3, 7, 5, 2, 4, 6] = [[[1], [0, 3, 7], [5], [2], [4], [6]], [[1], [0, 3], [7], [5], [2, 4], [6]], [[1], [0], [3, 7], [5], [2, 4], [6]], [[1], [0, 3], [7], [5], [2], [4, 6]], [[1], [0], [3, 7], [5], [2], [4, 6]], [[1], [0], [3], [7], [5], [2, 4, 6]], [[1], [0, 3, 7], [5], [2, 4, 6]]] := by decide +kernel

def out586 : List Schedule := []

theorem checked586 : fastSearch 1 11 [0, 3, 1, 7, 5, 2, 4, 6] = out586 := by decide +kernel

def out587 : List Schedule := []

theorem checked587 : fastSearch 1 11 [3, 1, 0, 7, 5, 2, 4, 6] = out587 := by decide +kernel

def out588 : List Schedule := []

theorem checked588 : fastSearch 1 11 [0, 1, 3, 5, 2, 7, 6, 4] = out588 := by decide +kernel

def out589 : List Schedule := []

theorem checked589 : fastSearch 1 11 [3, 1, 0, 5, 2, 7, 6, 4] = out589 := by decide +kernel

def out590 : List Schedule := []

theorem checked590 : fastSearch 1 11 [0, 1, 3, 2, 7, 5, 6, 4] = out590 := by decide +kernel

def out591 : List Schedule := []

theorem checked591 : fastSearch 1 11 [3, 1, 0, 2, 7, 5, 6, 4] = out591 := by decide +kernel

def out592 : List Schedule := []

theorem checked592 : fastSearch 1 11 [3, 1, 0, 7, 5, 2, 6, 4] = out592 := by decide +kernel

theorem next593 : fastNext 1 [0, 1, 3, 2, 5, 7, 4, 6] = [[[0, 1, 3], [2], [5], [7], [4], [6]], [[0], [1], [3], [2, 5, 7], [4], [6]], [[0, 1], [3], [2, 5, 7], [4], [6]], [[0], [1, 3], [2, 5, 7], [4], [6]], [[0, 1, 3], [2, 5, 7], [4], [6]], [[0], [1], [3], [2, 5], [7], [4, 6]], [[0, 1, 3], [2, 5], [7], [4, 6]], [[0], [1], [3], [2], [5, 7], [4, 6]], [[0, 1, 3], [2], [5, 7], [4, 6]], [[0, 1, 3], [2, 5, 7], [4, 6]]] := by decide +kernel

def out594 : List Schedule := []

theorem checked594 : fastSearch 1 12 [3, 2, 1, 0, 5, 7, 4, 6] = out594 := by decide +kernel

def out595 : List Schedule := []

theorem checked595 : fastSearch 1 11 [2, 1, 0, 5, 3, 7, 4, 6] = out595 := by decide +kernel

def out596 : List Schedule := []

theorem checked596 : fastSearch 1 10 [5, 1, 0, 2, 7, 3, 4, 6] = out596 := by decide +kernel

def out597 : List Schedule := []

theorem checked597 : fastSearch 1 10 [0, 1, 5, 7, 2, 4, 3, 6] = out597 := by decide +kernel

def out598 : List Schedule := []

theorem checked598 : fastSearch 1 10 [5, 1, 0, 7, 2, 4, 3, 6] = out598 := by decide +kernel

def out599 : List Schedule := []

theorem checked599 : fastSearch 1 10 [0, 1, 5, 7, 2, 3, 6, 4] = out599 := by decide +kernel

end MarkedDeterminantCoverage1
