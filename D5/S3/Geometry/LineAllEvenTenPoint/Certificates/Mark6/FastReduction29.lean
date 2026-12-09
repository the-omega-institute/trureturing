/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction29
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction29.checked580
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out580 : List Schedule := []

theorem checked580 : fastSearch 6 10 [4, 1, 0, 5, 3, 7, 2, 6] = out580 := by decide +kernel

def out581 : List Schedule := []

theorem checked581 : fastSearch 6 10 [1, 4, 5, 0, 3, 7, 2, 6] = out581 := by decide +kernel

theorem next582 : fastNext 6 [1, 4, 0, 5, 3, 2, 7, 6] = [[[1, 4], [0, 5], [3], [2], [7], [6]], [[1, 4], [0], [5], [3], [2, 7], [6]], [[1], [4], [0, 5], [3], [2, 7], [6]]] := by decide +kernel

def out583 : List Schedule := []

theorem checked583 : fastSearch 6 10 [4, 1, 3, 0, 5, 7, 2, 6] = out583 := by decide +kernel

def out584 : List Schedule := []

theorem checked584 : fastSearch 6 10 [1, 4, 5, 3, 0, 7, 2, 6] = out584 := by decide +kernel

def out585 : List Schedule := []

theorem checked585 : fastSearch 6 10 [4, 1, 0, 3, 7, 5, 2, 6] = out585 := by decide +kernel

def out586 : List Schedule := []

theorem checked586 : fastSearch 6 10 [1, 4, 3, 0, 7, 5, 2, 6] = out586 := by decide +kernel

def out587 : List Schedule := []

theorem checked587 : fastSearch 6 10 [1, 4, 0, 7, 5, 3, 2, 6] = out587 := by decide +kernel

def out588 : List Schedule := []

theorem checked588 : fastSearch 6 10 [1, 4, 5, 3, 0, 7, 6, 2] = out588 := by decide +kernel

def out589 : List Schedule := []

theorem checked589 : fastSearch 6 10 [4, 1, 3, 0, 7, 5, 6, 2] = out589 := by decide +kernel

def out590 : List Schedule := []

theorem checked590 : fastSearch 6 10 [1, 4, 0, 7, 5, 3, 6, 2] = out590 := by decide +kernel

def out591 : List Schedule := []

theorem checked591 : fastSearch 6 10 [1, 4, 7, 5, 3, 0, 6, 2] = out591 := by decide +kernel

def out592 : List Schedule := []

theorem checked592 : fastSearch 6 10 [4, 1, 7, 5, 3, 0, 6, 2] = out592 := by decide +kernel

theorem next593 : fastNext 6 [1, 4, 0, 3, 5, 7, 2, 6] = [[[1, 4], [0, 3], [5], [7], [2], [6]], [[1, 4], [0], [3, 5], [7], [2], [6]], [[1], [4], [0, 3, 5], [7], [2], [6]], [[1, 4], [0], [3], [5, 7], [2], [6]], [[1], [4], [0, 3], [5, 7], [2], [6]], [[1], [4], [0], [3, 5, 7], [2], [6]], [[1], [4], [0, 3, 5], [7], [2, 6]], [[1, 4], [0, 3], [5, 7], [2, 6]], [[1], [4], [0], [3, 5, 7], [2, 6]], [[1], [4], [0, 3, 5, 7], [2, 6]], [[1, 4], [0, 3, 5, 7], [2, 6]]] := by decide +kernel

def out594 : List Schedule := []

theorem checked594 : fastSearch 6 11 [1, 0, 4, 5, 3, 7, 2, 6] = out594 := by decide +kernel

theorem next595 : fastNext 6 [1, 0, 4, 3, 5, 2, 7, 6] = [[[1], [0, 4], [3, 5], [2], [7], [6]], [[1], [0, 4], [3], [5], [2, 7], [6]], [[1], [0], [4], [3, 5], [2, 7], [6]]] := by decide +kernel

def out596 : List Schedule := []

theorem checked596 : fastSearch 6 11 [4, 0, 3, 1, 5, 2, 7, 6] = out596 := by decide +kernel

def out597 : List Schedule := []

theorem checked597 : fastSearch 6 11 [4, 0, 1, 5, 3, 2, 7, 6] = out597 := by decide +kernel

def out598 : List Schedule := []

theorem checked598 : fastSearch 6 11 [4, 0, 1, 3, 5, 7, 2, 6] = out598 := by decide +kernel

def out599 : List Schedule := []

theorem checked599 : fastSearch 6 11 [0, 4, 3, 1, 5, 7, 2, 6] = out599 := by decide +kernel

end MarkedDeterminantCoverage6
