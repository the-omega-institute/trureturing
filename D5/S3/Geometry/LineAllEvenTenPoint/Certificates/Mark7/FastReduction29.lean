/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction29
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction29.checked580
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out580 : List Schedule := []

theorem checked580 : fastSearch 7 10 [4, 0, 2, 5, 7, 6, 3, 1] = out580 := by decide +kernel

def out581 : List Schedule := []

theorem checked581 : fastSearch 7 10 [0, 4, 5, 2, 7, 6, 3, 1] = out581 := by decide +kernel

def out582 : List Schedule := []

theorem checked582 : fastSearch 7 10 [4, 0, 5, 2, 7, 6, 3, 1] = out582 := by decide +kernel

theorem next583 : fastNext 7 [0, 4, 2, 5, 1, 3, 6, 7] = [[[0, 4], [2, 5], [1], [3], [6], [7]], [[0, 4], [2], [5], [1, 3], [6], [7]], [[0], [4], [2, 5], [1, 3], [6], [7]], [[0, 4], [2], [5], [1], [3, 6], [7]], [[0], [4], [2, 5], [1], [3, 6], [7]], [[0], [4], [2], [5], [1, 3, 6], [7]], [[0, 4], [2, 5], [1, 3, 6], [7]], [[0, 4], [2, 5], [1, 3], [6, 7]], [[0, 4], [2, 5], [1], [3, 6, 7]], [[0, 4], [2], [5], [1, 3, 6, 7]], [[0], [4], [2, 5], [1, 3, 6, 7]], [[0, 4], [2, 5], [1, 3, 6, 7]]] := by decide +kernel

def out584 : List Schedule := []

theorem checked584 : fastSearch 7 10 [4, 0, 2, 1, 6, 5, 3, 7] = out584 := by decide +kernel

def out585 : List Schedule := []

theorem checked585 : fastSearch 7 10 [0, 4, 2, 6, 5, 1, 3, 7] = out585 := by decide +kernel

def out586 : List Schedule := []

theorem checked586 : fastSearch 7 10 [0, 4, 2, 6, 5, 1, 7, 3] = out586 := by decide +kernel

theorem next587 : fastNext 7 [0, 4, 2, 1, 5, 6, 3, 7] = [[[0, 4], [2], [1, 5], [6], [3], [7]], [[0, 4], [2], [1], [5, 6], [3], [7]], [[0], [4], [2], [1, 5, 6], [3], [7]], [[0], [4], [2], [1, 5, 6], [3, 7]]] := by decide +kernel

def out588 : List Schedule := []

theorem checked588 : fastSearch 7 10 [4, 2, 0, 5, 1, 6, 3, 7] = out588 := by decide +kernel

def out589 : List Schedule := []

theorem checked589 : fastSearch 7 10 [0, 5, 4, 2, 1, 6, 3, 7] = out589 := by decide +kernel

def out590 : List Schedule := []

theorem checked590 : fastSearch 7 9 [2, 5, 4, 0, 6, 1, 3, 7] = out590 := by decide +kernel

def out591 : List Schedule := []

theorem checked591 : fastSearch 7 9 [2, 4, 0, 6, 5, 1, 3, 7] = out591 := by decide +kernel

def out592 : List Schedule := []

theorem checked592 : fastSearch 7 9 [2, 0, 6, 5, 4, 1, 3, 7] = out592 := by decide +kernel

def out593 : List Schedule := []

theorem checked593 : fastSearch 7 9 [2, 4, 0, 5, 6, 3, 1, 7] = out593 := by decide +kernel

def out594 : List Schedule := []

theorem checked594 : fastSearch 7 9 [2, 0, 5, 4, 6, 3, 1, 7] = out594 := by decide +kernel

def out595 : List Schedule := []

theorem checked595 : fastSearch 7 9 [2, 0, 4, 6, 5, 3, 1, 7] = out595 := by decide +kernel

def out596 : List Schedule := []

theorem checked596 : fastSearch 7 9 [2, 5, 4, 0, 6, 1, 7, 3] = out596 := by decide +kernel

def out597 : List Schedule := []

theorem checked597 : fastSearch 7 9 [2, 0, 6, 5, 4, 1, 7, 3] = out597 := by decide +kernel

def out598 : List Schedule := []

theorem checked598 : fastSearch 7 9 [2, 6, 5, 4, 0, 1, 7, 3] = out598 := by decide +kernel

def out599 : List Schedule := []

theorem checked599 : fastSearch 7 9 [2, 5, 4, 0, 6, 7, 3, 1] = out599 := by decide +kernel

end MarkedDeterminantCoverage7
