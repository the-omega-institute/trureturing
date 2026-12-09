/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction29
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction29.checked580
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out580 : List Schedule := []

theorem checked580 : fastSearch 2 10 [2, 3, 5, 1, 0, 7, 6, 4] = out580 := by decide +kernel

def out581 : List Schedule := []

theorem checked581 : fastSearch 2 10 [2, 3, 1, 5, 7, 0, 6, 4] = out581 := by decide +kernel

def out582 : List Schedule := []

theorem checked582 : fastSearch 2 10 [3, 2, 5, 1, 7, 0, 6, 4] = out582 := by decide +kernel

theorem next583 : fastNext 2 [2, 3, 1, 5, 0, 7, 4, 6] = [[[2], [3], [1, 5], [0, 7], [4], [6]], [[2], [3], [1, 5], [0], [7], [4, 6]], [[2], [3], [1], [5], [0, 7], [4, 6]], [[2, 3], [1, 5], [0, 7], [4, 6]]] := by decide +kernel

def out584 : List Schedule := []

theorem checked584 : fastSearch 2 11 [2, 3, 1, 0, 7, 5, 4, 6] = out584 := by decide +kernel

def out585 : List Schedule := []

theorem checked585 : fastSearch 2 11 [2, 1, 3, 7, 5, 0, 4, 6] = out585 := by decide +kernel

def out586 : List Schedule := []

theorem checked586 : fastSearch 2 11 [2, 3, 1, 0, 5, 7, 6, 4] = out586 := by decide +kernel

def out587 : List Schedule := []

theorem checked587 : fastSearch 2 11 [2, 1, 3, 5, 0, 7, 6, 4] = out587 := by decide +kernel

def out588 : List Schedule := []

theorem checked588 : fastSearch 2 11 [2, 1, 3, 0, 7, 5, 6, 4] = out588 := by decide +kernel

def out589 : List Schedule := []

theorem checked589 : fastSearch 2 11 [2, 3, 1, 7, 5, 0, 6, 4] = out589 := by decide +kernel

theorem next590 : fastNext 2 [2, 1, 3, 0, 5, 7, 4, 6] = [[[2], [1, 3], [0, 5], [7], [4], [6]], [[2], [1, 3], [0], [5, 7], [4], [6]], [[2], [1], [3], [0, 5, 7], [4], [6]], [[2], [1, 3], [0], [5], [7], [4, 6]], [[2], [1], [3], [0, 5], [7], [4, 6]], [[2], [1], [3], [0], [5, 7], [4, 6]], [[2], [1, 3], [0, 5, 7], [4, 6]]] := by decide +kernel

theorem next591 : fastNext 2 [2, 1, 0, 3, 5, 4, 7, 6] = [[[2], [1], [0, 3, 5], [4], [7], [6]], [[2], [1], [0, 3], [5], [4, 7], [6]], [[2], [1], [0], [3, 5], [4, 7], [6]]] := by decide +kernel

def out592 : List Schedule := []

theorem checked592 : fastSearch 2 11 [1, 3, 5, 2, 0, 7, 4, 6] = out592 := by decide +kernel

def out593 : List Schedule := []

theorem checked593 : fastSearch 2 11 [3, 1, 0, 2, 7, 5, 4, 6] = out593 := by decide +kernel

def out594 : List Schedule := []

theorem checked594 : fastSearch 2 11 [3, 1, 7, 5, 2, 0, 4, 6] = out594 := by decide +kernel

def out595 : List Schedule := []

theorem checked595 : fastSearch 2 11 [3, 1, 0, 2, 5, 7, 6, 4] = out595 := by decide +kernel

def out596 : List Schedule := []

theorem checked596 : fastSearch 2 11 [3, 1, 5, 2, 0, 7, 6, 4] = out596 := by decide +kernel

def out597 : List Schedule := []

theorem checked597 : fastSearch 2 11 [1, 3, 0, 2, 7, 5, 6, 4] = out597 := by decide +kernel

def out598 : List Schedule := []

theorem checked598 : fastSearch 2 11 [3, 1, 2, 0, 7, 5, 6, 4] = out598 := by decide +kernel

def out599 : List Schedule := []

theorem checked599 : fastSearch 2 11 [3, 1, 0, 7, 5, 2, 6, 4] = out599 := by decide +kernel

end MarkedDeterminantCoverage2
