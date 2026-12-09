/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction29
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction29.checked580
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out580 : List Schedule := []

theorem checked580 : fastSearch 5 12 [0, 3, 2, 7, 4, 1, 6, 5] = out580 := by decide +kernel

theorem next581 : fastNext 5 [0, 3, 2, 1, 4, 7, 6, 5] = [[[0, 3], [2], [1, 4], [7], [6], [5]], [[0, 3], [2], [1], [4, 7], [6], [5]], [[0], [3], [2], [1, 4, 7], [6], [5]]] := by decide +kernel

def out582 : List Schedule := []

theorem checked582 : fastSearch 5 13 [3, 2, 1, 0, 4, 7, 6, 5] = out582 := by decide +kernel

def out583 : List Schedule := []

theorem checked583 : fastSearch 5 10 [2, 4, 1, 7, 0, 3, 6, 5] = out583 := by decide +kernel

def out584 : List Schedule := []

theorem checked584 : fastSearch 5 10 [2, 1, 4, 7, 0, 6, 3, 5] = out584 := by decide +kernel

theorem next585 : fastNext 5 [2, 1, 4, 0, 7, 3, 6, 5] = [[[2], [1, 4], [0, 7], [3], [6], [5]], [[2], [1, 4], [0], [7], [3, 6], [5]], [[2], [1], [4], [0, 7], [3, 6], [5]]] := by decide +kernel

def out586 : List Schedule := []

theorem checked586 : fastSearch 5 11 [2, 1, 0, 7, 4, 3, 6, 5] = out586 := by decide +kernel

def out587 : List Schedule := []

theorem checked587 : fastSearch 5 11 [1, 2, 7, 4, 0, 3, 6, 5] = out587 := by decide +kernel

def out588 : List Schedule := []

theorem checked588 : fastSearch 5 11 [2, 1, 0, 4, 7, 6, 3, 5] = out588 := by decide +kernel

def out589 : List Schedule := []

theorem checked589 : fastSearch 5 11 [1, 2, 4, 0, 7, 6, 3, 5] = out589 := by decide +kernel

def out590 : List Schedule := []

theorem checked590 : fastSearch 5 11 [1, 2, 0, 7, 4, 6, 3, 5] = out590 := by decide +kernel

def out591 : List Schedule := []

theorem checked591 : fastSearch 5 11 [2, 1, 7, 4, 0, 6, 3, 5] = out591 := by decide +kernel

theorem next592 : fastNext 5 [1, 2, 0, 4, 7, 3, 6, 5] = [[[1, 2], [0, 4], [7], [3], [6], [5]], [[1, 2], [0], [4, 7], [3], [6], [5]], [[1], [2], [0, 4, 7], [3], [6], [5]], [[1, 2], [0], [4], [7], [3, 6], [5]], [[1], [2], [0, 4], [7], [3, 6], [5]], [[1], [2], [0], [4, 7], [3, 6], [5]], [[1, 2], [0, 4, 7], [3, 6], [5]]] := by decide +kernel

def out593 : List Schedule := []

theorem checked593 : fastSearch 5 10 [4, 1, 7, 0, 2, 3, 6, 5] = out593 := by decide +kernel

def out594 : List Schedule := []

theorem checked594 : fastSearch 5 10 [4, 1, 0, 7, 3, 2, 6, 5] = out594 := by decide +kernel

def out595 : List Schedule := []

theorem checked595 : fastSearch 5 10 [1, 4, 7, 0, 3, 2, 6, 5] = out595 := by decide +kernel

def out596 : List Schedule := []

theorem checked596 : fastSearch 5 10 [4, 1, 0, 7, 2, 6, 3, 5] = out596 := by decide +kernel

def out597 : List Schedule := []

theorem checked597 : fastSearch 5 10 [1, 4, 7, 0, 2, 6, 3, 5] = out597 := by decide +kernel

def out598 : List Schedule := []

theorem checked598 : fastSearch 5 10 [1, 4, 0, 7, 6, 3, 2, 5] = out598 := by decide +kernel

def out599 : List Schedule := []

theorem checked599 : fastSearch 5 10 [4, 1, 7, 0, 6, 3, 2, 5] = out599 := by decide +kernel

end MarkedDeterminantCoverage5
