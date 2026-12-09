/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction29
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction29.checked580
   digest: Kernel-checked exact fast sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out580 : List Schedule := []

theorem checked580 : fastSearch 4 10 [2, 3, 7, 6, 4, 1, 0, 5] = out580 := by decide +kernel

def out581 : List Schedule := []

theorem checked581 : fastSearch 4 10 [3, 2, 7, 6, 4, 1, 0, 5] = out581 := by decide +kernel

theorem next582 : fastNext 4 [2, 3, 0, 1, 4, 6, 7, 5] = [[[2, 3], [0, 1], [4], [6], [7], [5]], [[2], [3], [0], [1, 4, 6], [7], [5]], [[2, 3], [0, 1, 4, 6], [7], [5]], [[2, 3], [0], [1], [4], [6, 7], [5]], [[2], [3], [0, 1], [4], [6, 7], [5]], [[2, 3], [0, 1, 4], [6, 7], [5]], [[2, 3], [0, 1], [4, 6, 7], [5]], [[2, 3], [0], [1, 4, 6, 7], [5]], [[2], [3], [0, 1, 4, 6, 7], [5]], [[2, 3], [0, 1, 4, 6, 7], [5]]] := by decide +kernel

def out583 : List Schedule := []

theorem checked583 : fastSearch 4 10 [3, 2, 6, 0, 4, 1, 7, 5] = out583 := by decide +kernel

def out584 : List Schedule := []

theorem checked584 : fastSearch 4 10 [3, 2, 0, 6, 4, 7, 1, 5] = out584 := by decide +kernel

def out585 : List Schedule := []

theorem checked585 : fastSearch 4 9 [6, 3, 2, 0, 4, 7, 1, 5] = out585 := by decide +kernel

def out586 : List Schedule := []

theorem checked586 : fastSearch 4 9 [6, 3, 2, 4, 0, 7, 1, 5] = out586 := by decide +kernel

def out587 : List Schedule := []

theorem checked587 : fastSearch 4 9 [6, 3, 2, 0, 7, 4, 1, 5] = out587 := by decide +kernel

def out588 : List Schedule := [[[[2], [3, 6, 7], [4], [0], [1], [5]], [[2, 7], [6], [3], [4], [0], [1, 5]], [[7], [2, 6], [3], [4], [0, 5], [1]], [[7], [6], [2, 3, 4, 5], [0, 1]]], [[[2], [3, 6], [7], [4], [0], [1, 5]], [[2, 6], [3, 7], [4], [0], [5], [1]], [[6], [2, 7], [3], [4], [0, 5], [1]], [[6, 7], [2, 3, 4, 5], [0, 1]]], [[[2], [3, 6], [7], [4], [0], [1, 5]], [[2], [6], [3, 7], [4], [0, 5], [1]], [[2, 6, 7], [3], [4], [5], [0], [1]], [[7], [6], [2, 3, 4, 5], [0, 1]]]]

theorem checked588 : fastSearch 4 9 [2, 3, 6, 7, 4, 0, 1, 5] = out588 := by decide +kernel

def out589 : List Schedule := []

theorem checked589 : fastSearch 4 9 [6, 3, 2, 7, 4, 0, 1, 5] = out589 := by decide +kernel

def out590 : List Schedule := []

theorem checked590 : fastSearch 4 9 [3, 2, 6, 0, 4, 7, 5, 1] = out590 := by decide +kernel

def out591 : List Schedule := [[[[2], [6], [3], [0, 4, 7], [5], [1]], [[2, 6], [3, 7], [4], [0], [5], [1]], [[6], [2, 7], [3], [4], [0, 5], [1]], [[6, 7], [2, 3, 4, 5], [0, 1]]], [[[2], [6], [3], [0, 4, 7], [5], [1]], [[2], [6], [3, 7], [4], [0, 5], [1]], [[2, 6, 7], [3], [4], [5], [0], [1]], [[7], [6], [2, 3, 4, 5], [0, 1]]]]

theorem checked591 : fastSearch 4 9 [2, 6, 3, 0, 4, 7, 5, 1] = out591 := by decide +kernel

def out592 : List Schedule := []

theorem checked592 : fastSearch 4 9 [3, 2, 6, 7, 4, 0, 5, 1] = out592 := by decide +kernel

def out593 : List Schedule := [[[[2, 6], [3, 7], [4], [0], [5], [1]], [[6], [2, 7], [3], [4], [0, 5], [1]], [[6, 7], [2, 3, 4, 5], [0, 1]]], [[[2], [6], [3, 7], [4], [0, 5], [1]], [[2, 6, 7], [3], [4], [5], [0], [1]], [[7], [6], [2, 3, 4, 5], [0, 1]]]]

theorem checked593 : fastSearch 4 9 [2, 6, 3, 7, 4, 0, 5, 1] = out593 := by decide +kernel

def out594 : List Schedule := []

theorem checked594 : fastSearch 4 9 [6, 3, 2, 7, 4, 0, 5, 1] = out594 := by decide +kernel

theorem next595 : fastNext 4 [2, 3, 6, 0, 4, 7, 1, 5] = [[[2, 3, 6], [0], [4], [7], [1], [5]], [[2, 3, 6], [0, 4], [7], [1], [5]], [[2, 3, 6], [0], [4, 7], [1], [5]], [[2], [3], [6], [0, 4, 7], [1], [5]], [[2, 3, 6], [0, 4, 7], [1], [5]], [[2, 3], [6], [0], [4], [7], [1, 5]], [[2], [3, 6], [0], [4], [7], [1, 5]], [[2, 3], [6], [0, 4, 7], [1, 5]], [[2], [3, 6], [0, 4, 7], [1, 5]], [[2, 3, 6], [0, 4, 7], [1, 5]]] := by decide +kernel

theorem next596 : fastNext 4 [2, 3, 0, 6, 4, 1, 7, 5] = [[[2, 3], [0, 6], [4], [1], [7], [5]], [[2, 3], [0], [6], [4], [1, 7], [5]], [[2], [3], [0, 6], [4], [1, 7], [5]]] := by decide +kernel

theorem next597 : fastNext 4 [2, 0, 3, 1, 4, 6, 5, 7] = [[[2], [0], [3], [1, 4, 6], [5], [7]], [[2], [0, 3], [1], [4], [6], [5, 7]], [[2], [0, 3], [1, 4, 6], [5, 7]]] := by decide +kernel

def out598 : List Schedule := [[[[2], [6], [0], [1, 4, 5], [3], [7]], [[2, 6], [0], [5], [4], [1], [3, 7]], [[6], [2], [0, 5], [4], [1, 7], [3]], [[6], [2], [5], [0, 4, 7], [1], [3]], [[6], [2, 5, 7], [4], [0], [1], [3]], [[6], [7], [5], [2, 4], [0, 1, 3]], [[6, 7], [5], [4], [2, 3], [1], [0]]], [[[2], [6], [0], [1, 4, 5], [3], [7]], [[2], [6], [0, 5], [4], [1], [3, 7]], [[2, 6], [5], [0], [4], [1, 7], [3]], [[6], [2], [5], [0, 4, 7], [1], [3]], [[6], [2, 5, 7], [4], [0], [1], [3]], [[6], [7], [5], [2, 4], [0, 1, 3]], [[6, 7], [5], [4], [2, 3], [1], [0]]], [[[2, 6], [0, 1, 4, 5], [3], [7]], [[6], [2], [5], [4], [1], [0, 3, 7]], [[6], [2, 5], [4], [1, 7], [3], [0]], [[6], [5], [2, 4, 7], [1], [3], [0]], [[6], [5, 7], [4], [2], [1, 3], [0]], [[6, 7], [5], [4], [2, 3], [1], [0]]], [[[2, 6], [0], [1], [4], [5], [3, 7]], [[6], [2], [0], [1, 4, 5], [7], [3]], [[6], [2], [0, 5], [4], [1, 7], [3]], [[6], [2], [5], [0, 4, 7], [1], [3]], [[6], [2, 5, 7], [4], [0], [1], [3]], [[6], [7], [5], [2, 4], [0, 1, 3]], [[6, 7], [5], [4], [2, 3], [1], [0]]], [[[2, 6], [0], [1, 4, 5], [3, 7]], [[6], [2], [0, 5], [4], [1, 7], [3]], [[6], [2], [5], [0, 4, 7], [1], [3]], [[6], [2, 5, 7], [4], [0], [1], [3]], [[6], [7], [5], [2, 4], [0, 1, 3]], [[6, 7], [5], [4], [2, 3], [1], [0]]], [[[2, 6], [0, 1, 4, 5], [3, 7]], [[6], [2, 5], [4], [1], [0, 7], [3]], [[6], [5], [2], [4], [1, 7], [0, 3]], [[6], [5], [2, 4, 7], [1], [3], [0]], [[6], [5, 7], [4], [2], [1, 3], [0]], [[6, 7], [5], [4], [2, 3], [1], [0]]]]

theorem checked598 : fastSearch 4 10 [2, 6, 0, 1, 4, 5, 3, 7] = out598 := by decide +kernel

def out599 : List Schedule := []

theorem checked599 : fastSearch 4 10 [2, 6, 0, 1, 4, 3, 7, 5] = out599 := by decide +kernel

end MarkedDeterminantCoverage4
