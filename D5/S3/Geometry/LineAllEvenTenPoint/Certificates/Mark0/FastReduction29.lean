/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction29
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction29.next580
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next580 : fastNext 0 [0, 1, 3, 5, 2, 6, 4, 7] = [[[0], [1, 3, 5], [2], [6], [4], [7]], [[0], [1, 3], [5], [2, 6], [4], [7]], [[0], [1], [3, 5], [2, 6], [4], [7]], [[0, 1, 3, 5], [2, 6], [4], [7]], [[0], [1, 3], [5], [2], [6], [4, 7]], [[0], [1], [3, 5], [2], [6], [4, 7]], [[0, 1, 3, 5], [2], [6], [4, 7]], [[0], [1], [3], [5], [2, 6], [4, 7]], [[0, 1, 3], [5], [2, 6], [4, 7]], [[0, 1], [3, 5], [2, 6], [4, 7]], [[0], [1, 3, 5], [2, 6], [4, 7]], [[0, 1, 3, 5], [2, 6], [4, 7]]] := by decide +kernel

def out581 : List Schedule := []

theorem checked581 : fastSearch 0 12 [3, 1, 0, 5, 2, 6, 4, 7] = out581 := by decide +kernel

def out582 : List Schedule := []

theorem checked582 : fastSearch 0 11 [0, 3, 5, 2, 1, 4, 7, 6] = out582 := by decide +kernel

def out583 : List Schedule := []

theorem checked583 : fastSearch 0 11 [3, 0, 5, 2, 1, 4, 7, 6] = out583 := by decide +kernel

def out584 : List Schedule := []

theorem checked584 : fastSearch 0 9 [0, 5, 3, 7, 1, 2, 4, 6] = out584 := by decide +kernel

def out585 : List Schedule := []

theorem checked585 : fastSearch 0 9 [0, 3, 5, 7, 1, 4, 2, 6] = out585 := by decide +kernel

def out586 : List Schedule := []

theorem checked586 : fastSearch 0 9 [5, 3, 0, 7, 1, 4, 2, 6] = out586 := by decide +kernel

def out587 : List Schedule := []

theorem checked587 : fastSearch 0 9 [0, 5, 3, 1, 7, 2, 6, 4] = out587 := by decide +kernel

def out588 : List Schedule := []

theorem checked588 : fastSearch 0 9 [0, 3, 5, 7, 1, 2, 6, 4] = out588 := by decide +kernel

def out589 : List Schedule := []

theorem checked589 : fastSearch 0 9 [5, 3, 0, 7, 1, 2, 6, 4] = out589 := by decide +kernel

def out590 : List Schedule := []

theorem checked590 : fastSearch 0 9 [0, 3, 5, 1, 7, 6, 4, 2] = out590 := by decide +kernel

def out591 : List Schedule := []

theorem checked591 : fastSearch 0 9 [3, 0, 5, 1, 7, 6, 4, 2] = out591 := by decide +kernel

def out592 : List Schedule := []

theorem checked592 : fastSearch 0 9 [5, 3, 0, 1, 7, 6, 4, 2] = out592 := by decide +kernel

def out593 : List Schedule := []

theorem checked593 : fastSearch 0 9 [0, 5, 3, 7, 1, 6, 4, 2] = out593 := by decide +kernel

def out594 : List Schedule := []

theorem checked594 : fastSearch 0 9 [5, 3, 0, 7, 1, 6, 4, 2] = out594 := by decide +kernel

theorem next595 : fastNext 0 [0, 3, 5, 1, 7, 2, 4, 6] = [[[0], [3, 5], [1, 7], [2], [4], [6]], [[0], [3, 5], [1], [7], [2, 4], [6]], [[0], [3], [5], [1, 7], [2, 4], [6]], [[0, 3, 5], [1, 7], [2, 4], [6]], [[0], [3, 5], [1], [7], [2], [4, 6]], [[0], [3], [5], [1, 7], [2], [4, 6]], [[0, 3, 5], [1, 7], [2], [4, 6]], [[0], [3], [5], [1], [7], [2, 4, 6]], [[0, 3], [5], [1], [7], [2, 4, 6]], [[0, 3, 5], [1], [7], [2, 4, 6]], [[0], [3, 5], [1, 7], [2, 4, 6]], [[0, 3, 5], [1, 7], [2, 4, 6]]] := by decide +kernel

def out596 : List Schedule := []

theorem checked596 : fastSearch 0 10 [0, 3, 1, 5, 7, 2, 6, 4] = out596 := by decide +kernel

def out597 : List Schedule := []

theorem checked597 : fastSearch 0 10 [3, 0, 5, 1, 7, 2, 6, 4] = out597 := by decide +kernel

theorem next598 : fastNext 0 [0, 3, 1, 5, 2, 7, 4, 6] = [[[0], [3], [1, 5], [2, 7], [4], [6]], [[0], [3], [1, 5], [2], [7], [4, 6]], [[0], [3], [1], [5], [2, 7], [4, 6]], [[0, 3], [1, 5], [2, 7], [4, 6]]] := by decide +kernel

theorem next599 : fastNext 0 [0, 3, 1, 2, 5, 4, 7, 6] = [[[0], [3], [1, 2, 5], [4], [7], [6]], [[0, 3], [1, 2, 5], [4], [7], [6]], [[0], [3], [1, 2], [5], [4, 7], [6]], [[0], [3], [1], [2, 5], [4, 7], [6]]] := by decide +kernel

end MarkedDeterminantCoverage0
