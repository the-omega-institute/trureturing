/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction33
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction33.checked660
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out660 : List Schedule := []

theorem checked660 : fastSearch 6 11 [1, 3, 0, 7, 5, 2, 6, 4] = out660 := by decide +kernel

def out661 : List Schedule := []

theorem checked661 : fastSearch 6 11 [1, 3, 7, 5, 2, 0, 6, 4] = out661 := by decide +kernel

def out662 : List Schedule := []

theorem checked662 : fastSearch 6 11 [3, 1, 7, 5, 2, 0, 6, 4] = out662 := by decide +kernel

theorem next663 : fastNext 6 [1, 3, 0, 2, 5, 7, 4, 6] = [[[1, 3], [0, 2], [5], [7], [4], [6]], [[1, 3], [0], [2, 5], [7], [4], [6]], [[1], [3], [0, 2, 5], [7], [4], [6]], [[1, 3], [0], [2], [5, 7], [4], [6]], [[1], [3], [0, 2], [5, 7], [4], [6]], [[1], [3], [0], [2, 5, 7], [4], [6]], [[1], [3], [0, 2, 5], [7], [4, 6]], [[1, 3], [0, 2], [5, 7], [4, 6]], [[1], [3], [0], [2, 5, 7], [4, 6]], [[1], [3], [0, 2, 5, 7], [4, 6]], [[1, 3], [0, 2, 5, 7], [4, 6]]] := by decide +kernel

def out664 : List Schedule := []

theorem checked664 : fastSearch 6 11 [1, 5, 3, 0, 2, 7, 4, 6] = out664 := by decide +kernel

def out665 : List Schedule := []

theorem checked665 : fastSearch 6 10 [3, 1, 0, 7, 5, 2, 4, 6] = out665 := by decide +kernel

def out666 : List Schedule := []

theorem checked666 : fastSearch 6 10 [1, 3, 7, 5, 0, 2, 4, 6] = out666 := by decide +kernel

def out667 : List Schedule := []

theorem checked667 : fastSearch 6 10 [3, 1, 0, 5, 7, 4, 2, 6] = out667 := by decide +kernel

def out668 : List Schedule := []

theorem checked668 : fastSearch 6 10 [1, 3, 5, 0, 7, 4, 2, 6] = out668 := by decide +kernel

def out669 : List Schedule := []

theorem checked669 : fastSearch 6 10 [1, 3, 0, 7, 5, 4, 2, 6] = out669 := by decide +kernel

def out670 : List Schedule := []

theorem checked670 : fastSearch 6 10 [3, 1, 7, 5, 0, 4, 2, 6] = out670 := by decide +kernel

def out671 : List Schedule := []

theorem checked671 : fastSearch 6 10 [1, 3, 7, 5, 0, 2, 6, 4] = out671 := by decide +kernel

def out672 : List Schedule := []

theorem checked672 : fastSearch 6 10 [3, 1, 5, 0, 7, 6, 4, 2] = out672 := by decide +kernel

def out673 : List Schedule := []

theorem checked673 : fastSearch 6 10 [3, 1, 0, 7, 5, 6, 4, 2] = out673 := by decide +kernel

def out674 : List Schedule := []

theorem checked674 : fastSearch 6 10 [1, 3, 7, 5, 0, 6, 4, 2] = out674 := by decide +kernel

def out675 : List Schedule := []

theorem checked675 : fastSearch 6 10 [3, 1, 7, 5, 0, 6, 4, 2] = out675 := by decide +kernel

theorem next676 : fastNext 6 [1, 3, 0, 5, 7, 2, 4, 6] = [[[1, 3], [0, 5], [7], [2], [4], [6]], [[1, 3], [0], [5, 7], [2], [4], [6]], [[1], [3], [0, 5, 7], [2], [4], [6]], [[1, 3], [0], [5], [7], [2, 4], [6]], [[1], [3], [0, 5], [7], [2, 4], [6]], [[1], [3], [0], [5, 7], [2, 4], [6]], [[1, 3], [0, 5, 7], [2, 4], [6]], [[1], [3], [0, 5, 7], [2], [4, 6]], [[1, 3], [0, 5], [7], [2, 4, 6]], [[1, 3], [0], [5, 7], [2, 4, 6]], [[1], [3], [0, 5, 7], [2, 4, 6]], [[1, 3], [0, 5, 7], [2, 4, 6]]] := by decide +kernel

def out677 : List Schedule := []

theorem checked677 : fastSearch 6 11 [1, 0, 5, 3, 7, 2, 4, 6] = out677 := by decide +kernel

theorem next678 : fastNext 6 [1, 0, 3, 5, 2, 7, 4, 6] = [[[1], [0, 3, 5], [2], [7], [4], [6]], [[1], [0, 3], [5], [2, 7], [4], [6]], [[1], [0], [3, 5], [2, 7], [4], [6]], [[1], [0, 3, 5], [2], [7], [4, 6]]] := by decide +kernel

theorem next679 : fastNext 6 [1, 0, 3, 2, 5, 4, 7, 6] = [[[1], [0, 3], [2, 5], [4], [7], [6]], [[1], [0, 3], [2], [5], [4, 7], [6]], [[1], [0], [3], [2, 5], [4, 7], [6]]] := by decide +kernel

end MarkedDeterminantCoverage6
