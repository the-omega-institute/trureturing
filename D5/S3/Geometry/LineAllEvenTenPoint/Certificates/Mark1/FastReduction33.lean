/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction33
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction33.checked660
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out660 : List Schedule := []

theorem checked660 : fastSearch 1 10 [1, 3, 7, 5, 0, 2, 4, 6] = out660 := by decide +kernel

def out661 : List Schedule := []

theorem checked661 : fastSearch 1 10 [3, 1, 7, 5, 0, 2, 4, 6] = out661 := by decide +kernel

def out662 : List Schedule := []

theorem checked662 : fastSearch 1 10 [1, 3, 0, 5, 7, 6, 4, 2] = out662 := by decide +kernel

def out663 : List Schedule := []

theorem checked663 : fastSearch 1 10 [3, 1, 0, 5, 7, 6, 4, 2] = out663 := by decide +kernel

def out664 : List Schedule := []

theorem checked664 : fastSearch 1 10 [1, 3, 7, 5, 0, 6, 4, 2] = out664 := by decide +kernel

def out665 : List Schedule := []

theorem checked665 : fastSearch 1 10 [3, 1, 7, 5, 0, 6, 4, 2] = out665 := by decide +kernel

theorem next666 : fastNext 1 [1, 3, 0, 5, 7, 2, 4, 6] = [[[1], [3], [0, 5, 7], [2], [4], [6]], [[1, 3], [0, 5, 7], [2], [4], [6]], [[1], [3], [0, 5], [7], [2, 4], [6]], [[1], [3], [0], [5, 7], [2, 4], [6]], [[1], [3], [0, 5], [7], [2], [4, 6]], [[1], [3], [0], [5, 7], [2], [4, 6]], [[1], [3], [0], [5], [7], [2, 4, 6]], [[1, 3], [0], [5], [7], [2, 4, 6]], [[1], [3], [0, 5, 7], [2, 4, 6]], [[1, 3], [0, 5, 7], [2, 4, 6]]] := by decide +kernel

def out667 : List Schedule := []

theorem checked667 : fastSearch 1 10 [1, 5, 0, 7, 3, 2, 4, 6] = out667 := by decide +kernel

def out668 : List Schedule := []

theorem checked668 : fastSearch 1 10 [1, 5, 0, 3, 7, 4, 2, 6] = out668 := by decide +kernel

def out669 : List Schedule := []

theorem checked669 : fastSearch 1 10 [1, 0, 5, 7, 3, 4, 2, 6] = out669 := by decide +kernel

def out670 : List Schedule := []

theorem checked670 : fastSearch 1 10 [1, 5, 0, 3, 7, 2, 6, 4] = out670 := by decide +kernel

def out671 : List Schedule := []

theorem checked671 : fastSearch 1 10 [1, 0, 5, 7, 3, 2, 6, 4] = out671 := by decide +kernel

def out672 : List Schedule := []

theorem checked672 : fastSearch 1 10 [1, 0, 5, 3, 7, 6, 4, 2] = out672 := by decide +kernel

def out673 : List Schedule := []

theorem checked673 : fastSearch 1 10 [1, 5, 0, 7, 3, 6, 4, 2] = out673 := by decide +kernel

theorem next674 : fastNext 1 [1, 0, 5, 3, 7, 2, 4, 6] = [[[1], [0, 5], [3, 7], [2], [4], [6]], [[1], [0, 5], [3], [7], [2, 4], [6]], [[1], [0], [5], [3, 7], [2, 4], [6]], [[1], [0, 5], [3], [7], [2], [4, 6]], [[1], [0], [5], [3, 7], [2], [4, 6]], [[1], [0], [5], [3], [7], [2, 4, 6]], [[1], [0, 5], [3, 7], [2, 4, 6]]] := by decide +kernel

def out675 : List Schedule := []

theorem checked675 : fastSearch 1 11 [1, 0, 5, 3, 2, 7, 6, 4] = out675 := by decide +kernel

def out676 : List Schedule := []

theorem checked676 : fastSearch 1 10 [1, 5, 3, 0, 7, 2, 6, 4] = out676 := by decide +kernel

def out677 : List Schedule := []

theorem checked677 : fastSearch 1 10 [1, 0, 7, 5, 3, 2, 6, 4] = out677 := by decide +kernel

def out678 : List Schedule := []

theorem checked678 : fastSearch 1 10 [1, 3, 0, 5, 7, 6, 2, 4] = out678 := by decide +kernel

def out679 : List Schedule := []

theorem checked679 : fastSearch 1 10 [1, 0, 5, 3, 7, 6, 2, 4] = out679 := by decide +kernel

end MarkedDeterminantCoverage1
