/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction33
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction33.checked660
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out660 : List Schedule := []

theorem checked660 : fastSearch 3 12 [3, 2, 1, 6, 4, 0, 5, 7] = out660 := by decide +kernel

def out661 : List Schedule := []

theorem checked661 : fastSearch 3 12 [3, 2, 1, 4, 0, 6, 7, 5] = out661 := by decide +kernel

def out662 : List Schedule := []

theorem checked662 : fastSearch 3 12 [3, 2, 1, 0, 6, 4, 7, 5] = out662 := by decide +kernel

theorem next663 : fastNext 3 [3, 2, 1, 0, 4, 6, 5, 7] = [[[3], [2], [1], [0, 4, 6], [5], [7]], [[3], [2], [1], [0, 4], [6], [5, 7]], [[3], [2], [1], [0], [4, 6], [5, 7]]] := by decide +kernel

def out664 : List Schedule := []

theorem checked664 : fastSearch 3 10 [6, 4, 1, 3, 0, 2, 5, 7] = out664 := by decide +kernel

def out665 : List Schedule := []

theorem checked665 : fastSearch 3 10 [4, 1, 6, 3, 2, 0, 5, 7] = out665 := by decide +kernel

def out666 : List Schedule := []

theorem checked666 : fastSearch 3 10 [1, 6, 4, 3, 2, 0, 5, 7] = out666 := by decide +kernel

def out667 : List Schedule := []

theorem checked667 : fastSearch 3 10 [1, 6, 4, 3, 0, 5, 2, 7] = out667 := by decide +kernel

def out668 : List Schedule := [[[[1, 4], [6], [3], [5], [2], [0, 7]], [[4], [1, 6], [3], [5], [2, 7], [0]], [[4, 6], [1, 3, 5, 7], [2], [0]], [[6], [4, 7], [5], [3], [1, 2], [0]], [[6, 7], [4, 5], [3], [2], [1], [0]]]]

theorem checked668 : fastSearch 3 10 [1, 4, 6, 3, 5, 2, 0, 7] = out668 := by decide +kernel

def out669 : List Schedule := []

theorem checked669 : fastSearch 3 10 [6, 4, 1, 3, 5, 2, 0, 7] = out669 := by decide +kernel

def out670 : List Schedule := []

theorem checked670 : fastSearch 3 10 [1, 6, 4, 3, 0, 2, 7, 5] = out670 := by decide +kernel

def out671 : List Schedule := []

theorem checked671 : fastSearch 3 10 [1, 4, 6, 3, 2, 0, 7, 5] = out671 := by decide +kernel

def out672 : List Schedule := []

theorem checked672 : fastSearch 3 10 [6, 4, 1, 3, 2, 0, 7, 5] = out672 := by decide +kernel

def out673 : List Schedule := []

theorem checked673 : fastSearch 3 10 [6, 4, 1, 3, 0, 7, 5, 2] = out673 := by decide +kernel

def out674 : List Schedule := []

theorem checked674 : fastSearch 3 10 [6, 4, 1, 3, 7, 5, 2, 0] = out674 := by decide +kernel

theorem next675 : fastNext 3 [1, 4, 6, 3, 0, 2, 5, 7] = [[[1, 4, 6], [3], [0], [2], [5], [7]], [[1, 4], [6], [3], [0, 2], [5], [7]], [[1], [4, 6], [3], [0, 2], [5], [7]], [[1, 4], [6], [3], [0], [2, 5], [7]], [[1], [4, 6], [3], [0], [2, 5], [7]], [[1], [4], [6], [3], [0, 2, 5], [7]], [[1, 4, 6], [3], [0, 2, 5], [7]], [[1, 4], [6], [3], [0], [2], [5, 7]], [[1], [4, 6], [3], [0], [2], [5, 7]], [[1], [4], [6], [3], [0, 2], [5, 7]], [[1, 4, 6], [3], [0, 2], [5, 7]], [[1], [4], [6], [3], [0], [2, 5, 7]], [[1, 4, 6], [3], [0], [2, 5, 7]], [[1, 4, 6], [3], [0, 2, 5, 7]]] := by decide +kernel

def out676 : List Schedule := [[[[4], [1, 6], [3], [0, 5], [2], [7]], [[4], [6], [1], [3], [5], [0, 2, 7]], [[4, 6], [1, 3, 5, 7], [2], [0]], [[6], [4, 7], [5], [3], [1, 2], [0]], [[6, 7], [4, 5], [3], [2], [1], [0]]], [[[4], [1, 6], [3], [0, 5], [2], [7]], [[4], [6], [1], [3, 5], [0, 2, 7]], [[4, 6], [1, 5], [3], [7], [2], [0]], [[6], [4], [5], [1, 3, 7], [2], [0]], [[6], [4, 5, 7], [3], [1], [2], [0]], [[6, 7], [5], [4], [3], [1, 2], [0]]], [[[4], [1, 6], [3], [0], [5], [2, 7]], [[4], [6], [1], [3], [0, 5, 7], [2]], [[4], [6], [1, 3, 7], [5], [0], [2]], [[4], [6], [7], [3], [1, 5], [0, 2]], [[4, 6, 7], [3, 5], [1], [2], [0]], [[7], [6], [4, 5], [3], [1, 2], [0]]], [[[4], [1], [6], [3], [0, 5], [2, 7]], [[4], [1, 6], [3], [5], [0, 7], [2]], [[4], [6], [1, 3, 5, 7], [0, 2]], [[4, 6, 7], [5], [3], [1], [2], [0]], [[7], [6], [4, 5], [3], [1, 2], [0]]], [[[4], [1], [6], [3], [0, 5], [2, 7]], [[4], [1, 6], [3], [5], [0, 7], [2]], [[4, 6], [1, 3, 5, 7], [0, 2]], [[6], [4, 7], [5], [3], [1, 2], [0]], [[6, 7], [4, 5], [3], [2], [1], [0]]]]

theorem checked676 : fastSearch 3 11 [4, 1, 6, 3, 0, 5, 2, 7] = out676 := by decide +kernel

def out677 : List Schedule := []

theorem checked677 : fastSearch 3 11 [4, 1, 0, 3, 6, 2, 7, 5] = out677 := by decide +kernel

def out678 : List Schedule := []

theorem checked678 : fastSearch 3 11 [4, 1, 6, 3, 0, 2, 7, 5] = out678 := by decide +kernel

def out679 : List Schedule := [[[[1], [4], [0, 3, 6], [7], [5], [2]], [[1, 4], [6], [3], [0, 7], [5], [2]], [[4], [1, 6], [3], [7], [0, 5], [2]], [[4], [6], [1, 3, 7], [5], [0], [2]], [[4], [6], [7], [3], [1, 5], [0, 2]], [[4, 6, 7], [3, 5], [1], [2], [0]], [[7], [6], [4, 5], [3], [1, 2], [0]]], [[[1, 4], [0, 3, 6, 7], [5], [2]], [[4], [1, 7], [6], [3], [0, 5], [2]], [[4, 7], [1, 6], [3], [5], [0], [2]], [[7], [4], [6], [1, 3, 5], [0], [2]], [[7], [4, 6], [5], [3], [1], [0, 2]], [[7], [6], [4, 5], [3], [1, 2], [0]]], [[[1, 4], [0, 3, 6, 7], [5], [2]], [[4], [1, 7], [6], [3], [0, 5], [2]], [[4, 7], [1, 6], [3], [5], [0], [2]], [[7], [4, 6], [1], [3], [5], [0, 2]], [[7], [6], [4], [1, 3, 5], [2], [0]], [[7], [6], [4, 5], [3], [1, 2], [0]]], [[[1, 4], [0, 3, 6, 7], [5], [2]], [[4], [1, 7], [6], [3], [0, 5], [2]], [[4, 7], [1, 6], [3], [5], [0], [2]], [[7], [4, 6], [1, 3, 5], [0, 2]], [[7], [6], [4, 5], [3], [1, 2], [0]]]]

theorem checked679 : fastSearch 3 11 [1, 4, 0, 3, 6, 7, 5, 2] = out679 := by decide +kernel

end MarkedDeterminantCoverage3
