/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction41
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction41.checked820
   digest: Kernel-checked exact fast sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out820 : List Schedule := [[[[1], [3], [2, 5], [4], [0, 7], [6]], [[1, 3, 5], [2, 4], [7], [0], [6]], [[5], [3], [1], [4], [2, 7], [0, 6]], [[5], [3], [1, 4, 7], [2], [6], [0]], [[5], [3, 7], [4], [1], [2, 6], [0]], [[5, 7], [3], [4], [1, 6], [2], [0]], [[7], [5], [3, 4, 6], [1], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[1], [3], [2, 5], [4], [0, 7], [6]], [[1], [3], [5], [2, 4, 7], [0], [6]], [[1], [3, 5], [7], [4], [2], [0, 6]], [[1, 5], [3, 7], [4], [2], [6], [0]], [[5], [1, 7], [3], [4], [2, 6], [0]], [[5, 7], [1, 3, 4, 6], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[1], [3], [2, 5], [4], [0, 7], [6]], [[1], [3, 5], [2], [4], [7], [0, 6]], [[1], [5], [3], [2, 4, 7], [6], [0]], [[1, 5], [3, 7], [4], [2], [6], [0]], [[5], [1, 7], [3], [4], [2, 6], [0]], [[5, 7], [1, 3, 4, 6], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[1], [3], [2, 5], [4], [0, 7], [6]], [[1], [3, 5], [2, 4, 7], [0, 6]], [[1, 5], [3, 7], [4], [2], [6], [0]], [[5], [1, 7], [3], [4], [2, 6], [0]], [[5, 7], [1, 3, 4, 6], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]]]

theorem checked820 : fastSearch 4 11 [1, 3, 2, 5, 4, 0, 7, 6] = out820 := by decide +kernel

def out821 : List Schedule := [[[[3], [1], [2], [0, 4, 7], [5], [6]], [[3], [1], [2, 7], [4], [0], [5, 6]], [[3], [1, 7], [2], [4], [0, 6], [5]], [[3], [7], [1, 2, 4, 6], [0, 5]], [[3, 7], [6], [4], [2], [1, 5], [0]], [[7], [3, 6], [4], [2, 5], [1], [0]], [[7], [6], [3, 4, 5], [2], [1], [0]]]]

theorem checked821 : fastSearch 4 11 [3, 1, 2, 0, 4, 7, 5, 6] = out821 := by decide +kernel

def out822 : List Schedule := []

theorem checked822 : fastSearch 4 11 [3, 1, 2, 7, 5, 4, 0, 6] = out822 := by decide +kernel

theorem next823 : fastNext 4 [1, 3, 2, 0, 4, 5, 7, 6] = [[[1], [3], [2], [0, 4, 5], [7], [6]], [[1, 3], [2], [0], [4], [5, 7], [6]], [[1, 3], [2], [0, 4, 5, 7], [6]]] := by decide +kernel

def out824 : List Schedule := []

theorem checked824 : fastSearch 4 12 [1, 3, 2, 0, 5, 4, 7, 6] = out824 := by decide +kernel

def out825 : List Schedule := []

theorem checked825 : fastSearch 4 12 [1, 5, 4, 3, 2, 0, 7, 6] = out825 := by decide +kernel

def out826 : List Schedule := [[[[2], [7], [3], [1, 4], [0, 5, 6]], [[2, 7], [3], [4], [1, 6], [5], [0]], [[7], [2, 3], [4], [6], [1, 5], [0]], [[7], [3], [2, 4, 6], [5], [1], [0]], [[7], [3, 6], [4], [2, 5], [1], [0]], [[7], [6], [3, 4, 5], [2], [1], [0]]]]

theorem checked826 : fastSearch 4 9 [2, 7, 3, 1, 4, 0, 5, 6] = out826 := by decide +kernel

def out827 : List Schedule := [[[[2], [3], [1, 7], [4], [5], [0, 6]], [[2, 3, 7], [1, 4], [5], [6], [0]], [[7], [3], [2], [4], [1, 5, 6], [0]], [[7], [3], [2, 4, 6], [5], [1], [0]], [[7], [3, 6], [4], [2, 5], [1], [0]], [[7], [6], [3, 4, 5], [2], [1], [0]]]]

theorem checked827 : fastSearch 4 9 [2, 3, 1, 7, 4, 5, 0, 6] = out827 := by decide +kernel

def out828 : List Schedule := []

theorem checked828 : fastSearch 4 9 [2, 1, 7, 3, 4, 5, 0, 6] = out828 := by decide +kernel

def out829 : List Schedule := []

theorem checked829 : fastSearch 4 9 [2, 3, 1, 7, 4, 0, 6, 5] = out829 := by decide +kernel

def out830 : List Schedule := []

theorem checked830 : fastSearch 4 9 [2, 1, 3, 7, 4, 6, 5, 0] = out830 := by decide +kernel

def out831 : List Schedule := []

theorem checked831 : fastSearch 4 9 [2, 7, 3, 1, 4, 6, 5, 0] = out831 := by decide +kernel

theorem next832 : fastNext 4 [2, 1, 3, 7, 4, 0, 5, 6] = [[[2], [1, 3, 7], [4], [0], [5], [6]], [[2], [1, 3], [7], [4], [0, 5], [6]], [[2], [1], [3, 7], [4], [0, 5], [6]], [[2], [1, 3], [7], [4], [0], [5, 6]], [[2], [1], [3, 7], [4], [0], [5, 6]], [[2], [1], [3], [7], [4], [0, 5, 6]], [[2], [1, 3, 7], [4], [0, 5, 6]]] := by decide +kernel

def out833 : List Schedule := []

theorem checked833 : fastSearch 4 10 [2, 3, 1, 7, 4, 0, 6, 5] = out833 := by decide +kernel

theorem next834 : fastNext 4 [2, 1, 3, 0, 4, 7, 5, 6] = [[[2], [1], [3], [0, 4, 7], [5], [6]], [[2], [1, 3], [0], [4], [7], [5, 6]], [[2], [1, 3], [0, 4, 7], [5, 6]]] := by decide +kernel

def out835 : List Schedule := []

theorem checked835 : fastSearch 4 10 [2, 1, 7, 0, 4, 3, 5, 6] = out835 := by decide +kernel

def out836 : List Schedule := []

theorem checked836 : fastSearch 4 10 [2, 1, 0, 7, 4, 5, 3, 6] = out836 := by decide +kernel

def out837 : List Schedule := []

theorem checked837 : fastSearch 4 10 [1, 2, 7, 0, 4, 5, 3, 6] = out837 := by decide +kernel

def out838 : List Schedule := []

theorem checked838 : fastSearch 4 10 [2, 1, 0, 7, 4, 3, 6, 5] = out838 := by decide +kernel

def out839 : List Schedule := [[[[1], [2, 7], [0], [4], [3, 6], [5]], [[1], [7], [2], [0, 4, 6], [3], [5]], [[1, 7], [2, 6], [4], [0], [3], [5]], [[7], [1], [6], [2, 4], [0, 3, 5]], [[7], [1, 6], [4], [2, 5], [3], [0]], [[7], [6], [1, 4, 5], [2], [3], [0]], [[7], [6], [5], [4], [1, 2, 3], [0]]]]

theorem checked839 : fastSearch 4 10 [1, 2, 7, 0, 4, 3, 6, 5] = out839 := by decide +kernel

end MarkedDeterminantCoverage4
