/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction41
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction41.checked820
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out820 : List Schedule := [[[[2, 4], [5], [3], [0, 7], [1], [6]], [[4], [2], [5], [3, 7], [0, 1, 6]], [[4], [2, 5, 7], [3, 6], [1], [0]], [[4, 7], [5], [2, 6], [3], [1], [0]], [[7], [4, 5, 6], [2, 3], [1], [0]]]]

theorem checked820 : fastSearch 3 9 [2, 4, 5, 3, 0, 7, 1, 6] = out820 := by decide +kernel

def out821 : List Schedule := [[[[4], [2], [0, 3, 7], [5], [1], [6]], [[4], [2, 7], [3], [0, 5], [1], [6]], [[4], [7], [2], [3, 5], [0, 1, 6]], [[4, 7], [2, 5], [3], [6], [1], [0]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]]]

theorem checked821 : fastSearch 3 9 [4, 2, 0, 3, 7, 5, 1, 6] = out821 := by decide +kernel

def out822 : List Schedule := [[[[4], [2, 7], [5], [3], [0, 1], [6]], [[4, 7], [2], [5], [3], [1], [0, 6]], [[7], [4], [2, 5], [3], [1, 6], [0]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]], [[[4], [2, 7], [5], [3], [0, 1], [6]], [[4], [7], [2, 5], [3], [1], [0, 6]], [[4, 7], [5], [2], [3], [1, 6], [0]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]], [[[4], [2, 7], [5], [3], [0], [1, 6]], [[4, 7], [2], [5], [3], [0, 6], [1]], [[7], [4], [2, 5], [3], [6], [0, 1]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]], [[[4], [2, 7], [5], [3], [0], [1, 6]], [[4], [7], [2, 5], [3], [0, 6], [1]], [[4], [7], [5], [2, 3, 6], [0], [1]], [[4, 7], [5], [6], [3], [2], [0, 1]], [[7], [4, 5, 6], [3], [2], [1], [0]]], [[[4], [2, 7], [5], [3], [0], [1, 6]], [[4], [7], [2, 5], [3], [0, 6], [1]], [[4, 7], [5], [2], [3], [6], [0, 1]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]], [[[4], [2, 7], [5], [3], [0], [1, 6]], [[4], [7], [2, 5], [3], [0, 6], [1]], [[4, 7], [5], [2, 3, 6], [0, 1]], [[7], [4, 5, 6], [3], [2], [1], [0]]]]

theorem checked822 : fastSearch 3 9 [4, 2, 7, 5, 3, 0, 1, 6] = out822 := by decide +kernel

def out823 : List Schedule := []

theorem checked823 : fastSearch 3 9 [4, 2, 0, 3, 5, 7, 6, 1] = out823 := by decide +kernel

def out824 : List Schedule := []

theorem checked824 : fastSearch 3 9 [4, 2, 5, 3, 0, 7, 6, 1] = out824 := by decide +kernel

def out825 : List Schedule := []

theorem checked825 : fastSearch 3 9 [2, 4, 0, 3, 7, 5, 6, 1] = out825 := by decide +kernel

def out826 : List Schedule := []

theorem checked826 : fastSearch 3 9 [4, 2, 3, 0, 7, 5, 6, 1] = out826 := by decide +kernel

def out827 : List Schedule := []

theorem checked827 : fastSearch 3 9 [4, 2, 0, 7, 5, 3, 6, 1] = out827 := by decide +kernel

def out828 : List Schedule := [[[[2, 4], [7], [5], [3], [0, 6], [1]], [[4], [2, 7], [5], [3], [6], [0, 1]], [[4, 7], [2, 5], [3], [6], [1], [0]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]]]

theorem checked828 : fastSearch 3 9 [2, 4, 7, 5, 3, 0, 6, 1] = out828 := by decide +kernel

def out829 : List Schedule := []

theorem checked829 : fastSearch 3 9 [4, 2, 7, 5, 3, 0, 6, 1] = out829 := by decide +kernel

theorem next830 : fastNext 3 [2, 4, 0, 3, 5, 7, 1, 6] = [[[2], [4], [0, 3, 5], [7], [1], [6]], [[2, 4], [0], [3], [5, 7], [1], [6]], [[2, 4], [0, 3, 5, 7], [1], [6]], [[2, 4], [0], [3], [5], [7], [1, 6]], [[2, 4], [0, 3, 5], [7], [1, 6]], [[2], [4], [0], [3], [5, 7], [1, 6]], [[2, 4], [0, 3], [5, 7], [1, 6]], [[2, 4], [0], [3, 5, 7], [1, 6]], [[2], [4], [0, 3, 5, 7], [1, 6]], [[2, 4], [0, 3, 5, 7], [1, 6]]] := by decide +kernel

theorem next831 : fastNext 3 [2, 0, 4, 3, 5, 1, 7, 6] = [[[2], [0, 4], [3], [5], [1, 7], [6]]] := by decide +kernel

def out832 : List Schedule := [[[[4], [0, 2], [3], [5, 7], [1], [6]], [[4], [2], [0, 3, 7], [5], [1], [6]], [[4], [2, 7], [3], [0, 5], [1], [6]], [[4], [7], [2], [3, 5], [0, 1, 6]], [[4, 7], [2, 5], [3], [6], [1], [0]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]]]

theorem checked832 : fastSearch 3 10 [4, 0, 2, 3, 5, 7, 1, 6] = out832 := by decide +kernel

def out833 : List Schedule := []

theorem checked833 : fastSearch 3 10 [4, 0, 5, 3, 2, 7, 1, 6] = out833 := by decide +kernel

theorem next834 : fastNext 3 [0, 4, 2, 3, 5, 1, 7, 6] = [[[0], [4], [2, 3, 5], [1], [7], [6]], [[0, 4], [2], [3], [5], [1, 7], [6]], [[0, 4], [2, 3, 5], [1, 7], [6]]] := by decide +kernel

def out835 : List Schedule := [[[[2, 4], [7], [3], [0], [1, 5], [6]], [[4], [2, 7], [3], [0, 5], [1], [6]], [[4], [7], [2], [3, 5], [0, 1, 6]], [[4, 7], [2, 5], [3], [6], [1], [0]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]]]

theorem checked835 : fastSearch 3 9 [2, 4, 7, 3, 0, 1, 5, 6] = out835 := by decide +kernel

def out836 : List Schedule := [[[[4], [2, 7], [3], [0, 5], [1], [6]], [[4], [7], [2], [3, 5], [0, 1, 6]], [[4, 7], [2, 5], [3], [6], [1], [0]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]]]

theorem checked836 : fastSearch 3 9 [4, 2, 7, 3, 0, 5, 1, 6] = out836 := by decide +kernel

def out837 : List Schedule := []

theorem checked837 : fastSearch 3 9 [4, 2, 0, 3, 7, 1, 6, 5] = out837 := by decide +kernel

def out838 : List Schedule := []

theorem checked838 : fastSearch 3 9 [4, 2, 7, 3, 0, 1, 6, 5] = out838 := by decide +kernel

def out839 : List Schedule := []

theorem checked839 : fastSearch 3 9 [2, 4, 0, 3, 7, 6, 5, 1] = out839 := by decide +kernel

end MarkedDeterminantCoverage3
