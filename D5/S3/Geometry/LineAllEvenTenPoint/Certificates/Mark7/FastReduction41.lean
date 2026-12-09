/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction41
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction41.checked820
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out820 : List Schedule := []

theorem checked820 : fastSearch 7 11 [2, 1, 6, 5, 3, 0, 7, 4] = out820 := by decide +kernel

theorem next821 : fastNext 7 [1, 2, 0, 3, 5, 6, 4, 7] = [[[1, 2], [0, 3], [5], [6], [4], [7]], [[1, 2], [0], [3, 5], [6], [4], [7]], [[1], [2], [0, 3, 5], [6], [4], [7]], [[1, 2], [0], [3], [5, 6], [4], [7]], [[1], [2], [0, 3], [5, 6], [4], [7]], [[1], [2], [0], [3, 5, 6], [4], [7]], [[1], [2], [0, 3, 5], [6], [4, 7]], [[1, 2], [0, 3], [5, 6], [4, 7]], [[1], [2], [0], [3, 5, 6], [4, 7]], [[1], [2], [0, 3, 5, 6], [4, 7]], [[1, 2], [0, 3, 5, 6], [4, 7]]] := by decide +kernel

def out822 : List Schedule := []

theorem checked822 : fastSearch 7 11 [1, 3, 0, 2, 6, 5, 4, 7] = out822 := by decide +kernel

def out823 : List Schedule := []

theorem checked823 : fastSearch 7 11 [1, 0, 3, 6, 5, 2, 4, 7] = out823 := by decide +kernel

def out824 : List Schedule := []

theorem checked824 : fastSearch 7 11 [1, 0, 3, 6, 5, 2, 7, 4] = out824 := by decide +kernel

theorem next825 : fastNext 7 [1, 0, 3, 2, 5, 6, 4, 7] = [[[1], [0, 3], [2, 5], [6], [4], [7]], [[1], [0, 3], [2], [5, 6], [4], [7]], [[1], [0], [3], [2, 5, 6], [4], [7]], [[1], [0], [3], [2, 5, 6], [4, 7]]] := by decide +kernel

def out826 : List Schedule := []

theorem checked826 : fastSearch 7 11 [1, 5, 2, 0, 3, 6, 4, 7] = out826 := by decide +kernel

def out827 : List Schedule := []

theorem checked827 : fastSearch 7 10 [2, 1, 0, 6, 5, 3, 4, 7] = out827 := by decide +kernel

def out828 : List Schedule := []

theorem checked828 : fastSearch 7 10 [1, 2, 6, 5, 0, 3, 4, 7] = out828 := by decide +kernel

def out829 : List Schedule := []

theorem checked829 : fastSearch 7 10 [1, 2, 0, 6, 5, 4, 3, 7] = out829 := by decide +kernel

def out830 : List Schedule := []

theorem checked830 : fastSearch 7 10 [2, 1, 6, 5, 0, 4, 3, 7] = out830 := by decide +kernel

def out831 : List Schedule := []

theorem checked831 : fastSearch 7 10 [1, 2, 6, 5, 0, 3, 7, 4] = out831 := by decide +kernel

def out832 : List Schedule := []

theorem checked832 : fastSearch 7 10 [2, 1, 5, 0, 6, 7, 4, 3] = out832 := by decide +kernel

def out833 : List Schedule := []

theorem checked833 : fastSearch 7 10 [2, 1, 0, 6, 5, 7, 4, 3] = out833 := by decide +kernel

def out834 : List Schedule := []

theorem checked834 : fastSearch 7 10 [1, 2, 6, 5, 0, 7, 4, 3] = out834 := by decide +kernel

def out835 : List Schedule := []

theorem checked835 : fastSearch 7 10 [2, 1, 6, 5, 0, 7, 4, 3] = out835 := by decide +kernel

theorem next836 : fastNext 7 [1, 2, 0, 5, 6, 3, 4, 7] = [[[1, 2], [0, 5], [6], [3], [4], [7]], [[1, 2], [0], [5, 6], [3], [4], [7]], [[1], [2], [0, 5, 6], [3], [4], [7]], [[1, 2], [0], [5], [6], [3, 4], [7]], [[1], [2], [0, 5], [6], [3, 4], [7]], [[1], [2], [0], [5, 6], [3, 4], [7]], [[1, 2], [0, 5, 6], [3, 4], [7]], [[1], [2], [0, 5, 6], [3], [4, 7]], [[1, 2], [0, 5], [6], [3, 4, 7]], [[1, 2], [0], [5, 6], [3, 4, 7]], [[1], [2], [0, 5, 6], [3, 4, 7]], [[1, 2], [0, 5, 6], [3, 4, 7]]] := by decide +kernel

def out837 : List Schedule := []

theorem checked837 : fastSearch 7 9 [5, 1, 6, 0, 2, 3, 4, 7] = out837 := by decide +kernel

def out838 : List Schedule := []

theorem checked838 : fastSearch 7 9 [5, 1, 0, 6, 3, 2, 4, 7] = out838 := by decide +kernel

def out839 : List Schedule := []

theorem checked839 : fastSearch 7 9 [1, 5, 6, 0, 3, 2, 4, 7] = out839 := by decide +kernel

end MarkedDeterminantCoverage7
