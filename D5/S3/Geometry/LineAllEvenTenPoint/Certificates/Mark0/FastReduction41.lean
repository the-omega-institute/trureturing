/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction41
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction41.checked820
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out820 : List Schedule := []

theorem checked820 : fastSearch 0 9 [2, 0, 6, 1, 7, 5, 4, 3] = out820 := by decide +kernel

def out821 : List Schedule := []

theorem checked821 : fastSearch 0 9 [6, 2, 0, 1, 7, 5, 4, 3] = out821 := by decide +kernel

def out822 : List Schedule := []

theorem checked822 : fastSearch 0 9 [0, 6, 2, 7, 1, 5, 4, 3] = out822 := by decide +kernel

def out823 : List Schedule := []

theorem checked823 : fastSearch 0 9 [6, 2, 0, 7, 1, 5, 4, 3] = out823 := by decide +kernel

theorem next824 : fastNext 0 [0, 2, 6, 1, 7, 3, 4, 5] = [[[0], [2, 6], [1, 7], [3], [4], [5]], [[0], [2, 6], [1], [7], [3, 4], [5]], [[0], [2], [6], [1, 7], [3, 4], [5]], [[0, 2, 6], [1, 7], [3, 4], [5]], [[0], [2, 6], [1], [7], [3], [4, 5]], [[0], [2], [6], [1, 7], [3], [4, 5]], [[0, 2, 6], [1, 7], [3], [4, 5]], [[0], [2], [6], [1], [7], [3, 4, 5]], [[0, 2], [6], [1], [7], [3, 4, 5]], [[0, 2, 6], [1], [7], [3, 4, 5]], [[0], [2, 6], [1, 7], [3, 4, 5]], [[0, 2, 6], [1, 7], [3, 4, 5]]] := by decide +kernel

def out825 : List Schedule := []

theorem checked825 : fastSearch 0 10 [0, 2, 6, 1, 3, 7, 5, 4] = out825 := by decide +kernel

def out826 : List Schedule := []

theorem checked826 : fastSearch 0 10 [0, 2, 1, 6, 7, 3, 5, 4] = out826 := by decide +kernel

def out827 : List Schedule := []

theorem checked827 : fastSearch 0 10 [2, 0, 6, 1, 7, 3, 5, 4] = out827 := by decide +kernel

theorem next828 : fastNext 0 [0, 2, 1, 6, 3, 7, 4, 5] = [[[0], [2], [1, 6], [3, 7], [4], [5]], [[0], [2], [1, 6], [3], [7], [4, 5]], [[0], [2], [1], [6], [3, 7], [4, 5]], [[0, 2], [1, 6], [3, 7], [4, 5]]] := by decide +kernel

theorem next829 : fastNext 0 [0, 2, 1, 3, 6, 4, 7, 5] = [[[0], [2], [1, 3, 6], [4], [7], [5]], [[0, 2], [1, 3, 6], [4], [7], [5]], [[0], [2], [1, 3], [6], [4, 7], [5]], [[0], [2], [1], [3, 6], [4, 7], [5]]] := by decide +kernel

def out830 : List Schedule := []

theorem checked830 : fastSearch 0 12 [2, 0, 3, 1, 6, 4, 7, 5] = out830 := by decide +kernel

def out831 : List Schedule := []

theorem checked831 : fastSearch 0 12 [2, 0, 6, 4, 3, 1, 7, 5] = out831 := by decide +kernel

theorem next832 : fastNext 0 [0, 2, 1, 3, 4, 6, 5, 7] = [[[0], [2], [1, 3, 4], [6], [5], [7]], [[0, 2], [1, 3, 4], [6], [5], [7]], [[0], [2], [1, 3], [4, 6], [5], [7]], [[0], [2], [1], [3, 4, 6], [5], [7]], [[0, 2], [1], [3, 4, 6], [5], [7]], [[0, 2], [1, 3, 4, 6], [5], [7]], [[0], [2], [1, 3], [4], [6], [5, 7]], [[0], [2], [1], [3, 4], [6], [5, 7]], [[0], [2], [1], [3], [4, 6], [5, 7]], [[0, 2], [1, 3], [4, 6], [5, 7]], [[0, 2], [1, 3, 4, 6], [5, 7]]] := by decide +kernel

def out833 : List Schedule := []

theorem checked833 : fastSearch 0 10 [0, 4, 3, 6, 1, 2, 5, 7] = out833 := by decide +kernel

def out834 : List Schedule := []

theorem checked834 : fastSearch 0 10 [0, 4, 3, 1, 6, 5, 2, 7] = out834 := by decide +kernel

def out835 : List Schedule := []

theorem checked835 : fastSearch 0 9 [0, 6, 4, 3, 1, 5, 2, 7] = out835 := by decide +kernel

def out836 : List Schedule := []

theorem checked836 : fastSearch 0 9 [0, 4, 3, 6, 5, 1, 2, 7] = out836 := by decide +kernel

def out837 : List Schedule := []

theorem checked837 : fastSearch 0 9 [0, 3, 6, 4, 5, 1, 2, 7] = out837 := by decide +kernel

def out838 : List Schedule := []

theorem checked838 : fastSearch 0 9 [6, 4, 3, 0, 5, 1, 2, 7] = out838 := by decide +kernel

def out839 : List Schedule := []

theorem checked839 : fastSearch 0 9 [0, 4, 3, 6, 1, 5, 7, 2] = out839 := by decide +kernel

end MarkedDeterminantCoverage0
