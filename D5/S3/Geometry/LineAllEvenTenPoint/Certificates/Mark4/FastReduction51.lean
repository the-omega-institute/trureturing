/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction51
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction51.checked1020
   digest: Kernel-checked exact fast sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1020 : List Schedule := [[[[1, 5], [2], [0], [4], [3, 7], [6]], [[5], [1], [2], [0, 4, 7], [3], [6]], [[5], [1], [2, 7], [4], [0], [3, 6]], [[5], [1, 7], [2], [4], [0, 6], [3]], [[5], [7], [1, 2, 4, 6], [0, 3]], [[5, 7], [6], [4], [2], [1, 3], [0]], [[7], [5, 6], [4], [2, 3], [1], [0]]]]

theorem checked1020 : fastSearch 4 12 [1, 5, 2, 0, 4, 3, 7, 6] = out1020 := by decide +kernel

def out1021 : List Schedule := [[[[2], [1], [5], [0, 4, 7], [3], [6]], [[2], [1, 5, 7], [4], [0], [3], [6]], [[2], [7], [5], [1, 4], [0, 3, 6]], [[2, 7], [5], [4], [1, 6], [3], [0]], [[7], [2, 5], [4], [6], [1, 3], [0]], [[7], [5], [2, 4, 6], [3], [1], [0]], [[7], [5, 6], [4], [2, 3], [1], [0]]], [[[2], [1], [5], [0, 4, 7], [3], [6]], [[2], [1, 5], [7], [4], [0, 3], [6]], [[2], [5], [1, 7], [4], [3], [0, 6]], [[2, 5, 7], [1, 4], [3], [6], [0]], [[7], [5], [2], [4], [1, 3, 6], [0]], [[7], [5], [2, 4, 6], [3], [1], [0]], [[7], [5, 6], [4], [2, 3], [1], [0]]]]

theorem checked1021 : fastSearch 4 11 [2, 1, 5, 0, 4, 7, 3, 6] = out1021 := by decide +kernel

def out1022 : List Schedule := []

theorem checked1022 : fastSearch 4 11 [1, 2, 5, 0, 4, 7, 6, 3] = out1022 := by decide +kernel

def out1023 : List Schedule := []

theorem checked1023 : fastSearch 4 11 [2, 1, 5, 0, 7, 4, 6, 3] = out1023 := by decide +kernel

theorem next1024 : fastNext 4 [1, 2, 0, 5, 4, 7, 3, 6] = [[[1, 2], [0, 5], [4], [7], [3], [6]], [[1, 2], [0], [5], [4], [7], [3, 6]], [[1], [2], [0, 5], [4], [7], [3, 6]], [[1, 2], [0, 5], [4, 7], [3, 6]]] := by decide +kernel

def out1025 : List Schedule := [[[[1], [0, 5, 7], [4], [2], [3], [6]], [[1], [7], [5], [0, 4], [2, 3, 6]], [[1, 7], [5], [4], [0, 6], [3], [2]], [[7], [1, 5], [4], [6], [0, 3], [2]], [[7], [5], [1, 4, 6], [3], [0], [2]], [[7], [5], [6], [4], [1, 3], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[1], [0, 5], [7], [4], [2, 3], [6]], [[1], [5], [0, 7], [4], [3], [2, 6]], [[1, 5, 7], [0, 4], [3], [6], [2]], [[7], [5], [1], [4], [0, 3, 6], [2]], [[7], [5], [1, 4, 6], [3], [0], [2]], [[7], [5], [6], [4], [1, 3], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]]]

theorem checked1025 : fastSearch 4 11 [1, 0, 5, 7, 4, 2, 3, 6] = out1025 := by decide +kernel

def out1026 : List Schedule := [[[[1, 5], [0, 2, 4, 7], [6], [3]], [[5], [1, 7], [4], [2], [0, 6], [3]], [[5, 7], [1], [4], [2, 6], [0], [3]], [[7], [5], [1, 4, 6], [2], [0], [3]], [[7], [5, 6], [4], [1], [2], [0, 3]], [[7], [6], [5], [4], [1, 2, 3], [0]]]]

theorem checked1026 : fastSearch 4 11 [1, 5, 0, 2, 4, 7, 6, 3] = out1026 := by decide +kernel

def out1027 : List Schedule := []

theorem checked1027 : fastSearch 4 11 [1, 5, 0, 7, 4, 2, 6, 3] = out1027 := by decide +kernel

theorem next1028 : fastNext 4 [1, 0, 5, 2, 4, 7, 3, 6] = [[[1], [0], [5], [2, 4, 7], [3], [6]], [[1], [0, 5], [2], [4], [7], [3, 6]], [[1], [0, 5], [2, 4, 7], [3, 6]]] := by decide +kernel

theorem next1029 : fastNext 4 [1, 0, 2, 5, 4, 3, 7, 6] = [[[1], [0, 2, 5], [4], [3], [7], [6]], [[1], [0, 2], [5], [4], [3, 7], [6]], [[1], [0], [2, 5], [4], [3, 7], [6]]] := by decide +kernel

def out1030 : List Schedule := []

theorem checked1030 : fastSearch 4 10 [5, 2, 1, 0, 4, 7, 3, 6] = out1030 := by decide +kernel

def out1031 : List Schedule := []

theorem checked1031 : fastSearch 4 10 [2, 5, 0, 7, 4, 1, 3, 6] = out1031 := by decide +kernel

def out1032 : List Schedule := [[[[5], [2, 7], [4], [1], [0, 3], [6]], [[5, 7], [2], [4], [1], [3], [0, 6]], [[7], [5], [2], [4], [1, 3, 6], [0]], [[7], [5], [2, 4, 6], [3], [1], [0]], [[7], [5, 6], [4], [2, 3], [1], [0]]], [[[5], [2], [7], [4], [1], [0, 3, 6]], [[5], [2, 7], [4], [1, 6], [3], [0]], [[5], [7], [2, 4, 6], [1], [3], [0]], [[5, 7], [6], [4], [2], [1, 3], [0]], [[7], [5, 6], [4], [2, 3], [1], [0]]], [[[5], [2], [7], [4], [1], [0, 3, 6]], [[5], [2, 7], [4], [1, 6], [3], [0]], [[5, 7], [2], [4], [6], [1, 3], [0]], [[7], [5], [2, 4, 6], [3], [1], [0]], [[7], [5, 6], [4], [2, 3], [1], [0]]], [[[5], [2], [7], [4], [1], [0, 3, 6]], [[5], [2, 7], [4], [1, 6], [3], [0]], [[5, 7], [2, 4, 6], [1, 3], [0]], [[7], [5, 6], [4], [2, 3], [1], [0]]]]

theorem checked1032 : fastSearch 4 10 [5, 2, 7, 4, 1, 0, 3, 6] = out1032 := by decide +kernel

def out1033 : List Schedule := []

theorem checked1033 : fastSearch 4 10 [5, 2, 0, 1, 4, 7, 6, 3] = out1033 := by decide +kernel

def out1034 : List Schedule := []

theorem checked1034 : fastSearch 4 10 [2, 5, 1, 0, 4, 7, 6, 3] = out1034 := by decide +kernel

def out1035 : List Schedule := []

theorem checked1035 : fastSearch 4 10 [5, 2, 4, 1, 0, 7, 6, 3] = out1035 := by decide +kernel

def out1036 : List Schedule := []

theorem checked1036 : fastSearch 4 10 [5, 2, 1, 0, 7, 4, 6, 3] = out1036 := by decide +kernel

def out1037 : List Schedule := []

theorem checked1037 : fastSearch 4 10 [2, 5, 7, 4, 1, 0, 6, 3] = out1037 := by decide +kernel

def out1038 : List Schedule := [[[[5], [2, 7], [4], [1], [0, 6], [3]], [[5], [7], [2], [4], [1, 6], [0, 3]], [[5], [7], [2, 4, 6], [1], [3], [0]], [[5, 7], [6], [4], [2], [1, 3], [0]], [[7], [5, 6], [4], [2, 3], [1], [0]]], [[[5], [2, 7], [4], [1], [0, 6], [3]], [[5], [7], [2], [4], [1, 6], [0, 3]], [[5, 7], [2], [4], [6], [1, 3], [0]], [[7], [5], [2, 4, 6], [3], [1], [0]], [[7], [5, 6], [4], [2, 3], [1], [0]]], [[[5], [2, 7], [4], [1], [0, 6], [3]], [[5], [7], [2], [4], [1, 6], [0, 3]], [[5, 7], [2, 4, 6], [1, 3], [0]], [[7], [5, 6], [4], [2, 3], [1], [0]]]]

theorem checked1038 : fastSearch 4 10 [5, 2, 7, 4, 1, 0, 6, 3] = out1038 := by decide +kernel

theorem next1039 : fastNext 4 [2, 5, 0, 1, 4, 7, 3, 6] = [[[2, 5], [0, 1], [4], [7], [3], [6]], [[2], [5], [0], [1, 4, 7], [3], [6]], [[2, 5], [0, 1, 4, 7], [3], [6]], [[2, 5], [0], [1], [4], [7], [3, 6]], [[2], [5], [0, 1], [4], [7], [3, 6]], [[2, 5], [0, 1, 4], [7], [3, 6]], [[2, 5], [0, 1], [4, 7], [3, 6]], [[2, 5], [0], [1, 4, 7], [3, 6]], [[2], [5], [0, 1, 4, 7], [3, 6]], [[2, 5], [0, 1, 4, 7], [3, 6]]] := by decide +kernel

end MarkedDeterminantCoverage4
