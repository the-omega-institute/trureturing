/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction51
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction51.checked1020
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1020 : List Schedule := []

theorem checked1020 : fastSearch 7 9 [5, 0, 6, 2, 4, 3, 1, 7] = out1020 := by decide +kernel

def out1021 : List Schedule := []

theorem checked1021 : fastSearch 7 9 [5, 0, 6, 2, 3, 1, 7, 4] = out1021 := by decide +kernel

def out1022 : List Schedule := []

theorem checked1022 : fastSearch 7 9 [5, 0, 6, 2, 1, 7, 4, 3] = out1022 := by decide +kernel

def out1023 : List Schedule := []

theorem checked1023 : fastSearch 7 9 [5, 0, 2, 6, 7, 4, 3, 1] = out1023 := by decide +kernel

def out1024 : List Schedule := []

theorem checked1024 : fastSearch 7 9 [0, 5, 6, 2, 7, 4, 3, 1] = out1024 := by decide +kernel

def out1025 : List Schedule := []

theorem checked1025 : fastSearch 7 9 [5, 0, 6, 2, 7, 4, 3, 1] = out1025 := by decide +kernel

theorem next1026 : fastNext 7 [0, 5, 2, 6, 1, 3, 4, 7] = [[[0, 5], [2, 6], [1], [3], [4], [7]], [[0, 5], [2], [6], [1, 3], [4], [7]], [[0], [5], [2, 6], [1, 3], [4], [7]], [[0, 5], [2], [6], [1], [3, 4], [7]], [[0], [5], [2, 6], [1], [3, 4], [7]], [[0], [5], [2], [6], [1, 3, 4], [7]], [[0, 5], [2, 6], [1, 3, 4], [7]], [[0, 5], [2, 6], [1, 3], [4, 7]], [[0, 5], [2, 6], [1], [3, 4, 7]], [[0, 5], [2], [6], [1, 3, 4, 7]], [[0], [5], [2, 6], [1, 3, 4, 7]], [[0, 5], [2, 6], [1, 3, 4, 7]]] := by decide +kernel

def out1027 : List Schedule := []

theorem checked1027 : fastSearch 7 10 [0, 5, 2, 1, 6, 4, 3, 7] = out1027 := by decide +kernel

def out1028 : List Schedule := []

theorem checked1028 : fastSearch 7 10 [0, 2, 5, 6, 1, 4, 3, 7] = out1028 := by decide +kernel

def out1029 : List Schedule := []

theorem checked1029 : fastSearch 7 10 [5, 2, 0, 6, 1, 4, 3, 7] = out1029 := by decide +kernel

def out1030 : List Schedule := []

theorem checked1030 : fastSearch 7 10 [5, 2, 0, 1, 6, 3, 7, 4] = out1030 := by decide +kernel

def out1031 : List Schedule := []

theorem checked1031 : fastSearch 7 10 [5, 2, 0, 1, 6, 7, 4, 3] = out1031 := by decide +kernel

def out1032 : List Schedule := []

theorem checked1032 : fastSearch 7 10 [2, 0, 5, 6, 1, 7, 4, 3] = out1032 := by decide +kernel

def out1033 : List Schedule := []

theorem checked1033 : fastSearch 7 10 [0, 5, 2, 6, 1, 7, 4, 3] = out1033 := by decide +kernel

def out1034 : List Schedule := []

theorem checked1034 : fastSearch 7 10 [5, 2, 0, 6, 1, 7, 4, 3] = out1034 := by decide +kernel

theorem next1035 : fastNext 7 [0, 2, 5, 1, 6, 3, 4, 7] = [[[0, 2, 5], [1], [6], [3], [4], [7]], [[0, 2], [5], [1, 6], [3], [4], [7]], [[0], [2, 5], [1, 6], [3], [4], [7]], [[0, 2], [5], [1], [6], [3, 4], [7]], [[0], [2, 5], [1], [6], [3, 4], [7]], [[0], [2], [5], [1, 6], [3, 4], [7]], [[0, 2, 5], [1, 6], [3, 4], [7]], [[0, 2, 5], [1], [6], [3], [4, 7]], [[0, 2, 5], [1], [6], [3, 4, 7]], [[0, 2], [5], [1, 6], [3, 4, 7]], [[0], [2, 5], [1, 6], [3, 4, 7]], [[0, 2, 5], [1, 6], [3, 4, 7]]] := by decide +kernel

def out1036 : List Schedule := []

theorem checked1036 : fastSearch 7 11 [2, 0, 5, 1, 6, 3, 7, 4] = out1036 := by decide +kernel

theorem next1037 : fastNext 7 [0, 2, 1, 5, 3, 6, 4, 7] = [[[0, 2], [1, 5], [3], [6], [4], [7]], [[0, 2], [1], [5], [3, 6], [4], [7]], [[0], [2], [1, 5], [3, 6], [4], [7]], [[0, 2], [1, 5], [3, 6], [4, 7]]] := by decide +kernel

def out1038 : List Schedule := []

theorem checked1038 : fastSearch 7 12 [2, 0, 5, 3, 1, 6, 4, 7] = out1038 := by decide +kernel

def out1039 : List Schedule := []

theorem checked1039 : fastSearch 7 12 [0, 2, 5, 3, 1, 4, 7, 6] = out1039 := by decide +kernel

end MarkedDeterminantCoverage7
