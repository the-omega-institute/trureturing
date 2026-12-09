/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction51
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction51.next1020
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next1020 : fastNext 0 [0, 4, 2, 1, 3, 6, 5, 7] = [[[0], [4], [2], [1, 3, 6], [5], [7]], [[0, 4], [2], [1, 3, 6], [5], [7]], [[0], [4], [2], [1, 3], [6], [5, 7]], [[0], [4], [2], [1], [3, 6], [5, 7]]] := by decide +kernel

def out1021 : List Schedule := []

theorem checked1021 : fastSearch 0 11 [0, 2, 6, 4, 1, 3, 5, 7] = out1021 := by decide +kernel

def out1022 : List Schedule := []

theorem checked1022 : fastSearch 0 11 [2, 0, 6, 4, 1, 3, 5, 7] = out1022 := by decide +kernel

def out1023 : List Schedule := []

theorem checked1023 : fastSearch 0 10 [0, 2, 4, 6, 1, 5, 7, 3] = out1023 := by decide +kernel

def out1024 : List Schedule := []

theorem checked1024 : fastSearch 0 10 [4, 2, 0, 6, 1, 5, 7, 3] = out1024 := by decide +kernel

theorem next1025 : fastNext 0 [0, 2, 4, 1, 6, 5, 3, 7] = [[[0], [2, 4], [1, 6], [5], [3], [7]], [[0], [2, 4], [1], [6], [5], [3, 7]], [[0], [2], [4], [1, 6], [5], [3, 7]], [[0, 2, 4], [1, 6], [5], [3, 7]]] := by decide +kernel

def out1026 : List Schedule := []

theorem checked1026 : fastSearch 0 11 [0, 2, 1, 6, 4, 5, 3, 7] = out1026 := by decide +kernel

def out1027 : List Schedule := []

theorem checked1027 : fastSearch 0 9 [0, 6, 2, 4, 1, 7, 3, 5] = out1027 := by decide +kernel

def out1028 : List Schedule := []

theorem checked1028 : fastSearch 0 9 [0, 2, 6, 7, 4, 1, 3, 5] = out1028 := by decide +kernel

def out1029 : List Schedule := []

theorem checked1029 : fastSearch 0 9 [2, 0, 6, 7, 4, 1, 3, 5] = out1029 := by decide +kernel

def out1030 : List Schedule := []

theorem checked1030 : fastSearch 0 9 [6, 2, 0, 7, 4, 1, 3, 5] = out1030 := by decide +kernel

def out1031 : List Schedule := []

theorem checked1031 : fastSearch 0 9 [0, 6, 2, 1, 4, 7, 5, 3] = out1031 := by decide +kernel

def out1032 : List Schedule := []

theorem checked1032 : fastSearch 0 9 [6, 2, 0, 4, 1, 7, 5, 3] = out1032 := by decide +kernel

def out1033 : List Schedule := []

theorem checked1033 : fastSearch 0 9 [0, 2, 6, 1, 7, 4, 5, 3] = out1033 := by decide +kernel

def out1034 : List Schedule := []

theorem checked1034 : fastSearch 0 9 [6, 2, 0, 1, 7, 4, 5, 3] = out1034 := by decide +kernel

def out1035 : List Schedule := []

theorem checked1035 : fastSearch 0 9 [0, 6, 2, 7, 4, 1, 5, 3] = out1035 := by decide +kernel

def out1036 : List Schedule := []

theorem checked1036 : fastSearch 0 9 [6, 2, 0, 7, 4, 1, 5, 3] = out1036 := by decide +kernel

theorem next1037 : fastNext 0 [0, 2, 6, 1, 4, 7, 3, 5] = [[[0], [2, 6], [1, 4], [7], [3], [5]], [[0], [2, 6], [1], [4, 7], [3], [5]], [[0], [2], [6], [1, 4, 7], [3], [5]], [[0, 2], [6], [1, 4, 7], [3], [5]], [[0, 2, 6], [1, 4, 7], [3], [5]], [[0], [2, 6], [1], [4], [7], [3, 5]], [[0], [2], [6], [1, 4], [7], [3, 5]], [[0, 2, 6], [1, 4], [7], [3, 5]], [[0], [2], [6], [1], [4, 7], [3, 5]], [[0, 2, 6], [1], [4, 7], [3, 5]], [[0], [2, 6], [1, 4, 7], [3, 5]], [[0, 2, 6], [1, 4, 7], [3, 5]]] := by decide +kernel

theorem next1038 : fastNext 0 [0, 2, 1, 6, 4, 3, 7, 5] = [[[0], [2], [1, 6], [4], [3, 7], [5]]] := by decide +kernel

def out1039 : List Schedule := []

theorem checked1039 : fastSearch 0 11 [0, 2, 1, 4, 6, 7, 5, 3] = out1039 := by decide +kernel

end MarkedDeterminantCoverage0
