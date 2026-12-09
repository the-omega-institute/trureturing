/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction52
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction52.checked1040
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1040 : List Schedule := []

theorem checked1040 : fastSearch 7 12 [2, 0, 3, 1, 5, 7, 6, 4] = out1040 := by decide +kernel

def out1041 : List Schedule := []

theorem checked1041 : fastSearch 7 12 [2, 0, 1, 5, 3, 7, 6, 4] = out1041 := by decide +kernel

def out1042 : List Schedule := []

theorem checked1042 : fastSearch 7 12 [0, 2, 5, 3, 1, 7, 6, 4] = out1042 := by decide +kernel

def out1043 : List Schedule := []

theorem checked1043 : fastSearch 7 12 [2, 0, 5, 3, 1, 7, 6, 4] = out1043 := by decide +kernel

theorem next1044 : fastNext 7 [0, 2, 1, 3, 5, 4, 6, 7] = [[[0, 2], [1, 3], [5], [4], [6], [7]], [[0, 2], [1], [3, 5], [4], [6], [7]], [[0], [2], [1, 3, 5], [4], [6], [7]], [[0, 2], [1], [3], [5], [4, 6], [7]], [[0], [2], [1, 3], [5], [4, 6], [7]], [[0], [2], [1], [3, 5], [4, 6], [7]], [[0, 2], [1, 3, 5], [4, 6], [7]], [[0], [2], [1, 3, 5], [4], [6, 7]], [[0, 2], [1, 3], [5], [4, 6, 7]], [[0, 2], [1], [3, 5], [4, 6, 7]], [[0], [2], [1, 3, 5], [4, 6, 7]], [[0, 2], [1, 3, 5], [4, 6, 7]]] := by decide +kernel

def out1045 : List Schedule := []

theorem checked1045 : fastSearch 7 11 [3, 1, 5, 2, 0, 4, 6, 7] = out1045 := by decide +kernel

def out1046 : List Schedule := []

theorem checked1046 : fastSearch 7 11 [3, 1, 0, 5, 2, 6, 4, 7] = out1046 := by decide +kernel

def out1047 : List Schedule := []

theorem checked1047 : fastSearch 7 11 [3, 1, 5, 2, 0, 4, 7, 6] = out1047 := by decide +kernel

theorem next1048 : fastNext 7 [3, 1, 0, 2, 5, 4, 6, 7] = [[[3], [1], [0, 2, 5], [4], [6], [7]], [[3], [1], [0, 2], [5], [4, 6], [7]], [[3], [1], [0], [2, 5], [4, 6], [7]], [[3], [1], [0, 2, 5], [4], [6, 7]], [[3], [1], [0, 2, 5], [4, 6, 7]]] := by decide +kernel

def out1049 : List Schedule := []

theorem checked1049 : fastSearch 7 11 [1, 5, 3, 0, 2, 4, 6, 7] = out1049 := by decide +kernel

def out1050 : List Schedule := []

theorem checked1050 : fastSearch 7 9 [5, 3, 1, 0, 4, 6, 2, 7] = out1050 := by decide +kernel

def out1051 : List Schedule := []

theorem checked1051 : fastSearch 7 9 [1, 5, 3, 4, 0, 6, 2, 7] = out1051 := by decide +kernel

def out1052 : List Schedule := []

theorem checked1052 : fastSearch 7 9 [1, 3, 5, 6, 4, 0, 2, 7] = out1052 := by decide +kernel

def out1053 : List Schedule := []

theorem checked1053 : fastSearch 7 9 [5, 3, 1, 6, 4, 0, 2, 7] = out1053 := by decide +kernel

def out1054 : List Schedule := []

theorem checked1054 : fastSearch 7 9 [5, 3, 1, 0, 4, 6, 7, 2] = out1054 := by decide +kernel

def out1055 : List Schedule := []

theorem checked1055 : fastSearch 7 9 [1, 3, 5, 6, 4, 0, 7, 2] = out1055 := by decide +kernel

def out1056 : List Schedule := []

theorem checked1056 : fastSearch 7 9 [5, 3, 1, 6, 4, 0, 7, 2] = out1056 := by decide +kernel

theorem next1057 : fastNext 7 [1, 3, 5, 0, 4, 6, 2, 7] = [[[1, 3, 5], [0], [4], [6], [2], [7]], [[1, 3], [5], [0, 4], [6], [2], [7]], [[1], [3, 5], [0, 4], [6], [2], [7]], [[1, 3], [5], [0], [4, 6], [2], [7]], [[1], [3, 5], [0], [4, 6], [2], [7]], [[1], [3], [5], [0, 4, 6], [2], [7]], [[1, 3, 5], [0, 4, 6], [2], [7]], [[1, 3, 5], [0], [4], [6], [2, 7]], [[1], [3], [5], [0, 4, 6], [2, 7]], [[1, 3, 5], [0, 4, 6], [2, 7]]] := by decide +kernel

def out1058 : List Schedule := []

theorem checked1058 : fastSearch 7 10 [3, 1, 5, 0, 4, 7, 6, 2] = out1058 := by decide +kernel

theorem next1059 : fastNext 7 [1, 3, 0, 5, 4, 2, 6, 7] = [[[1, 3], [0, 5], [4], [2], [6], [7]], [[1, 3], [0], [5], [4], [2, 6], [7]], [[1], [3], [0, 5], [4], [2, 6], [7]], [[1, 3], [0, 5], [4], [2, 6, 7]]] := by decide +kernel

end MarkedDeterminantCoverage7
