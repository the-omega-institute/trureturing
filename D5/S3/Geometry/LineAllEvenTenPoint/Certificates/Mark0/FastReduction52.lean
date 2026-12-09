/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction52
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction52.checked1040
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1040 : List Schedule := []

theorem checked1040 : fastSearch 0 11 [2, 0, 1, 4, 6, 7, 5, 3] = out1040 := by decide +kernel

def out1041 : List Schedule := []

theorem checked1041 : fastSearch 0 11 [0, 2, 6, 4, 1, 7, 5, 3] = out1041 := by decide +kernel

def out1042 : List Schedule := []

theorem checked1042 : fastSearch 0 11 [2, 0, 6, 4, 1, 7, 5, 3] = out1042 := by decide +kernel

theorem next1043 : fastNext 0 [0, 2, 1, 4, 6, 3, 5, 7] = [[[0], [2], [1, 4, 6], [3], [5], [7]], [[0, 2], [1, 4, 6], [3], [5], [7]], [[0], [2], [1, 4], [6], [3, 5], [7]], [[0], [2], [1], [4, 6], [3, 5], [7]], [[0], [2], [1, 4], [6], [3], [5, 7]], [[0], [2], [1], [4, 6], [3], [5, 7]], [[0], [2], [1], [4], [6], [3, 5, 7]], [[0, 2], [1], [4], [6], [3, 5, 7]], [[0], [2], [1, 4, 6], [3, 5, 7]], [[0, 2], [1, 4, 6], [3, 5, 7]]] := by decide +kernel

def out1044 : List Schedule := []

theorem checked1044 : fastSearch 0 10 [0, 4, 6, 1, 3, 2, 5, 7] = out1044 := by decide +kernel

def out1045 : List Schedule := []

theorem checked1045 : fastSearch 0 9 [0, 6, 4, 2, 1, 5, 3, 7] = out1045 := by decide +kernel

def out1046 : List Schedule := []

theorem checked1046 : fastSearch 0 9 [0, 6, 4, 1, 5, 2, 3, 7] = out1046 := by decide +kernel

def out1047 : List Schedule := []

theorem checked1047 : fastSearch 0 9 [6, 4, 0, 5, 2, 1, 3, 7] = out1047 := by decide +kernel

def out1048 : List Schedule := []

theorem checked1048 : fastSearch 0 9 [0, 6, 4, 1, 2, 5, 7, 3] = out1048 := by decide +kernel

def out1049 : List Schedule := []

theorem checked1049 : fastSearch 0 9 [0, 4, 6, 2, 1, 5, 7, 3] = out1049 := by decide +kernel

def out1050 : List Schedule := []

theorem checked1050 : fastSearch 0 9 [6, 4, 0, 2, 1, 5, 7, 3] = out1050 := by decide +kernel

def out1051 : List Schedule := []

theorem checked1051 : fastSearch 0 9 [0, 4, 6, 1, 5, 2, 7, 3] = out1051 := by decide +kernel

def out1052 : List Schedule := []

theorem checked1052 : fastSearch 0 9 [6, 4, 0, 1, 5, 2, 7, 3] = out1052 := by decide +kernel

def out1053 : List Schedule := []

theorem checked1053 : fastSearch 0 9 [0, 6, 4, 5, 2, 1, 7, 3] = out1053 := by decide +kernel

def out1054 : List Schedule := []

theorem checked1054 : fastSearch 0 9 [6, 4, 0, 5, 2, 1, 7, 3] = out1054 := by decide +kernel

theorem next1055 : fastNext 0 [0, 4, 6, 1, 2, 5, 3, 7] = [[[0], [4, 6], [1, 2], [5], [3], [7]], [[0], [4, 6], [1], [2, 5], [3], [7]], [[0], [4], [6], [1, 2, 5], [3], [7]], [[0, 4], [6], [1, 2, 5], [3], [7]], [[0, 4, 6], [1, 2, 5], [3], [7]], [[0], [4, 6], [1], [2], [5], [3, 7]], [[0], [4], [6], [1, 2], [5], [3, 7]], [[0, 4, 6], [1, 2], [5], [3, 7]], [[0], [4], [6], [1], [2, 5], [3, 7]], [[0, 4, 6], [1], [2, 5], [3, 7]], [[0], [4, 6], [1, 2, 5], [3, 7]], [[0, 4, 6], [1, 2, 5], [3, 7]]] := by decide +kernel

def out1056 : List Schedule := []

theorem checked1056 : fastSearch 0 10 [0, 4, 1, 6, 5, 3, 2, 7] = out1056 := by decide +kernel

def out1057 : List Schedule := []

theorem checked1057 : fastSearch 0 10 [4, 0, 1, 6, 5, 3, 2, 7] = out1057 := by decide +kernel

def out1058 : List Schedule := []

theorem checked1058 : fastSearch 0 9 [0, 6, 4, 2, 1, 3, 7, 5] = out1058 := by decide +kernel

def out1059 : List Schedule := []

theorem checked1059 : fastSearch 0 9 [0, 6, 4, 1, 3, 2, 7, 5] = out1059 := by decide +kernel

end MarkedDeterminantCoverage0
