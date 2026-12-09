/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction54
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction54.checked1080
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1080 : List Schedule := []

theorem checked1080 : fastSearch 0 10 [0, 4, 1, 6, 2, 5, 7, 3] = out1080 := by decide +kernel

theorem next1081 : fastNext 0 [0, 4, 1, 2, 6, 5, 3, 7] = [[[0], [4], [1, 2, 6], [5], [3], [7]], [[0, 4], [1, 2, 6], [5], [3], [7]], [[0], [4], [1, 2], [6], [5], [3, 7]], [[0], [4], [1], [2, 6], [5], [3, 7]]] := by decide +kernel

def out1082 : List Schedule := []

theorem checked1082 : fastSearch 0 10 [0, 6, 4, 1, 2, 5, 3, 7] = out1082 := by decide +kernel

def out1083 : List Schedule := []

theorem checked1083 : fastSearch 0 10 [0, 4, 1, 6, 5, 2, 3, 7] = out1083 := by decide +kernel

def out1084 : List Schedule := []

theorem checked1084 : fastSearch 0 10 [0, 1, 6, 4, 5, 2, 3, 7] = out1084 := by decide +kernel

def out1085 : List Schedule := []

theorem checked1085 : fastSearch 0 10 [6, 4, 1, 0, 5, 2, 3, 7] = out1085 := by decide +kernel

def out1086 : List Schedule := []

theorem checked1086 : fastSearch 0 10 [0, 1, 6, 4, 2, 5, 7, 3] = out1086 := by decide +kernel

def out1087 : List Schedule := []

theorem checked1087 : fastSearch 0 10 [6, 4, 1, 0, 2, 5, 7, 3] = out1087 := by decide +kernel

def out1088 : List Schedule := []

theorem checked1088 : fastSearch 0 10 [0, 1, 4, 6, 5, 2, 7, 3] = out1088 := by decide +kernel

def out1089 : List Schedule := []

theorem checked1089 : fastSearch 0 10 [4, 1, 0, 6, 5, 2, 7, 3] = out1089 := by decide +kernel

def out1090 : List Schedule := []

theorem checked1090 : fastSearch 0 10 [1, 0, 6, 4, 5, 2, 7, 3] = out1090 := by decide +kernel

def out1091 : List Schedule := []

theorem checked1091 : fastSearch 0 10 [0, 6, 4, 1, 5, 2, 7, 3] = out1091 := by decide +kernel

def out1092 : List Schedule := []

theorem checked1092 : fastSearch 0 10 [6, 4, 1, 0, 5, 2, 7, 3] = out1092 := by decide +kernel

theorem next1093 : fastNext 0 [0, 1, 4, 6, 2, 5, 3, 7] = [[[0], [1, 4, 6], [2], [5], [3], [7]], [[0], [1, 4], [6], [2, 5], [3], [7]], [[0], [1], [4, 6], [2, 5], [3], [7]], [[0, 1, 4, 6], [2, 5], [3], [7]], [[0], [1, 4], [6], [2], [5], [3, 7]], [[0], [1], [4, 6], [2], [5], [3, 7]], [[0, 1, 4, 6], [2], [5], [3, 7]], [[0], [1], [4], [6], [2, 5], [3, 7]], [[0, 1, 4], [6], [2, 5], [3, 7]], [[0, 1], [4, 6], [2, 5], [3, 7]], [[0], [1, 4, 6], [2, 5], [3, 7]], [[0, 1, 4, 6], [2, 5], [3, 7]]] := by decide +kernel

def out1094 : List Schedule := []

theorem checked1094 : fastSearch 0 11 [4, 1, 0, 6, 2, 5, 3, 7] = out1094 := by decide +kernel

def out1095 : List Schedule := []

theorem checked1095 : fastSearch 0 10 [0, 4, 6, 2, 1, 3, 7, 5] = out1095 := by decide +kernel

def out1096 : List Schedule := []

theorem checked1096 : fastSearch 0 10 [4, 0, 6, 2, 1, 3, 7, 5] = out1096 := by decide +kernel

def out1097 : List Schedule := []

theorem checked1097 : fastSearch 0 8 [0, 6, 4, 7, 1, 2, 3, 5] = out1097 := by decide +kernel

def out1098 : List Schedule := []

theorem checked1098 : fastSearch 0 8 [0, 6, 4, 1, 7, 3, 2, 5] = out1098 := by decide +kernel

def out1099 : List Schedule := []

theorem checked1099 : fastSearch 0 8 [0, 4, 6, 7, 1, 3, 2, 5] = out1099 := by decide +kernel

end MarkedDeterminantCoverage0
