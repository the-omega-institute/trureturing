/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction54
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction54.next1080
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next1080 : fastNext 7 [1, 0, 3, 5, 2, 4, 6, 7] = [[[1], [0, 3, 5], [2], [4], [6], [7]], [[1], [0, 3], [5], [2, 4], [6], [7]], [[1], [0], [3, 5], [2, 4], [6], [7]], [[1], [0, 3], [5], [2], [4, 6], [7]], [[1], [0], [3, 5], [2], [4, 6], [7]], [[1], [0], [3], [5], [2, 4, 6], [7]], [[1], [0, 3, 5], [2, 4, 6], [7]], [[1], [0, 3, 5], [2], [4], [6, 7]], [[1], [0, 3, 5], [2], [4, 6, 7]], [[1], [0, 3], [5], [2, 4, 6, 7]], [[1], [0], [3, 5], [2, 4, 6, 7]], [[1], [0, 3, 5], [2, 4, 6, 7]]] := by decide +kernel

def out1081 : List Schedule := []

theorem checked1081 : fastSearch 7 10 [3, 5, 0, 2, 1, 4, 6, 7] = out1081 := by decide +kernel

def out1082 : List Schedule := []

theorem checked1082 : fastSearch 7 10 [3, 5, 0, 1, 4, 2, 6, 7] = out1082 := by decide +kernel

def out1083 : List Schedule := []

theorem checked1083 : fastSearch 7 10 [3, 0, 5, 4, 2, 1, 6, 7] = out1083 := by decide +kernel

def out1084 : List Schedule := []

theorem checked1084 : fastSearch 7 10 [3, 5, 0, 1, 2, 6, 4, 7] = out1084 := by decide +kernel

def out1085 : List Schedule := []

theorem checked1085 : fastSearch 7 10 [3, 0, 5, 1, 6, 4, 2, 7] = out1085 := by decide +kernel

def out1086 : List Schedule := []

theorem checked1086 : fastSearch 7 10 [3, 0, 5, 4, 2, 1, 7, 6] = out1086 := by decide +kernel

def out1087 : List Schedule := []

theorem checked1087 : fastSearch 7 10 [3, 5, 0, 2, 1, 7, 6, 4] = out1087 := by decide +kernel

def out1088 : List Schedule := []

theorem checked1088 : fastSearch 7 10 [3, 5, 0, 1, 7, 6, 4, 2] = out1088 := by decide +kernel

def out1089 : List Schedule := []

theorem checked1089 : fastSearch 7 10 [3, 0, 5, 7, 6, 4, 2, 1] = out1089 := by decide +kernel

def out1090 : List Schedule := []

theorem checked1090 : fastSearch 7 10 [3, 5, 0, 7, 6, 4, 2, 1] = out1090 := by decide +kernel

theorem next1091 : fastNext 7 [3, 0, 5, 1, 2, 4, 6, 7] = [[[3], [0, 5], [1, 2], [4], [6], [7]], [[3], [0, 5], [1], [2, 4], [6], [7]], [[3], [0], [5], [1, 2, 4], [6], [7]], [[3], [0, 5], [1], [2], [4, 6], [7]], [[3], [0], [5], [1, 2], [4, 6], [7]], [[3], [0], [5], [1], [2, 4, 6], [7]], [[3], [0], [5], [1, 2, 4], [6, 7]], [[3], [0, 5], [1, 2], [4, 6, 7]], [[3], [0, 5], [1], [2, 4, 6, 7]], [[3], [0], [5], [1, 2, 4, 6, 7]], [[3], [0, 5], [1, 2, 4, 6, 7]]] := by decide +kernel

def out1092 : List Schedule := []

theorem checked1092 : fastSearch 7 10 [3, 5, 1, 0, 4, 2, 6, 7] = out1092 := by decide +kernel

def out1093 : List Schedule := []

theorem checked1093 : fastSearch 7 10 [3, 0, 5, 1, 4, 6, 2, 7] = out1093 := by decide +kernel

def out1094 : List Schedule := []

theorem checked1094 : fastSearch 7 10 [3, 5, 1, 0, 4, 2, 7, 6] = out1094 := by decide +kernel

def out1095 : List Schedule := []

theorem checked1095 : fastSearch 7 10 [3, 5, 1, 0, 4, 7, 6, 2] = out1095 := by decide +kernel

theorem next1096 : fastNext 7 [3, 0, 1, 5, 4, 2, 6, 7] = [[[3], [0, 1, 5], [4], [2], [6], [7]], [[3], [0, 1], [5], [4], [2, 6], [7]], [[3], [0], [1, 5], [4], [2, 6], [7]], [[3], [0, 1, 5], [4], [2], [6, 7]], [[3], [0, 1, 5], [4], [2, 6, 7]]] := by decide +kernel

def out1097 : List Schedule := []

theorem checked1097 : fastSearch 7 10 [5, 3, 0, 1, 4, 2, 6, 7] = out1097 := by decide +kernel

def out1098 : List Schedule := []

theorem checked1098 : fastSearch 7 10 [3, 0, 5, 4, 1, 2, 6, 7] = out1098 := by decide +kernel

def out1099 : List Schedule := []

theorem checked1099 : fastSearch 7 10 [0, 5, 3, 4, 1, 2, 6, 7] = out1099 := by decide +kernel

end MarkedDeterminantCoverage7
