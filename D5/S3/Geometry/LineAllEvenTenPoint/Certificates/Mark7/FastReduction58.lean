/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction58
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction58.checked1160
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1160 : List Schedule := []

theorem checked1160 : fastSearch 7 10 [1, 0, 5, 3, 6, 4, 2, 7] = out1160 := by decide +kernel

def out1161 : List Schedule := []

theorem checked1161 : fastSearch 7 10 [1, 0, 3, 6, 5, 4, 2, 7] = out1161 := by decide +kernel

def out1162 : List Schedule := []

theorem checked1162 : fastSearch 7 10 [1, 5, 3, 0, 6, 2, 7, 4] = out1162 := by decide +kernel

def out1163 : List Schedule := []

theorem checked1163 : fastSearch 7 10 [1, 0, 6, 5, 3, 2, 7, 4] = out1163 := by decide +kernel

def out1164 : List Schedule := []

theorem checked1164 : fastSearch 7 10 [1, 6, 5, 3, 0, 2, 7, 4] = out1164 := by decide +kernel

def out1165 : List Schedule := []

theorem checked1165 : fastSearch 7 10 [1, 5, 3, 0, 6, 7, 4, 2] = out1165 := by decide +kernel

def out1166 : List Schedule := []

theorem checked1166 : fastSearch 7 10 [1, 3, 0, 6, 5, 7, 4, 2] = out1166 := by decide +kernel

def out1167 : List Schedule := []

theorem checked1167 : fastSearch 7 10 [1, 0, 6, 5, 3, 7, 4, 2] = out1167 := by decide +kernel

def out1168 : List Schedule := []

theorem checked1168 : fastSearch 7 10 [1, 6, 5, 3, 0, 7, 4, 2] = out1168 := by decide +kernel

theorem next1169 : fastNext 7 [1, 0, 3, 5, 6, 2, 4, 7] = [[[1], [0, 3, 5], [6], [2], [4], [7]], [[1], [0, 3], [5, 6], [2], [4], [7]], [[1], [0], [3, 5, 6], [2], [4], [7]], [[1], [0, 3], [5], [6], [2, 4], [7]], [[1], [0], [3, 5], [6], [2, 4], [7]], [[1], [0], [3], [5, 6], [2, 4], [7]], [[1], [0, 3, 5], [6], [2], [4, 7]], [[1], [0], [3, 5, 6], [2], [4, 7]], [[1], [0, 3, 5, 6], [2], [4, 7]], [[1], [0, 3, 5], [6], [2, 4, 7]], [[1], [0, 3], [5, 6], [2, 4, 7]], [[1], [0], [3, 5, 6], [2, 4, 7]], [[1], [0, 3, 5, 6], [2, 4, 7]]] := by decide +kernel

def out1170 : List Schedule := []

theorem checked1170 : fastSearch 7 10 [3, 0, 1, 6, 5, 2, 4, 7] = out1170 := by decide +kernel

def out1171 : List Schedule := []

theorem checked1171 : fastSearch 7 10 [0, 3, 6, 5, 1, 2, 4, 7] = out1171 := by decide +kernel

def out1172 : List Schedule := []

theorem checked1172 : fastSearch 7 10 [3, 0, 1, 5, 6, 4, 2, 7] = out1172 := by decide +kernel

def out1173 : List Schedule := []

theorem checked1173 : fastSearch 7 10 [0, 3, 5, 1, 6, 4, 2, 7] = out1173 := by decide +kernel

def out1174 : List Schedule := []

theorem checked1174 : fastSearch 7 10 [0, 3, 1, 6, 5, 4, 2, 7] = out1174 := by decide +kernel

def out1175 : List Schedule := []

theorem checked1175 : fastSearch 7 10 [3, 0, 6, 5, 1, 4, 2, 7] = out1175 := by decide +kernel

def out1176 : List Schedule := []

theorem checked1176 : fastSearch 7 10 [0, 3, 6, 5, 1, 2, 7, 4] = out1176 := by decide +kernel

def out1177 : List Schedule := []

theorem checked1177 : fastSearch 7 10 [3, 0, 5, 1, 6, 7, 4, 2] = out1177 := by decide +kernel

def out1178 : List Schedule := []

theorem checked1178 : fastSearch 7 10 [3, 0, 1, 6, 5, 7, 4, 2] = out1178 := by decide +kernel

def out1179 : List Schedule := []

theorem checked1179 : fastSearch 7 10 [0, 3, 6, 5, 1, 7, 4, 2] = out1179 := by decide +kernel

end MarkedDeterminantCoverage7
