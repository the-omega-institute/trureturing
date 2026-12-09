/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction58
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction58.next1160
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next1160 : fastNext 0 [0, 2, 1, 4, 6, 7, 3, 5] = [[[0], [2], [1, 4, 6], [7], [3], [5]], [[0, 2], [1, 4, 6], [7], [3], [5]], [[0], [2], [1, 4], [6, 7], [3], [5]], [[0], [2], [1], [4, 6, 7], [3], [5]], [[0, 2], [1], [4, 6, 7], [3], [5]], [[0, 2], [1, 4, 6, 7], [3], [5]], [[0], [2], [1, 4], [6], [7], [3, 5]], [[0], [2], [1], [4, 6], [7], [3, 5]], [[0], [2], [1], [4], [6, 7], [3, 5]], [[0, 2], [1, 4], [6, 7], [3, 5]], [[0, 2], [1, 4, 6, 7], [3, 5]]] := by decide +kernel

def out1161 : List Schedule := []

theorem checked1161 : fastSearch 0 10 [0, 4, 1, 2, 7, 6, 3, 5] = out1161 := by decide +kernel

def out1162 : List Schedule := []

theorem checked1162 : fastSearch 0 10 [0, 1, 4, 7, 6, 2, 3, 5] = out1162 := by decide +kernel

def out1163 : List Schedule := []

theorem checked1163 : fastSearch 0 10 [1, 0, 4, 7, 6, 2, 3, 5] = out1163 := by decide +kernel

def out1164 : List Schedule := []

theorem checked1164 : fastSearch 0 10 [4, 1, 0, 7, 6, 2, 3, 5] = out1164 := by decide +kernel

def out1165 : List Schedule := []

theorem checked1165 : fastSearch 0 10 [0, 4, 1, 2, 6, 7, 5, 3] = out1165 := by decide +kernel

def out1166 : List Schedule := []

theorem checked1166 : fastSearch 0 10 [0, 1, 4, 6, 2, 7, 5, 3] = out1166 := by decide +kernel

def out1167 : List Schedule := []

theorem checked1167 : fastSearch 0 10 [4, 1, 0, 6, 2, 7, 5, 3] = out1167 := by decide +kernel

def out1168 : List Schedule := []

theorem checked1168 : fastSearch 0 10 [0, 1, 4, 2, 7, 6, 5, 3] = out1168 := by decide +kernel

def out1169 : List Schedule := []

theorem checked1169 : fastSearch 0 10 [4, 1, 0, 2, 7, 6, 5, 3] = out1169 := by decide +kernel

def out1170 : List Schedule := []

theorem checked1170 : fastSearch 0 10 [0, 4, 1, 7, 6, 2, 5, 3] = out1170 := by decide +kernel

def out1171 : List Schedule := []

theorem checked1171 : fastSearch 0 10 [4, 1, 0, 7, 6, 2, 5, 3] = out1171 := by decide +kernel

theorem next1172 : fastNext 0 [0, 1, 4, 2, 6, 7, 3, 5] = [[[0], [1, 4], [2, 6], [7], [3], [5]], [[0], [1, 4], [2], [6, 7], [3], [5]], [[0], [1], [4], [2, 6, 7], [3], [5]], [[0, 1], [4], [2, 6, 7], [3], [5]], [[0, 1, 4], [2, 6, 7], [3], [5]], [[0], [1, 4], [2], [6], [7], [3, 5]], [[0], [1], [4], [2, 6], [7], [3, 5]], [[0, 1, 4], [2, 6], [7], [3, 5]], [[0], [1], [4], [2], [6, 7], [3, 5]], [[0, 1, 4], [2], [6, 7], [3, 5]], [[0], [1, 4], [2, 6, 7], [3, 5]], [[0, 1, 4], [2, 6, 7], [3, 5]]] := by decide +kernel

def out1173 : List Schedule := []

theorem checked1173 : fastSearch 0 11 [4, 2, 1, 0, 6, 7, 3, 5] = out1173 := by decide +kernel

def out1174 : List Schedule := []

theorem checked1174 : fastSearch 0 10 [0, 2, 1, 6, 7, 4, 3, 5] = out1174 := by decide +kernel

def out1175 : List Schedule := []

theorem checked1175 : fastSearch 0 10 [0, 1, 6, 2, 7, 4, 3, 5] = out1175 := by decide +kernel

def out1176 : List Schedule := []

theorem checked1176 : fastSearch 0 10 [6, 2, 1, 0, 7, 4, 3, 5] = out1176 := by decide +kernel

def out1177 : List Schedule := []

theorem checked1177 : fastSearch 0 10 [0, 1, 6, 2, 4, 7, 5, 3] = out1177 := by decide +kernel

def out1178 : List Schedule := []

theorem checked1178 : fastSearch 0 10 [6, 2, 1, 0, 4, 7, 5, 3] = out1178 := by decide +kernel

def out1179 : List Schedule := []

theorem checked1179 : fastSearch 0 10 [0, 1, 2, 6, 7, 4, 5, 3] = out1179 := by decide +kernel

end MarkedDeterminantCoverage0
