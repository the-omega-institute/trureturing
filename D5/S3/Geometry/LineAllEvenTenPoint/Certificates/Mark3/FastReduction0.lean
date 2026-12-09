/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction0
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction0.checked0
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out0 : List Schedule := [[[[2], [4], [1], [3], [5], [0, 6, 7]], [[2, 4], [1, 3, 5, 7], [6], [0]], [[4], [2, 7], [5], [3], [1, 6], [0]], [[4, 7], [2, 5], [3], [6], [1], [0]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]], [[[2], [4], [1], [3, 5], [0, 6, 7]], [[2, 4], [1, 5], [3], [7], [6], [0]], [[4], [2], [5], [1, 3, 7], [6], [0]], [[4], [2, 5, 7], [3], [1], [6], [0]], [[4, 7], [5], [2], [3], [1, 6], [0]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]]]

theorem checked0 : fastSearch 3 11 [2, 4, 1, 3, 5, 0, 6, 7] = out0 := by decide +kernel

def out1 : List Schedule := []

theorem checked1 : fastSearch 3 11 [2, 4, 1, 3, 0, 6, 5, 7] = out1 := by decide +kernel

def out2 : List Schedule := []

theorem checked2 : fastSearch 3 11 [2, 1, 4, 3, 6, 5, 0, 7] = out2 := by decide +kernel

def out3 : List Schedule := [[[[2], [4], [1], [3], [0, 5, 7], [6]], [[2], [4], [1, 3, 7], [5], [0], [6]], [[2], [4], [7], [3], [1, 5], [0, 6]], [[2, 4, 7], [3, 5], [1], [6], [0]], [[7], [4], [2, 5], [3], [1, 6], [0]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]]]

theorem checked3 : fastSearch 3 11 [2, 4, 1, 3, 0, 5, 7, 6] = out3 := by decide +kernel

def out4 : List Schedule := [[[[2], [1, 4], [3], [5], [0, 7], [6]], [[2], [4], [1, 3, 5, 7], [0, 6]], [[2, 4, 7], [5], [3], [1], [6], [0]], [[7], [4], [2, 5], [3], [1, 6], [0]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]], [[[2], [1, 4], [3], [5], [0, 7], [6]], [[2, 4], [1, 3, 5, 7], [0, 6]], [[4], [2, 7], [5], [3], [1, 6], [0]], [[4, 7], [2, 5], [3], [6], [1], [0]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]]]

theorem checked4 : fastSearch 3 11 [2, 1, 4, 3, 5, 0, 7, 6] = out4 := by decide +kernel

def out5 : List Schedule := []

theorem checked5 : fastSearch 3 11 [2, 1, 4, 3, 0, 7, 6, 5] = out5 := by decide +kernel

theorem next6 : fastNext 3 [2, 1, 4, 3, 0, 5, 6, 7] = [[[2], [1, 4], [3], [0, 5], [6], [7]], [[2], [1, 4], [3], [0], [5, 6], [7]], [[2], [1], [4], [3], [0, 5, 6], [7]], [[2], [1, 4], [3], [0], [5], [6, 7]], [[2], [1], [4], [3], [0, 5], [6, 7]], [[2], [1], [4], [3], [0], [5, 6, 7]]] := by decide +kernel

def out7 : List Schedule := [[[[2], [1], [0, 3, 6], [5], [4], [7]], [[2], [1, 6], [3], [0, 5], [4], [7]], [[2], [6], [1], [3], [5], [0, 4, 7]], [[2, 6], [1, 3, 5, 7], [4], [0]], [[6], [2, 7], [5], [3], [1, 4], [0]], [[6, 7], [2, 5], [3], [4], [1], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]], [[[2], [1], [0, 3, 6], [5], [4], [7]], [[2], [1, 6], [3], [0, 5], [4], [7]], [[2], [6], [1], [3, 5], [0, 4, 7]], [[2, 6], [1, 5], [3], [7], [4], [0]], [[6], [2], [5], [1, 3, 7], [4], [0]], [[6], [2, 5, 7], [3], [1], [4], [0]], [[6, 7], [5], [2], [3], [1, 4], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]], [[[2], [1], [0, 3, 6], [5], [4], [7]], [[2], [1, 6], [3], [0], [5], [4, 7]], [[2], [6], [1], [3], [0, 5, 7], [4]], [[2], [6], [1, 3, 7], [5], [0], [4]], [[2], [6], [7], [3], [1, 5], [0, 4]], [[2, 6, 7], [3, 5], [1], [4], [0]], [[7], [6], [2, 5], [3], [1, 4], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]], [[[2], [1], [0, 3, 6], [5], [4], [7]], [[2], [1], [6], [3], [0, 5], [4, 7]], [[2], [1, 6], [3], [5], [0, 7], [4]], [[2], [6], [1, 3, 5, 7], [0, 4]], [[2, 6, 7], [5], [3], [1], [4], [0]], [[7], [6], [2, 5], [3], [1, 4], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]], [[[2], [1], [0, 3, 6], [5], [4], [7]], [[2], [1], [6], [3], [0, 5], [4, 7]], [[2], [1, 6], [3], [5], [0, 7], [4]], [[2, 6], [1, 3, 5, 7], [0, 4]], [[6], [2, 7], [5], [3], [1, 4], [0]], [[6, 7], [2, 5], [3], [4], [1], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]]]

theorem checked7 : fastSearch 3 12 [2, 1, 0, 3, 6, 5, 4, 7] = out7 := by decide +kernel

def out8 : List Schedule := []

theorem checked8 : fastSearch 3 12 [2, 1, 3, 0, 6, 5, 4, 7] = out8 := by decide +kernel

def out9 : List Schedule := []

theorem checked9 : fastSearch 3 12 [2, 1, 6, 5, 4, 3, 0, 7] = out9 := by decide +kernel

def out10 : List Schedule := []

theorem checked10 : fastSearch 3 12 [2, 1, 0, 3, 5, 4, 7, 6] = out10 := by decide +kernel

def out11 : List Schedule := []

theorem checked11 : fastSearch 3 12 [2, 1, 5, 4, 3, 0, 7, 6] = out11 := by decide +kernel

def out12 : List Schedule := []

theorem checked12 : fastSearch 3 12 [2, 1, 0, 3, 4, 7, 6, 5] = out12 := by decide +kernel

def out13 : List Schedule := []

theorem checked13 : fastSearch 3 12 [2, 1, 3, 0, 4, 7, 6, 5] = out13 := by decide +kernel

def out14 : List Schedule := []

theorem checked14 : fastSearch 3 12 [2, 1, 0, 4, 3, 7, 6, 5] = out14 := by decide +kernel

def out15 : List Schedule := []

theorem checked15 : fastSearch 3 12 [2, 1, 4, 3, 0, 7, 6, 5] = out15 := by decide +kernel

def out16 : List Schedule := []

theorem checked16 : fastSearch 3 12 [2, 1, 3, 0, 7, 6, 5, 4] = out16 := by decide +kernel

def out17 : List Schedule := []

theorem checked17 : fastSearch 3 12 [2, 1, 0, 7, 6, 5, 4, 3] = out17 := by decide +kernel

def out18 : List Schedule := []

theorem checked18 : fastSearch 3 12 [2, 1, 7, 6, 5, 4, 3, 0] = out18 := by decide +kernel

theorem next19 : fastNext 3 [2, 1, 0, 3, 4, 5, 6, 7] = [[[2], [1], [0, 3, 4], [5], [6], [7]], [[2], [1], [0], [3], [4, 5, 6], [7]], [[2], [1], [0, 3], [4, 5, 6], [7]], [[2], [1], [0, 3, 4, 5, 6], [7]], [[2], [1], [0], [3], [4, 5], [6, 7]], [[2], [1], [0, 3, 4, 5], [6, 7]], [[2], [1], [0], [3], [4], [5, 6, 7]], [[2], [1], [0, 3], [4], [5, 6, 7]], [[2], [1], [0], [3, 4], [5, 6, 7]], [[2], [1], [0, 3, 4], [5, 6, 7]], [[2], [1], [0, 3], [4, 5, 6, 7]], [[2], [1], [0], [3, 4, 5, 6, 7]], [[2], [1], [0, 3, 4, 5, 6, 7]]] := by decide +kernel

end MarkedDeterminantCoverage3
