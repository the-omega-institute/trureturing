/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction0
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction0.checked0
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out0 : List Schedule := []

theorem checked0 : fastSearch 2 11 [3, 4, 2, 0, 1, 5, 6, 7] = out0 := by decide +kernel

def out1 : List Schedule := []

theorem checked1 : fastSearch 2 11 [3, 0, 2, 4, 6, 5, 1, 7] = out1 := by decide +kernel

def out2 : List Schedule := []

theorem checked2 : fastSearch 2 11 [3, 2, 0, 4, 6, 5, 1, 7] = out2 := by decide +kernel

def out3 : List Schedule := []

theorem checked3 : fastSearch 2 11 [3, 0, 4, 2, 6, 5, 1, 7] = out3 := by decide +kernel

def out4 : List Schedule := []

theorem checked4 : fastSearch 2 11 [3, 4, 2, 0, 6, 5, 1, 7] = out4 := by decide +kernel

def out5 : List Schedule := []

theorem checked5 : fastSearch 2 11 [3, 0, 2, 4, 5, 1, 7, 6] = out5 := by decide +kernel

def out6 : List Schedule := []

theorem checked6 : fastSearch 2 11 [3, 4, 2, 0, 5, 1, 7, 6] = out6 := by decide +kernel

def out7 : List Schedule := []

theorem checked7 : fastSearch 2 11 [3, 0, 2, 4, 1, 7, 6, 5] = out7 := by decide +kernel

def out8 : List Schedule := []

theorem checked8 : fastSearch 2 11 [3, 2, 0, 4, 1, 7, 6, 5] = out8 := by decide +kernel

def out9 : List Schedule := []

theorem checked9 : fastSearch 2 11 [3, 0, 4, 2, 1, 7, 6, 5] = out9 := by decide +kernel

def out10 : List Schedule := []

theorem checked10 : fastSearch 2 11 [3, 4, 2, 0, 1, 7, 6, 5] = out10 := by decide +kernel

def out11 : List Schedule := []

theorem checked11 : fastSearch 2 11 [3, 2, 0, 4, 7, 6, 5, 1] = out11 := by decide +kernel

def out12 : List Schedule := []

theorem checked12 : fastSearch 2 11 [3, 0, 4, 2, 7, 6, 5, 1] = out12 := by decide +kernel

def out13 : List Schedule := []

theorem checked13 : fastSearch 2 11 [3, 4, 2, 0, 7, 6, 5, 1] = out13 := by decide +kernel

theorem next14 : fastNext 2 [3, 0, 2, 4, 1, 5, 6, 7] = [[[3], [0, 2, 4], [1], [5], [6], [7]], [[3], [0], [2], [4], [1, 5, 6], [7]], [[3], [0, 2], [4], [1, 5, 6], [7]], [[3], [0], [2, 4], [1, 5, 6], [7]], [[3], [0, 2, 4], [1, 5, 6], [7]], [[3], [0], [2], [4], [1, 5], [6, 7]], [[3], [0, 2, 4], [1, 5], [6, 7]], [[3], [0], [2], [4], [1], [5, 6, 7]], [[3], [0, 2], [4], [1], [5, 6, 7]], [[3], [0], [2, 4], [1], [5, 6, 7]], [[3], [0, 2, 4], [1], [5, 6, 7]], [[3], [0, 2], [4], [1, 5, 6, 7]], [[3], [0], [2, 4], [1, 5, 6, 7]], [[3], [0, 2, 4], [1, 5, 6, 7]]] := by decide +kernel

def out15 : List Schedule := [[[[3], [0], [2], [5], [1, 6], [4, 7]], [[3], [0, 2, 5, 6], [1, 7], [4]], [[3, 6], [5], [2], [0, 7], [1], [4]], [[6], [3], [5], [2, 7], [0, 1, 4]], [[6], [3, 5, 7], [2, 4], [1], [0]], [[6, 7], [5], [3, 4], [2], [1], [0]]]]

theorem checked15 : fastSearch 2 11 [3, 0, 2, 5, 1, 6, 4, 7] = out15 := by decide +kernel

def out16 : List Schedule := []

theorem checked16 : fastSearch 2 11 [3, 0, 2, 5, 1, 4, 7, 6] = out16 := by decide +kernel

def out17 : List Schedule := []

theorem checked17 : fastSearch 2 11 [3, 0, 2, 1, 5, 7, 6, 4] = out17 := by decide +kernel

def out18 : List Schedule := []

theorem checked18 : fastSearch 2 11 [3, 2, 0, 1, 5, 7, 6, 4] = out18 := by decide +kernel

theorem next19 : fastNext 2 [3, 0, 2, 1, 5, 4, 6, 7] = [[[3], [0], [2], [1, 5], [4, 6], [7]], [[3], [0], [2], [1, 5], [4], [6, 7]], [[3], [0], [2], [1], [5], [4, 6, 7]], [[3], [0, 2], [1], [5], [4, 6, 7]]] := by decide +kernel

end MarkedDeterminantCoverage2
