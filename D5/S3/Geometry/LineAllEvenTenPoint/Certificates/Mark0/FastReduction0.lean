/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction0
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction0.checked0
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out0 : List Schedule := []

theorem checked0 : fastSearch 0 11 [0, 3, 5, 2, 4, 6, 1, 7] = out0 := by decide +kernel

def out1 : List Schedule := []

theorem checked1 : fastSearch 0 11 [0, 3, 5, 2, 4, 1, 7, 6] = out1 := by decide +kernel

def out2 : List Schedule := []

theorem checked2 : fastSearch 0 11 [0, 3, 2, 5, 4, 7, 6, 1] = out2 := by decide +kernel

def out3 : List Schedule := []

theorem checked3 : fastSearch 0 11 [3, 0, 2, 5, 4, 7, 6, 1] = out3 := by decide +kernel

theorem next4 : fastNext 0 [0, 3, 2, 5, 4, 1, 6, 7] = [[[0], [3], [2, 5], [4], [1, 6], [7]], [[0], [3], [2, 5], [4], [1], [6, 7]], [[0], [3], [2], [5], [4], [1, 6, 7]], [[0, 3], [2], [5], [4], [1, 6, 7]]] := by decide +kernel

def out5 : List Schedule := []

theorem checked5 : fastSearch 0 12 [3, 0, 2, 5, 4, 1, 6, 7] = out5 := by decide +kernel

def out6 : List Schedule := []

theorem checked6 : fastSearch 0 10 [0, 4, 3, 6, 2, 1, 5, 7] = out6 := by decide +kernel

def out7 : List Schedule := []

theorem checked7 : fastSearch 0 10 [0, 4, 3, 2, 6, 5, 1, 7] = out7 := by decide +kernel

def out8 : List Schedule := []

theorem checked8 : fastSearch 0 10 [0, 3, 4, 6, 2, 5, 1, 7] = out8 := by decide +kernel

def out9 : List Schedule := []

theorem checked9 : fastSearch 0 10 [4, 3, 0, 6, 2, 5, 1, 7] = out9 := by decide +kernel

def out10 : List Schedule := []

theorem checked10 : fastSearch 0 10 [0, 4, 3, 2, 6, 1, 7, 5] = out10 := by decide +kernel

def out11 : List Schedule := []

theorem checked11 : fastSearch 0 10 [0, 3, 4, 6, 2, 1, 7, 5] = out11 := by decide +kernel

def out12 : List Schedule := []

theorem checked12 : fastSearch 0 10 [4, 3, 0, 6, 2, 1, 7, 5] = out12 := by decide +kernel

def out13 : List Schedule := []

theorem checked13 : fastSearch 0 10 [0, 3, 4, 2, 6, 7, 5, 1] = out13 := by decide +kernel

def out14 : List Schedule := []

theorem checked14 : fastSearch 0 10 [3, 0, 4, 2, 6, 7, 5, 1] = out14 := by decide +kernel

def out15 : List Schedule := []

theorem checked15 : fastSearch 0 10 [4, 3, 0, 2, 6, 7, 5, 1] = out15 := by decide +kernel

def out16 : List Schedule := []

theorem checked16 : fastSearch 0 10 [0, 4, 3, 6, 2, 7, 5, 1] = out16 := by decide +kernel

def out17 : List Schedule := []

theorem checked17 : fastSearch 0 10 [4, 3, 0, 6, 2, 7, 5, 1] = out17 := by decide +kernel

theorem next18 : fastNext 0 [0, 3, 4, 2, 6, 1, 5, 7] = [[[0], [3, 4], [2, 6], [1], [5], [7]], [[0], [3, 4], [2], [6], [1, 5], [7]], [[0], [3], [4], [2, 6], [1, 5], [7]], [[0, 3, 4], [2, 6], [1, 5], [7]], [[0], [3, 4], [2], [6], [1], [5, 7]], [[0], [3], [4], [2, 6], [1], [5, 7]], [[0, 3, 4], [2, 6], [1], [5, 7]], [[0], [3], [4], [2], [6], [1, 5, 7]], [[0, 3], [4], [2], [6], [1, 5, 7]], [[0, 3, 4], [2], [6], [1, 5, 7]], [[0], [3, 4], [2, 6], [1, 5, 7]], [[0, 3, 4], [2, 6], [1, 5, 7]]] := by decide +kernel

def out19 : List Schedule := []

theorem checked19 : fastSearch 0 11 [0, 3, 4, 2, 1, 6, 7, 5] = out19 := by decide +kernel

end MarkedDeterminantCoverage0
