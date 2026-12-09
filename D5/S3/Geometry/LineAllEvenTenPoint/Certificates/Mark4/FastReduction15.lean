/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction15
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction15.checked300
   digest: Kernel-checked exact fast sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out300 : List Schedule := [[[[1], [0, 5], [6], [4], [2, 7], [3]], [[1, 5], [0, 6], [4], [7], [2], [3]], [[5], [1], [6], [0, 4, 7], [2], [3]], [[5], [1, 6, 7], [4], [0], [2], [3]], [[5], [7], [6], [1, 4], [0, 2, 3]], [[5, 7], [6], [4], [1, 3], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[1], [0, 5], [6], [4], [2, 7], [3]], [[1, 5], [0, 6], [4], [7], [2], [3]], [[5], [1], [6], [0, 4, 7], [2], [3]], [[5], [1, 6], [7], [4], [0, 2], [3]], [[5], [6], [1, 7], [4], [2], [0, 3]], [[5, 6, 7], [1, 4], [2], [3], [0]], [[7], [6], [5], [4], [1, 2, 3], [0]]]]

theorem checked300 : fastSearch 4 10 [1, 0, 5, 6, 4, 2, 7, 3] = out300 := by decide +kernel

def out301 : List Schedule := [[[[1, 5], [0, 2, 4, 7], [6], [3]], [[5], [1, 7], [4], [2], [0, 6], [3]], [[5, 7], [1], [4], [2, 6], [0], [3]], [[7], [5], [1, 4, 6], [2], [0], [3]], [[7], [5, 6], [4], [1], [2], [0, 3]], [[7], [6], [5], [4], [1, 2, 3], [0]]]]

theorem checked301 : fastSearch 4 10 [1, 5, 0, 2, 4, 7, 6, 3] = out301 := by decide +kernel

def out302 : List Schedule := []

theorem checked302 : fastSearch 4 10 [1, 5, 0, 7, 6, 4, 2, 3] = out302 := by decide +kernel

theorem next303 : fastNext 4 [1, 0, 5, 2, 4, 6, 7, 3] = [[[1], [0], [5], [2, 4, 6], [7], [3]], [[1], [0, 5], [2], [4], [6, 7], [3]], [[1], [0, 5], [2, 4, 6, 7], [3]]] := by decide +kernel

theorem next304 : fastNext 4 [1, 0, 2, 5, 4, 6, 3, 7] = [[[1], [0, 2, 5], [4], [6], [3], [7]], [[1], [0, 2, 5], [4, 6], [3], [7]], [[1], [0, 2], [5], [4], [6], [3, 7]], [[1], [0], [2, 5], [4], [6], [3, 7]]] := by decide +kernel

def out305 : List Schedule := [[[[2], [6], [5], [0, 4], [1, 3, 7]], [[2, 6], [5], [4], [0, 7], [3], [1]], [[6], [2, 5], [4], [7], [0, 3], [1]], [[6], [5], [2, 4, 7], [3], [0], [1]], [[6], [5, 7], [4], [2, 3], [0], [1]], [[6, 7], [5], [4], [3], [2], [0, 1]]], [[[2], [6], [5], [0, 4], [1, 3, 7]], [[2, 6], [5], [4], [0, 7], [3], [1]], [[6], [2, 5], [4], [7], [0, 3], [1]], [[6], [5], [2, 4, 7], [3], [0], [1]], [[6], [5, 7], [4], [2], [3], [0, 1]], [[6, 7], [5], [4], [2, 3], [1], [0]]]]

theorem checked305 : fastSearch 4 9 [2, 6, 5, 0, 4, 1, 3, 7] = out305 := by decide +kernel

def out306 : List Schedule := [[[[2], [5], [0, 6], [4], [3], [1, 7]], [[2, 5, 6], [0, 4], [3], [7], [1]], [[6], [5], [2], [4], [0, 3, 7], [1]], [[6], [5], [2, 4, 7], [3], [0], [1]], [[6], [5, 7], [4], [2, 3], [0], [1]], [[6, 7], [5], [4], [3], [2], [0, 1]]], [[[2], [5], [0, 6], [4], [3], [1, 7]], [[2, 5, 6], [0, 4], [3], [7], [1]], [[6], [5], [2], [4], [0, 3, 7], [1]], [[6], [5], [2, 4, 7], [3], [0], [1]], [[6], [5, 7], [4], [2], [3], [0, 1]], [[6, 7], [5], [4], [2, 3], [1], [0]]]]

theorem checked306 : fastSearch 4 9 [2, 5, 0, 6, 4, 3, 1, 7] = out306 := by decide +kernel

def out307 : List Schedule := []

theorem checked307 : fastSearch 4 9 [2, 0, 6, 5, 4, 3, 1, 7] = out307 := by decide +kernel

def out308 : List Schedule := []

theorem checked308 : fastSearch 4 9 [2, 5, 0, 6, 4, 1, 7, 3] = out308 := by decide +kernel

def out309 : List Schedule := [[[[2], [0, 6], [5], [4], [1, 7], [3]], [[2, 6], [0, 5], [4], [7], [1], [3]], [[6], [2], [5], [0, 4, 7], [1], [3]], [[6], [2, 5, 7], [4], [0], [1], [3]], [[6], [7], [5], [2, 4], [0, 1, 3]], [[6, 7], [5], [4], [2, 3], [1], [0]]]]

theorem checked309 : fastSearch 4 9 [2, 0, 6, 5, 4, 1, 7, 3] = out309 := by decide +kernel

def out310 : List Schedule := []

theorem checked310 : fastSearch 4 9 [2, 0, 5, 6, 4, 7, 3, 1] = out310 := by decide +kernel

def out311 : List Schedule := []

theorem checked311 : fastSearch 4 9 [2, 6, 5, 0, 4, 7, 3, 1] = out311 := by decide +kernel

theorem next312 : fastNext 4 [2, 0, 5, 6, 4, 1, 3, 7] = [[[2], [0, 5, 6], [4], [1], [3], [7]], [[2], [0, 5], [6], [4], [1, 3], [7]], [[2], [0], [5, 6], [4], [1, 3], [7]], [[2], [0, 5], [6], [4], [1], [3, 7]], [[2], [0], [5, 6], [4], [1], [3, 7]], [[2], [0], [5], [6], [4], [1, 3, 7]], [[2], [0, 5, 6], [4], [1, 3, 7]]] := by decide +kernel

def out313 : List Schedule := []

theorem checked313 : fastSearch 4 9 [5, 2, 1, 0, 4, 6, 7, 3] = out313 := by decide +kernel

def out314 : List Schedule := []

theorem checked314 : fastSearch 4 9 [5, 2, 6, 4, 1, 0, 7, 3] = out314 := by decide +kernel

def out315 : List Schedule := []

theorem checked315 : fastSearch 4 9 [5, 2, 0, 1, 4, 7, 6, 3] = out315 := by decide +kernel

def out316 : List Schedule := []

theorem checked316 : fastSearch 4 9 [2, 5, 1, 0, 4, 7, 6, 3] = out316 := by decide +kernel

def out317 : List Schedule := []

theorem checked317 : fastSearch 4 9 [5, 2, 4, 1, 0, 7, 6, 3] = out317 := by decide +kernel

def out318 : List Schedule := []

theorem checked318 : fastSearch 4 9 [5, 2, 1, 0, 7, 6, 4, 3] = out318 := by decide +kernel

def out319 : List Schedule := []

theorem checked319 : fastSearch 4 9 [5, 2, 0, 7, 6, 4, 1, 3] = out319 := by decide +kernel

end MarkedDeterminantCoverage4
