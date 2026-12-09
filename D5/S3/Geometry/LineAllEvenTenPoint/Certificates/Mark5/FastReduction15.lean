/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction15
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction15.checked300
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out300 : List Schedule := []

theorem checked300 : fastSearch 5 12 [2, 1, 3, 0, 5, 4, 7, 6] = out300 := by decide +kernel

def out301 : List Schedule := []

theorem checked301 : fastSearch 5 12 [2, 1, 0, 3, 5, 7, 6, 4] = out301 := by decide +kernel

def out302 : List Schedule := []

theorem checked302 : fastSearch 5 12 [2, 1, 0, 5, 3, 7, 6, 4] = out302 := by decide +kernel

def out303 : List Schedule := []

theorem checked303 : fastSearch 5 12 [2, 1, 5, 3, 0, 7, 6, 4] = out303 := by decide +kernel

theorem next304 : fastNext 5 [2, 1, 0, 3, 5, 4, 6, 7] = [[[2], [1], [0, 3], [5], [4, 6], [7]], [[2], [1], [0, 3], [5], [4], [6, 7]], [[2], [1], [0], [3], [5], [4, 6, 7]], [[2], [1], [0], [3, 5], [4, 6, 7]], [[2], [1], [0, 3, 5], [4, 6, 7]]] := by decide +kernel

def out305 : List Schedule := [[[[3], [0], [2, 6], [5], [1], [4, 7]], [[3], [0, 6], [2], [5], [1, 7], [4]], [[3], [6], [0], [2, 5, 7], [1], [4]], [[3], [6], [0, 7], [5], [2], [1, 4]], [[3, 6, 7], [0, 5], [2], [4], [1]], [[7], [6], [3, 5], [0, 2, 4], [1]], [[7], [6], [5], [3, 4], [2], [0, 1]]]]

theorem checked305 : fastSearch 5 11 [3, 0, 2, 6, 5, 1, 4, 7] = out305 := by decide +kernel

def out306 : List Schedule := []

theorem checked306 : fastSearch 5 11 [3, 2, 0, 1, 5, 6, 7, 4] = out306 := by decide +kernel

def out307 : List Schedule := []

theorem checked307 : fastSearch 5 11 [3, 2, 0, 6, 5, 1, 7, 4] = out307 := by decide +kernel

theorem next308 : fastNext 5 [3, 0, 2, 1, 5, 6, 4, 7] = [[[3], [0], [2], [1, 5, 6], [4], [7]], [[3], [0, 2], [1], [5], [6], [4, 7]], [[3], [0, 2], [1, 5, 6], [4, 7]]] := by decide +kernel

def out309 : List Schedule := []

theorem checked309 : fastSearch 5 12 [3, 0, 2, 1, 5, 4, 7, 6] = out309 := by decide +kernel

def out310 : List Schedule := []

theorem checked310 : fastSearch 5 12 [0, 3, 2, 1, 5, 7, 6, 4] = out310 := by decide +kernel

def out311 : List Schedule := [[[[0, 3], [2], [5], [1, 7], [6], [4]], [[3], [0], [2, 5, 7], [1], [6], [4]], [[3], [0, 7], [5], [2], [1, 6], [4]], [[3, 7], [0], [5], [2, 6], [1], [4]], [[7], [3], [0, 5, 6], [2], [1], [4]], [[7], [3, 6], [5], [0], [2], [1, 4]], [[7], [6], [3, 5], [0, 2, 4], [1]], [[7], [6], [5], [3, 4], [2], [0, 1]]], [[[0, 3], [2], [5], [1, 7], [6], [4]], [[3], [0, 2, 5, 7], [1, 6], [4]], [[3], [7], [5], [2], [0, 6], [1, 4]], [[3], [7], [5], [2, 6], [0, 4], [1]], [[3, 7], [5], [6], [2, 4], [0], [1]], [[7], [3, 5, 6], [4], [2], [0], [1]], [[7], [6], [5], [3, 4], [2], [0, 1]]]]

theorem checked311 : fastSearch 5 12 [0, 3, 2, 5, 1, 7, 6, 4] = out311 := by decide +kernel

theorem next312 : fastNext 5 [0, 3, 2, 1, 5, 4, 6, 7] = [[[0, 3], [2], [1], [5], [4, 6], [7]], [[0, 3], [2], [1], [5], [4], [6, 7]], [[0], [3], [2], [1], [5], [4, 6, 7]], [[0], [3], [2], [1, 5], [4, 6, 7]]] := by decide +kernel

def out313 : List Schedule := []

theorem checked313 : fastSearch 5 13 [3, 2, 1, 0, 5, 4, 6, 7] = out313 := by decide +kernel

def out314 : List Schedule := []

theorem checked314 : fastSearch 5 13 [2, 1, 0, 5, 4, 3, 6, 7] = out314 := by decide +kernel

def out315 : List Schedule := []

theorem checked315 : fastSearch 5 13 [1, 0, 5, 4, 3, 2, 6, 7] = out315 := by decide +kernel

def out316 : List Schedule := []

theorem checked316 : fastSearch 5 13 [0, 5, 4, 3, 2, 1, 6, 7] = out316 := by decide +kernel

def out317 : List Schedule := []

theorem checked317 : fastSearch 5 13 [5, 4, 3, 2, 1, 0, 6, 7] = out317 := by decide +kernel

def out318 : List Schedule := []

theorem checked318 : fastSearch 5 12 [2, 1, 3, 0, 6, 4, 5, 7] = out318 := by decide +kernel

def out319 : List Schedule := []

theorem checked319 : fastSearch 5 12 [2, 1, 0, 6, 4, 3, 5, 7] = out319 := by decide +kernel

end MarkedDeterminantCoverage5
