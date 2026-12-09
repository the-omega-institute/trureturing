/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction15
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction15.checked300
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out300 : List Schedule := []

theorem checked300 : fastSearch 2 10 [1, 4, 0, 2, 7, 6, 5, 3] = out300 := by decide +kernel

def out301 : List Schedule := []

theorem checked301 : fastSearch 2 10 [4, 1, 2, 0, 7, 6, 5, 3] = out301 := by decide +kernel

def out302 : List Schedule := []

theorem checked302 : fastSearch 2 10 [4, 1, 0, 7, 6, 2, 5, 3] = out302 := by decide +kernel

def out303 : List Schedule := []

theorem checked303 : fastSearch 2 10 [1, 4, 7, 6, 2, 0, 5, 3] = out303 := by decide +kernel

def out304 : List Schedule := []

theorem checked304 : fastSearch 2 10 [4, 1, 7, 6, 2, 0, 5, 3] = out304 := by decide +kernel

theorem next305 : fastNext 2 [1, 4, 0, 2, 6, 7, 3, 5] = [[[1], [4], [0, 2, 6], [7], [3], [5]], [[1, 4], [0], [2], [6, 7], [3], [5]], [[1, 4], [0, 2, 6, 7], [3], [5]], [[1, 4], [0], [2], [6], [7], [3, 5]], [[1, 4], [0, 2, 6], [7], [3, 5]], [[1], [4], [0], [2], [6, 7], [3, 5]], [[1, 4], [0, 2], [6, 7], [3, 5]], [[1, 4], [0], [2, 6, 7], [3, 5]], [[1], [4], [0, 2, 6, 7], [3, 5]], [[1, 4], [0, 2, 6, 7], [3, 5]]] := by decide +kernel

theorem next306 : fastNext 2 [1, 0, 4, 2, 6, 3, 7, 5] = [[[1], [0, 4], [2], [6], [3, 7], [5]]] := by decide +kernel

def out307 : List Schedule := []

theorem checked307 : fastSearch 2 11 [4, 0, 2, 6, 1, 3, 7, 5] = out307 := by decide +kernel

def out308 : List Schedule := []

theorem checked308 : fastSearch 2 11 [4, 0, 2, 1, 6, 7, 3, 5] = out308 := by decide +kernel

def out309 : List Schedule := []

theorem checked309 : fastSearch 2 11 [0, 4, 2, 6, 1, 7, 3, 5] = out309 := by decide +kernel

theorem next310 : fastNext 2 [0, 4, 2, 1, 6, 3, 7, 5] = [[[0, 4], [2], [1, 6], [3], [7], [5]], [[0, 4], [2], [1], [6], [3, 7], [5]], [[0], [4], [2], [1, 6], [3, 7], [5]]] := by decide +kernel

def out311 : List Schedule := []

theorem checked311 : fastSearch 2 12 [4, 2, 1, 0, 6, 3, 7, 5] = out311 := by decide +kernel

theorem next312 : fastNext 2 [0, 1, 2, 4, 3, 6, 5, 7] = [[[0], [1, 2, 4], [3], [6], [5], [7]], [[0, 1], [2], [4], [3, 6], [5], [7]], [[0, 1, 2, 4], [3, 6], [5], [7]], [[0, 1], [2], [4], [3], [6], [5, 7]], [[0, 1, 2, 4], [3], [6], [5, 7]], [[0], [1], [2], [4], [3, 6], [5, 7]], [[0, 1, 2], [4], [3, 6], [5, 7]], [[0, 1], [2, 4], [3, 6], [5, 7]], [[0], [1, 2, 4], [3, 6], [5, 7]], [[0, 1, 2, 4], [3, 6], [5, 7]]] := by decide +kernel

def out313 : List Schedule := []

theorem checked313 : fastSearch 2 10 [2, 4, 6, 1, 3, 0, 5, 7] = out313 := by decide +kernel

def out314 : List Schedule := []

theorem checked314 : fastSearch 2 10 [2, 4, 6, 1, 0, 5, 3, 7] = out314 := by decide +kernel

def out315 : List Schedule := []

theorem checked315 : fastSearch 2 10 [2, 4, 1, 6, 5, 3, 0, 7] = out315 := by decide +kernel

def out316 : List Schedule := []

theorem checked316 : fastSearch 2 10 [4, 2, 1, 6, 5, 3, 0, 7] = out316 := by decide +kernel

def out317 : List Schedule := []

theorem checked317 : fastSearch 2 10 [2, 4, 6, 1, 0, 3, 7, 5] = out317 := by decide +kernel

def out318 : List Schedule := []

theorem checked318 : fastSearch 2 10 [2, 4, 1, 6, 3, 0, 7, 5] = out318 := by decide +kernel

def out319 : List Schedule := []

theorem checked319 : fastSearch 2 10 [4, 2, 6, 1, 3, 0, 7, 5] = out319 := by decide +kernel

end MarkedDeterminantCoverage2
