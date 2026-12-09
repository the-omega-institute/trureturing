/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction15
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction15.checked300
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out300 : List Schedule := []

theorem checked300 : fastSearch 6 11 [4, 0, 1, 5, 3, 2, 6, 7] = out300 := by decide +kernel

def out301 : List Schedule := []

theorem checked301 : fastSearch 6 11 [0, 4, 5, 3, 1, 2, 6, 7] = out301 := by decide +kernel

def out302 : List Schedule := []

theorem checked302 : fastSearch 6 11 [0, 4, 5, 3, 1, 6, 2, 7] = out302 := by decide +kernel

def out303 : List Schedule := []

theorem checked303 : fastSearch 6 11 [0, 4, 5, 3, 1, 2, 7, 6] = out303 := by decide +kernel

def out304 : List Schedule := []

theorem checked304 : fastSearch 6 11 [0, 4, 1, 3, 5, 7, 6, 2] = out304 := by decide +kernel

def out305 : List Schedule := []

theorem checked305 : fastSearch 6 11 [4, 0, 3, 1, 5, 7, 6, 2] = out305 := by decide +kernel

def out306 : List Schedule := []

theorem checked306 : fastSearch 6 11 [4, 0, 1, 5, 3, 7, 6, 2] = out306 := by decide +kernel

def out307 : List Schedule := []

theorem checked307 : fastSearch 6 11 [0, 4, 5, 3, 1, 7, 6, 2] = out307 := by decide +kernel

def out308 : List Schedule := []

theorem checked308 : fastSearch 6 11 [4, 0, 5, 3, 1, 7, 6, 2] = out308 := by decide +kernel

theorem next309 : fastNext 6 [0, 4, 1, 3, 5, 2, 6, 7] = [[[0, 4], [1, 3], [5], [2], [6], [7]], [[0, 4], [1], [3, 5], [2], [6], [7]], [[0], [4], [1, 3, 5], [2], [6], [7]], [[0], [4], [1, 3, 5], [2, 6], [7]], [[0], [4], [1, 3, 5], [2], [6, 7]], [[0], [4], [1], [3], [5], [2, 6, 7]], [[0, 4], [1, 3], [5], [2, 6, 7]], [[0, 4], [1], [3, 5], [2, 6, 7]], [[0], [4], [1, 3, 5], [2, 6, 7]], [[0, 4], [1, 3, 5], [2, 6, 7]]] := by decide +kernel

def out310 : List Schedule := []

theorem checked310 : fastSearch 6 12 [4, 1, 0, 3, 2, 6, 5, 7] = out310 := by decide +kernel

def out311 : List Schedule := []

theorem checked311 : fastSearch 6 12 [4, 1, 0, 3, 6, 5, 2, 7] = out311 := by decide +kernel

def out312 : List Schedule := []

theorem checked312 : fastSearch 6 12 [4, 1, 0, 3, 2, 5, 7, 6] = out312 := by decide +kernel

def out313 : List Schedule := []

theorem checked313 : fastSearch 6 12 [0, 1, 4, 3, 2, 7, 6, 5] = out313 := by decide +kernel

def out314 : List Schedule := []

theorem checked314 : fastSearch 6 12 [4, 1, 0, 3, 2, 7, 6, 5] = out314 := by decide +kernel

def out315 : List Schedule := []

theorem checked315 : fastSearch 6 12 [1, 0, 4, 3, 7, 6, 5, 2] = out315 := by decide +kernel

def out316 : List Schedule := []

theorem checked316 : fastSearch 6 12 [0, 4, 1, 3, 7, 6, 5, 2] = out316 := by decide +kernel

def out317 : List Schedule := []

theorem checked317 : fastSearch 6 12 [4, 1, 0, 3, 7, 6, 5, 2] = out317 := by decide +kernel

theorem next318 : fastNext 6 [0, 1, 4, 3, 2, 5, 6, 7] = [[[0, 1, 4], [3], [2], [5], [6], [7]], [[0, 1], [4], [3], [2, 5], [6], [7]], [[0], [1, 4], [3], [2, 5], [6], [7]], [[0, 1, 4], [3], [2], [5, 6], [7]], [[0, 1, 4], [3], [2, 5, 6], [7]], [[0, 1, 4], [3], [2], [5], [6, 7]], [[0], [1], [4], [3], [2], [5, 6, 7]], [[0, 1, 4], [3], [2], [5, 6, 7]], [[0, 1], [4], [3], [2, 5, 6, 7]], [[0], [1, 4], [3], [2, 5, 6, 7]], [[0, 1, 4], [3], [2, 5, 6, 7]]] := by decide +kernel

def out319 : List Schedule := []

theorem checked319 : fastSearch 6 13 [4, 3, 2, 1, 0, 5, 6, 7] = out319 := by decide +kernel

end MarkedDeterminantCoverage6
