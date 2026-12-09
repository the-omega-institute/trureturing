/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction15
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction15.checked300
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out300 : List Schedule := []

theorem checked300 : fastSearch 7 10 [2, 1, 4, 5, 0, 6, 3, 7] = out300 := by decide +kernel

def out301 : List Schedule := []

theorem checked301 : fastSearch 7 10 [2, 4, 1, 5, 0, 7, 6, 3] = out301 := by decide +kernel

theorem next302 : fastNext 7 [2, 1, 4, 0, 5, 3, 6, 7] = [[[2], [1, 4], [0, 5], [3], [6], [7]], [[2], [1, 4], [0], [5], [3, 6], [7]], [[2], [1], [4], [0, 5], [3, 6], [7]], [[2], [1, 4], [0, 5], [3, 6, 7]]] := by decide +kernel

def out303 : List Schedule := []

theorem checked303 : fastSearch 7 11 [2, 1, 0, 5, 4, 3, 6, 7] = out303 := by decide +kernel

def out304 : List Schedule := []

theorem checked304 : fastSearch 7 10 [5, 2, 1, 4, 0, 3, 6, 7] = out304 := by decide +kernel

def out305 : List Schedule := []

theorem checked305 : fastSearch 7 10 [2, 1, 5, 4, 3, 0, 6, 7] = out305 := by decide +kernel

def out306 : List Schedule := []

theorem checked306 : fastSearch 7 10 [1, 5, 2, 4, 3, 0, 6, 7] = out306 := by decide +kernel

def out307 : List Schedule := []

theorem checked307 : fastSearch 7 10 [2, 1, 5, 4, 0, 6, 3, 7] = out307 := by decide +kernel

def out308 : List Schedule := []

theorem checked308 : fastSearch 7 10 [1, 5, 2, 4, 0, 6, 3, 7] = out308 := by decide +kernel

def out309 : List Schedule := []

theorem checked309 : fastSearch 7 10 [1, 2, 5, 4, 6, 3, 0, 7] = out309 := by decide +kernel

def out310 : List Schedule := []

theorem checked310 : fastSearch 7 10 [5, 2, 1, 4, 6, 3, 0, 7] = out310 := by decide +kernel

def out311 : List Schedule := []

theorem checked311 : fastSearch 7 10 [5, 2, 1, 4, 0, 3, 7, 6] = out311 := by decide +kernel

def out312 : List Schedule := []

theorem checked312 : fastSearch 7 10 [5, 2, 1, 4, 0, 7, 6, 3] = out312 := by decide +kernel

def out313 : List Schedule := []

theorem checked313 : fastSearch 7 10 [2, 1, 5, 4, 7, 6, 3, 0] = out313 := by decide +kernel

def out314 : List Schedule := []

theorem checked314 : fastSearch 7 10 [1, 5, 2, 4, 7, 6, 3, 0] = out314 := by decide +kernel

def out315 : List Schedule := []

theorem checked315 : fastSearch 7 10 [5, 2, 1, 4, 7, 6, 3, 0] = out315 := by decide +kernel

theorem next316 : fastNext 7 [1, 2, 5, 4, 0, 3, 6, 7] = [[[1, 2, 5], [4], [0], [3], [6], [7]], [[1, 2], [5], [4], [0, 3], [6], [7]], [[1], [2, 5], [4], [0, 3], [6], [7]], [[1, 2], [5], [4], [0], [3, 6], [7]], [[1], [2, 5], [4], [0], [3, 6], [7]], [[1], [2], [5], [4], [0, 3, 6], [7]], [[1, 2, 5], [4], [0, 3, 6], [7]], [[1, 2, 5], [4], [0], [3], [6, 7]], [[1, 2, 5], [4], [0], [3, 6, 7]], [[1, 2], [5], [4], [0, 3, 6, 7]], [[1], [2, 5], [4], [0, 3, 6, 7]], [[1, 2, 5], [4], [0, 3, 6, 7]]] := by decide +kernel

def out317 : List Schedule := []

theorem checked317 : fastSearch 7 11 [2, 1, 0, 4, 5, 6, 3, 7] = out317 := by decide +kernel

def out318 : List Schedule := []

theorem checked318 : fastSearch 7 10 [4, 2, 1, 0, 5, 6, 3, 7] = out318 := by decide +kernel

def out319 : List Schedule := []

theorem checked319 : fastSearch 7 9 [4, 1, 5, 2, 0, 6, 3, 7] = out319 := by decide +kernel

end MarkedDeterminantCoverage7
