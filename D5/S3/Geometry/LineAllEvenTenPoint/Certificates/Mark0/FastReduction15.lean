/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction15
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction15.checked300
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out300 : List Schedule := []

theorem checked300 : fastSearch 0 10 [2, 0, 3, 6, 5, 7, 4, 1] = out300 := by decide +kernel

def out301 : List Schedule := []

theorem checked301 : fastSearch 0 10 [3, 2, 0, 6, 5, 7, 4, 1] = out301 := by decide +kernel

def out302 : List Schedule := []

theorem checked302 : fastSearch 0 10 [0, 6, 3, 2, 5, 7, 4, 1] = out302 := by decide +kernel

def out303 : List Schedule := []

theorem checked303 : fastSearch 0 10 [6, 3, 2, 0, 5, 7, 4, 1] = out303 := by decide +kernel

theorem next304 : fastNext 0 [0, 2, 3, 6, 5, 1, 4, 7] = [[[0], [2, 3, 6], [5], [1], [4], [7]], [[0], [2, 3], [6], [5], [1, 4], [7]], [[0], [2], [3, 6], [5], [1, 4], [7]], [[0, 2, 3, 6], [5], [1, 4], [7]], [[0], [2, 3], [6], [5], [1], [4, 7]], [[0], [2], [3, 6], [5], [1], [4, 7]], [[0, 2, 3, 6], [5], [1], [4, 7]], [[0], [2], [3], [6], [5], [1, 4, 7]], [[0, 2], [3], [6], [5], [1, 4, 7]], [[0, 2, 3], [6], [5], [1, 4, 7]], [[0], [2, 3, 6], [5], [1, 4, 7]], [[0, 2, 3, 6], [5], [1, 4, 7]]] := by decide +kernel

def out305 : List Schedule := []

theorem checked305 : fastSearch 0 11 [2, 0, 3, 6, 5, 1, 4, 7] = out305 := by decide +kernel

def out306 : List Schedule := []

theorem checked306 : fastSearch 0 11 [3, 2, 0, 6, 5, 1, 4, 7] = out306 := by decide +kernel

def out307 : List Schedule := []

theorem checked307 : fastSearch 0 11 [0, 3, 2, 1, 5, 6, 7, 4] = out307 := by decide +kernel

def out308 : List Schedule := []

theorem checked308 : fastSearch 0 10 [0, 5, 3, 2, 1, 6, 7, 4] = out308 := by decide +kernel

def out309 : List Schedule := []

theorem checked309 : fastSearch 0 9 [0, 5, 2, 6, 3, 1, 7, 4] = out309 := by decide +kernel

def out310 : List Schedule := []

theorem checked310 : fastSearch 0 9 [0, 5, 2, 3, 6, 7, 1, 4] = out310 := by decide +kernel

def out311 : List Schedule := []

theorem checked311 : fastSearch 0 9 [0, 2, 5, 6, 3, 7, 1, 4] = out311 := by decide +kernel

def out312 : List Schedule := []

theorem checked312 : fastSearch 0 9 [5, 2, 0, 6, 3, 7, 1, 4] = out312 := by decide +kernel

theorem next313 : fastNext 0 [0, 2, 5, 3, 6, 1, 7, 4] = [[[0], [2, 5], [3, 6], [1], [7], [4]], [[0], [2, 5], [3], [6], [1, 7], [4]], [[0], [2], [5], [3, 6], [1, 7], [4]], [[0, 2, 5], [3, 6], [1, 7], [4]]] := by decide +kernel

def out314 : List Schedule := []

theorem checked314 : fastSearch 0 10 [5, 3, 2, 0, 6, 1, 7, 4] = out314 := by decide +kernel

def out315 : List Schedule := []

theorem checked315 : fastSearch 0 10 [0, 3, 2, 5, 1, 7, 6, 4] = out315 := by decide +kernel

def out316 : List Schedule := []

theorem checked316 : fastSearch 0 10 [0, 2, 5, 3, 1, 7, 6, 4] = out316 := by decide +kernel

def out317 : List Schedule := []

theorem checked317 : fastSearch 0 10 [5, 3, 2, 0, 1, 7, 6, 4] = out317 := by decide +kernel

def out318 : List Schedule := []

theorem checked318 : fastSearch 0 10 [0, 2, 3, 5, 7, 6, 1, 4] = out318 := by decide +kernel

def out319 : List Schedule := []

theorem checked319 : fastSearch 0 10 [2, 0, 3, 5, 7, 6, 1, 4] = out319 := by decide +kernel

end MarkedDeterminantCoverage0
