/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction15
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction15.checked300
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out300 : List Schedule := []

theorem checked300 : fastSearch 1 11 [4, 1, 0, 6, 3, 2, 7, 5] = out300 := by decide +kernel

def out301 : List Schedule := []

theorem checked301 : fastSearch 1 11 [4, 1, 0, 3, 2, 7, 6, 5] = out301 := by decide +kernel

def out302 : List Schedule := []

theorem checked302 : fastSearch 1 11 [0, 1, 4, 2, 7, 6, 3, 5] = out302 := by decide +kernel

def out303 : List Schedule := []

theorem checked303 : fastSearch 1 11 [1, 0, 4, 2, 7, 6, 3, 5] = out303 := by decide +kernel

def out304 : List Schedule := []

theorem checked304 : fastSearch 1 11 [0, 4, 1, 2, 7, 6, 3, 5] = out304 := by decide +kernel

def out305 : List Schedule := []

theorem checked305 : fastSearch 1 11 [4, 1, 0, 2, 7, 6, 3, 5] = out305 := by decide +kernel

def out306 : List Schedule := []

theorem checked306 : fastSearch 1 11 [1, 0, 4, 7, 6, 3, 2, 5] = out306 := by decide +kernel

def out307 : List Schedule := []

theorem checked307 : fastSearch 1 11 [0, 4, 1, 7, 6, 3, 2, 5] = out307 := by decide +kernel

def out308 : List Schedule := []

theorem checked308 : fastSearch 1 11 [4, 1, 0, 7, 6, 3, 2, 5] = out308 := by decide +kernel

theorem next309 : fastNext 1 [0, 1, 4, 2, 3, 6, 7, 5] = [[[0, 1, 4], [2], [3], [6], [7], [5]], [[0], [1], [4], [2, 3, 6], [7], [5]], [[0, 1], [4], [2, 3, 6], [7], [5]], [[0], [1, 4], [2, 3, 6], [7], [5]], [[0, 1, 4], [2, 3, 6], [7], [5]], [[0], [1], [4], [2, 3], [6, 7], [5]], [[0, 1, 4], [2, 3], [6, 7], [5]], [[0], [1], [4], [2], [3, 6, 7], [5]], [[0, 1], [4], [2], [3, 6, 7], [5]], [[0], [1, 4], [2], [3, 6, 7], [5]], [[0, 1, 4], [2], [3, 6, 7], [5]], [[0, 1], [4], [2, 3, 6, 7], [5]], [[0], [1, 4], [2, 3, 6, 7], [5]], [[0, 1, 4], [2, 3, 6, 7], [5]]] := by decide +kernel

def out310 : List Schedule := []

theorem checked310 : fastSearch 1 12 [4, 2, 1, 0, 3, 6, 7, 5] = out310 := by decide +kernel

def out311 : List Schedule := []

theorem checked311 : fastSearch 1 11 [2, 1, 0, 4, 6, 3, 7, 5] = out311 := by decide +kernel

def out312 : List Schedule := []

theorem checked312 : fastSearch 1 11 [0, 1, 6, 4, 2, 3, 7, 5] = out312 := by decide +kernel

def out313 : List Schedule := []

theorem checked313 : fastSearch 1 11 [1, 0, 6, 4, 2, 3, 7, 5] = out313 := by decide +kernel

def out314 : List Schedule := []

theorem checked314 : fastSearch 1 11 [6, 4, 2, 1, 0, 3, 7, 5] = out314 := by decide +kernel

def out315 : List Schedule := []

theorem checked315 : fastSearch 1 10 [4, 1, 0, 2, 6, 7, 3, 5] = out315 := by decide +kernel

def out316 : List Schedule := []

theorem checked316 : fastSearch 1 10 [0, 1, 4, 7, 6, 2, 3, 5] = out316 := by decide +kernel

def out317 : List Schedule := []

theorem checked317 : fastSearch 1 10 [1, 0, 4, 7, 6, 2, 3, 5] = out317 := by decide +kernel

def out318 : List Schedule := []

theorem checked318 : fastSearch 1 10 [0, 4, 1, 7, 6, 2, 3, 5] = out318 := by decide +kernel

def out319 : List Schedule := []

theorem checked319 : fastSearch 1 10 [4, 1, 0, 7, 6, 2, 3, 5] = out319 := by decide +kernel

end MarkedDeterminantCoverage1
