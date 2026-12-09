/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction19
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction19.checked380
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out380 : List Schedule := []

theorem checked380 : fastSearch 2 11 [2, 1, 6, 0, 3, 7, 5, 4] = out380 := by decide +kernel

theorem next381 : fastNext 2 [2, 1, 0, 6, 3, 5, 7, 4] = [[[2], [1], [0, 6], [3, 5], [7], [4]], [[2], [1], [0, 6], [3], [5, 7], [4]], [[2], [1], [0], [6], [3, 5, 7], [4]]] := by decide +kernel

def out382 : List Schedule := []

theorem checked382 : fastSearch 2 12 [1, 0, 6, 3, 2, 5, 7, 4] = out382 := by decide +kernel

def out383 : List Schedule := []

theorem checked383 : fastSearch 2 12 [0, 6, 3, 2, 1, 5, 7, 4] = out383 := by decide +kernel

def out384 : List Schedule := []

theorem checked384 : fastSearch 2 12 [6, 3, 2, 1, 0, 5, 7, 4] = out384 := by decide +kernel

theorem next385 : fastNext 2 [0, 1, 2, 3, 6, 5, 4, 7] = [[[0], [1, 2, 3], [6], [5], [4], [7]], [[0, 1], [2], [3, 6], [5], [4], [7]], [[0, 1, 2, 3, 6], [5], [4], [7]], [[0, 1], [2], [3], [6], [5], [4, 7]], [[0, 1, 2, 3], [6], [5], [4, 7]], [[0], [1], [2], [3, 6], [5], [4, 7]], [[0, 1, 2], [3, 6], [5], [4, 7]], [[0, 1], [2, 3, 6], [5], [4, 7]], [[0], [1, 2, 3, 6], [5], [4, 7]], [[0, 1, 2, 3, 6], [5], [4, 7]]] := by decide +kernel

def out386 : List Schedule := []

theorem checked386 : fastSearch 2 12 [0, 2, 6, 3, 1, 5, 4, 7] = out386 := by decide +kernel

def out387 : List Schedule := []

theorem checked387 : fastSearch 2 11 [2, 6, 0, 3, 5, 1, 4, 7] = out387 := by decide +kernel

def out388 : List Schedule := []

theorem checked388 : fastSearch 2 11 [2, 6, 0, 3, 1, 5, 7, 4] = out388 := by decide +kernel

def out389 : List Schedule := []

theorem checked389 : fastSearch 2 11 [2, 0, 6, 3, 5, 1, 7, 4] = out389 := by decide +kernel

theorem next390 : fastNext 2 [2, 0, 6, 3, 1, 5, 4, 7] = [[[2], [0, 6], [3], [1, 5], [4], [7]], [[2], [0, 6], [3], [1], [5], [4, 7]], [[2], [0], [6], [3], [1, 5], [4, 7]]] := by decide +kernel

def out391 : List Schedule := []

theorem checked391 : fastSearch 2 12 [0, 2, 3, 1, 6, 5, 7, 4] = out391 := by decide +kernel

def out392 : List Schedule := []

theorem checked392 : fastSearch 2 11 [0, 2, 6, 1, 5, 3, 7, 4] = out392 := by decide +kernel

def out393 : List Schedule := []

theorem checked393 : fastSearch 2 11 [0, 2, 6, 1, 3, 7, 5, 4] = out393 := by decide +kernel

def out394 : List Schedule := []

theorem checked394 : fastSearch 2 11 [2, 0, 1, 6, 7, 5, 3, 4] = out394 := by decide +kernel

theorem next395 : fastNext 2 [0, 2, 1, 6, 3, 5, 7, 4] = [[[0], [2], [1, 6], [3, 5], [7], [4]], [[0], [2], [1, 6], [3], [5, 7], [4]], [[0], [2], [1], [6], [3, 5, 7], [4]], [[0, 2], [1], [6], [3, 5, 7], [4]]] := by decide +kernel

theorem next396 : fastNext 2 [0, 2, 1, 3, 6, 5, 4, 7] = [[[0], [2], [1, 3, 6], [5], [4], [7]], [[0, 2], [1, 3, 6], [5], [4], [7]], [[0], [2], [1, 3], [6], [5], [4, 7]], [[0], [2], [1], [3, 6], [5], [4, 7]]] := by decide +kernel

def out397 : List Schedule := []

theorem checked397 : fastSearch 2 12 [2, 1, 6, 3, 0, 5, 4, 7] = out397 := by decide +kernel

def out398 : List Schedule := []

theorem checked398 : fastSearch 2 12 [2, 1, 3, 0, 6, 5, 7, 4] = out398 := by decide +kernel

theorem next399 : fastNext 2 [2, 1, 0, 3, 6, 5, 4, 7] = [[[2], [1], [0, 3, 6], [5], [4], [7]], [[2], [1], [0, 3], [6], [5], [4, 7]], [[2], [1], [0], [3, 6], [5], [4, 7]]] := by decide +kernel

end MarkedDeterminantCoverage2
