/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction19
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction19.next380
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next380 : fastNext 6 [2, 0, 3, 1, 5, 4, 6, 7] = [[[2], [0, 3], [1, 5], [4], [6], [7]], [[2], [0], [3], [1], [5], [4, 6, 7]], [[2], [0, 3], [1, 5], [4, 6, 7]]] := by decide +kernel

def out381 : List Schedule := []

theorem checked381 : fastSearch 6 11 [2, 5, 1, 0, 3, 4, 6, 7] = out381 := by decide +kernel

def out382 : List Schedule := []

theorem checked382 : fastSearch 6 11 [2, 0, 5, 1, 4, 3, 6, 7] = out382 := by decide +kernel

def out383 : List Schedule := []

theorem checked383 : fastSearch 6 11 [2, 5, 1, 0, 3, 6, 4, 7] = out383 := by decide +kernel

def out384 : List Schedule := []

theorem checked384 : fastSearch 6 11 [2, 5, 1, 0, 6, 4, 3, 7] = out384 := by decide +kernel

def out385 : List Schedule := []

theorem checked385 : fastSearch 6 11 [2, 5, 1, 0, 3, 4, 7, 6] = out385 := by decide +kernel

def out386 : List Schedule := []

theorem checked386 : fastSearch 6 11 [2, 0, 1, 5, 3, 7, 6, 4] = out386 := by decide +kernel

def out387 : List Schedule := []

theorem checked387 : fastSearch 6 11 [2, 5, 1, 0, 3, 7, 6, 4] = out387 := by decide +kernel

def out388 : List Schedule := []

theorem checked388 : fastSearch 6 11 [2, 0, 5, 1, 7, 6, 4, 3] = out388 := by decide +kernel

def out389 : List Schedule := []

theorem checked389 : fastSearch 6 11 [2, 5, 1, 0, 7, 6, 4, 3] = out389 := by decide +kernel

theorem next390 : fastNext 6 [2, 0, 1, 5, 3, 4, 6, 7] = [[[2], [0, 1, 5], [3], [4], [6], [7]], [[2], [0, 1], [5], [3, 4], [6], [7]], [[2], [0], [1, 5], [3, 4], [6], [7]], [[2], [0, 1, 5], [3], [4, 6], [7]], [[2], [0, 1, 5], [3, 4, 6], [7]], [[2], [0, 1, 5], [3], [4], [6, 7]], [[2], [0], [1], [5], [3], [4, 6, 7]], [[2], [0, 1, 5], [3], [4, 6, 7]], [[2], [0, 1], [5], [3, 4, 6, 7]], [[2], [0], [1, 5], [3, 4, 6, 7]], [[2], [0, 1, 5], [3, 4, 6, 7]]] := by decide +kernel

def out391 : List Schedule := []

theorem checked391 : fastSearch 6 11 [5, 2, 0, 3, 1, 4, 6, 7] = out391 := by decide +kernel

def out392 : List Schedule := []

theorem checked392 : fastSearch 6 11 [2, 0, 5, 3, 4, 1, 6, 7] = out392 := by decide +kernel

def out393 : List Schedule := []

theorem checked393 : fastSearch 6 11 [0, 5, 2, 3, 4, 1, 6, 7] = out393 := by decide +kernel

def out394 : List Schedule := []

theorem checked394 : fastSearch 6 11 [5, 2, 0, 3, 1, 6, 4, 7] = out394 := by decide +kernel

def out395 : List Schedule := []

theorem checked395 : fastSearch 6 11 [5, 2, 0, 3, 6, 4, 1, 7] = out395 := by decide +kernel

def out396 : List Schedule := []

theorem checked396 : fastSearch 6 11 [5, 2, 0, 3, 1, 4, 7, 6] = out396 := by decide +kernel

def out397 : List Schedule := []

theorem checked397 : fastSearch 6 11 [0, 2, 5, 3, 1, 7, 6, 4] = out397 := by decide +kernel

def out398 : List Schedule := []

theorem checked398 : fastSearch 6 11 [5, 2, 0, 3, 1, 7, 6, 4] = out398 := by decide +kernel

def out399 : List Schedule := []

theorem checked399 : fastSearch 6 11 [2, 0, 5, 3, 7, 6, 4, 1] = out399 := by decide +kernel

end MarkedDeterminantCoverage6
