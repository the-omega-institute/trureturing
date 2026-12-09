/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction19
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction19.checked380
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out380 : List Schedule := []

theorem checked380 : fastSearch 7 10 [1, 4, 5, 2, 0, 6, 7, 3] = out380 := by decide +kernel

def out381 : List Schedule := []

theorem checked381 : fastSearch 7 10 [4, 1, 2, 0, 6, 5, 7, 3] = out381 := by decide +kernel

def out382 : List Schedule := []

theorem checked382 : fastSearch 7 10 [1, 4, 0, 6, 5, 2, 7, 3] = out382 := by decide +kernel

def out383 : List Schedule := []

theorem checked383 : fastSearch 7 10 [1, 4, 6, 5, 2, 0, 7, 3] = out383 := by decide +kernel

def out384 : List Schedule := []

theorem checked384 : fastSearch 7 10 [4, 1, 6, 5, 2, 0, 7, 3] = out384 := by decide +kernel

theorem next385 : fastNext 7 [1, 4, 0, 2, 5, 6, 3, 7] = [[[1, 4], [0, 2], [5], [6], [3], [7]], [[1, 4], [0], [2, 5], [6], [3], [7]], [[1], [4], [0, 2, 5], [6], [3], [7]], [[1, 4], [0], [2], [5, 6], [3], [7]], [[1], [4], [0, 2], [5, 6], [3], [7]], [[1], [4], [0], [2, 5, 6], [3], [7]], [[1], [4], [0, 2, 5], [6], [3, 7]], [[1, 4], [0, 2], [5, 6], [3, 7]], [[1], [4], [0], [2, 5, 6], [3, 7]], [[1], [4], [0, 2, 5, 6], [3, 7]], [[1, 4], [0, 2, 5, 6], [3, 7]]] := by decide +kernel

def out386 : List Schedule := []

theorem checked386 : fastSearch 7 10 [1, 5, 4, 0, 2, 6, 3, 7] = out386 := by decide +kernel

def out387 : List Schedule := []

theorem checked387 : fastSearch 7 9 [4, 1, 0, 6, 5, 2, 3, 7] = out387 := by decide +kernel

def out388 : List Schedule := []

theorem checked388 : fastSearch 7 9 [1, 4, 6, 5, 0, 2, 3, 7] = out388 := by decide +kernel

def out389 : List Schedule := []

theorem checked389 : fastSearch 7 9 [4, 1, 0, 5, 6, 3, 2, 7] = out389 := by decide +kernel

def out390 : List Schedule := []

theorem checked390 : fastSearch 7 9 [1, 4, 5, 0, 6, 3, 2, 7] = out390 := by decide +kernel

def out391 : List Schedule := []

theorem checked391 : fastSearch 7 9 [1, 4, 0, 6, 5, 3, 2, 7] = out391 := by decide +kernel

def out392 : List Schedule := []

theorem checked392 : fastSearch 7 9 [4, 1, 6, 5, 0, 3, 2, 7] = out392 := by decide +kernel

def out393 : List Schedule := []

theorem checked393 : fastSearch 7 9 [1, 4, 6, 5, 0, 2, 7, 3] = out393 := by decide +kernel

def out394 : List Schedule := []

theorem checked394 : fastSearch 7 9 [4, 1, 5, 0, 6, 7, 3, 2] = out394 := by decide +kernel

def out395 : List Schedule := []

theorem checked395 : fastSearch 7 9 [4, 1, 0, 6, 5, 7, 3, 2] = out395 := by decide +kernel

def out396 : List Schedule := []

theorem checked396 : fastSearch 7 9 [1, 4, 6, 5, 0, 7, 3, 2] = out396 := by decide +kernel

def out397 : List Schedule := []

theorem checked397 : fastSearch 7 9 [4, 1, 6, 5, 0, 7, 3, 2] = out397 := by decide +kernel

theorem next398 : fastNext 7 [1, 4, 0, 5, 6, 2, 3, 7] = [[[1, 4], [0, 5], [6], [2], [3], [7]], [[1, 4], [0], [5, 6], [2], [3], [7]], [[1], [4], [0, 5, 6], [2], [3], [7]], [[1, 4], [0], [5], [6], [2, 3], [7]], [[1], [4], [0, 5], [6], [2, 3], [7]], [[1], [4], [0], [5, 6], [2, 3], [7]], [[1, 4], [0, 5, 6], [2, 3], [7]], [[1], [4], [0, 5, 6], [2], [3, 7]], [[1, 4], [0, 5], [6], [2, 3, 7]], [[1, 4], [0], [5, 6], [2, 3, 7]], [[1], [4], [0, 5, 6], [2, 3, 7]], [[1, 4], [0, 5, 6], [2, 3, 7]]] := by decide +kernel

def out399 : List Schedule := []

theorem checked399 : fastSearch 7 10 [1, 0, 5, 4, 6, 2, 3, 7] = out399 := by decide +kernel

end MarkedDeterminantCoverage7
