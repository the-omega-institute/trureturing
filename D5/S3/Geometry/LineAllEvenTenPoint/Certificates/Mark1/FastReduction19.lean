/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction19
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction19.next380
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next380 : fastNext 1 [1, 4, 0, 6, 7, 2, 3, 5] = [[[1], [4], [0, 6, 7], [2], [3], [5]], [[1, 4], [0, 6, 7], [2], [3], [5]], [[1], [4], [0, 6], [7], [2, 3], [5]], [[1], [4], [0], [6, 7], [2, 3], [5]], [[1], [4], [0, 6], [7], [2], [3, 5]], [[1], [4], [0], [6, 7], [2], [3, 5]], [[1], [4], [0], [6], [7], [2, 3, 5]], [[1, 4], [0], [6], [7], [2, 3, 5]], [[1], [4], [0, 6, 7], [2, 3, 5]], [[1, 4], [0, 6, 7], [2, 3, 5]]] := by decide +kernel

def out381 : List Schedule := []

theorem checked381 : fastSearch 1 10 [1, 0, 6, 4, 7, 2, 3, 5] = out381 := by decide +kernel

def out382 : List Schedule := []

theorem checked382 : fastSearch 1 10 [1, 0, 6, 4, 2, 7, 5, 3] = out382 := by decide +kernel

def out383 : List Schedule := []

theorem checked383 : fastSearch 1 10 [1, 0, 4, 6, 7, 2, 5, 3] = out383 := by decide +kernel

def out384 : List Schedule := []

theorem checked384 : fastSearch 1 10 [1, 6, 4, 0, 7, 2, 5, 3] = out384 := by decide +kernel

theorem next385 : fastNext 1 [1, 0, 4, 6, 2, 7, 3, 5] = [[[1], [0, 4, 6], [2], [7], [3], [5]], [[1], [0, 4], [6], [2, 7], [3], [5]], [[1], [0], [4, 6], [2, 7], [3], [5]], [[1], [0, 4], [6], [2], [7], [3, 5]], [[1], [0], [4, 6], [2], [7], [3, 5]], [[1], [0], [4], [6], [2, 7], [3, 5]], [[1], [0, 4, 6], [2, 7], [3, 5]]] := by decide +kernel

theorem next386 : fastNext 1 [1, 0, 4, 2, 6, 3, 7, 5] = [[[1], [0, 4], [2, 6], [3], [7], [5]], [[1], [0, 4], [2], [6], [3, 7], [5]], [[1], [0], [4], [2, 6], [3, 7], [5]]] := by decide +kernel

def out387 : List Schedule := []

theorem checked387 : fastSearch 1 12 [0, 4, 2, 1, 6, 3, 7, 5] = out387 := by decide +kernel

def out388 : List Schedule := []

theorem checked388 : fastSearch 1 12 [4, 2, 1, 0, 6, 3, 7, 5] = out388 := by decide +kernel

theorem next389 : fastNext 1 [0, 1, 2, 4, 3, 6, 5, 7] = [[[0, 1, 2], [4], [3], [6], [5], [7]], [[0], [1], [2, 4], [3, 6], [5], [7]], [[0, 1, 2, 4], [3, 6], [5], [7]], [[0], [1], [2, 4], [3], [6], [5, 7]], [[0, 1, 2, 4], [3], [6], [5, 7]], [[0], [1], [2], [4], [3, 6], [5, 7]], [[0, 1, 2], [4], [3, 6], [5, 7]], [[0, 1], [2, 4], [3, 6], [5, 7]], [[0], [1, 2, 4], [3, 6], [5, 7]], [[0, 1, 2, 4], [3, 6], [5, 7]]] := by decide +kernel

def out390 : List Schedule := []

theorem checked390 : fastSearch 1 13 [2, 1, 0, 4, 3, 6, 5, 7] = out390 := by decide +kernel

def out391 : List Schedule := []

theorem checked391 : fastSearch 1 13 [0, 4, 3, 2, 1, 6, 5, 7] = out391 := by decide +kernel

def out392 : List Schedule := []

theorem checked392 : fastSearch 1 13 [4, 3, 2, 1, 0, 6, 5, 7] = out392 := by decide +kernel

def out393 : List Schedule := []

theorem checked393 : fastSearch 1 12 [0, 1, 6, 3, 2, 5, 4, 7] = out393 := by decide +kernel

def out394 : List Schedule := []

theorem checked394 : fastSearch 1 11 [1, 6, 0, 3, 5, 2, 4, 7] = out394 := by decide +kernel

def out395 : List Schedule := []

theorem checked395 : fastSearch 1 11 [1, 6, 0, 3, 2, 5, 7, 4] = out395 := by decide +kernel

def out396 : List Schedule := []

theorem checked396 : fastSearch 1 11 [1, 0, 6, 3, 5, 2, 7, 4] = out396 := by decide +kernel

theorem next397 : fastNext 1 [1, 0, 6, 3, 2, 5, 4, 7] = [[[1], [0, 6], [3], [2, 5], [4], [7]], [[1], [0, 6], [3], [2], [5], [4, 7]], [[1], [0], [6], [3], [2, 5], [4, 7]]] := by decide +kernel

def out398 : List Schedule := []

theorem checked398 : fastSearch 1 12 [6, 3, 2, 1, 0, 5, 4, 7] = out398 := by decide +kernel

def out399 : List Schedule := []

theorem checked399 : fastSearch 1 12 [0, 1, 3, 2, 6, 5, 7, 4] = out399 := by decide +kernel

end MarkedDeterminantCoverage1
