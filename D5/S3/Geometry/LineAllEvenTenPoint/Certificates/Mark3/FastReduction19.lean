/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction19
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction19.checked380
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out380 : List Schedule := [[[[2], [5], [0, 3, 7], [1], [6], [4]], [[2], [5, 7], [3], [0], [1, 6], [4]], [[2, 7], [5], [3], [0, 6], [1], [4]], [[7], [2], [5], [3, 6], [0, 1, 4]], [[7], [2, 5, 6], [3], [4], [1], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]], [[[2], [5], [0, 3, 7], [1], [6], [4]], [[2], [5], [7], [3], [0, 1, 6], [4]], [[2, 5, 7], [3, 6], [1], [0], [4]], [[7], [5], [2, 6], [3], [1], [0, 4]], [[7], [5, 6], [2], [3], [1, 4], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]]]

theorem checked380 : fastSearch 3 9 [2, 5, 0, 3, 7, 1, 6, 4] = out380 := by decide +kernel

def out381 : List Schedule := []

theorem checked381 : fastSearch 3 9 [5, 2, 3, 0, 7, 1, 6, 4] = out381 := by decide +kernel

theorem next382 : fastNext 3 [2, 5, 0, 3, 1, 7, 4, 6] = [[[2, 5], [0], [3], [1, 7], [4], [6]], [[2, 5], [0], [3], [1], [7], [4, 6]], [[2], [5], [0], [3], [1, 7], [4, 6]], [[2, 5], [0, 3], [1, 7], [4, 6]]] := by decide +kernel

def out383 : List Schedule := [[[[2], [0, 5], [3], [7], [4], [1, 6]], [[2], [5], [0, 3, 7], [4], [6], [1]], [[2, 5], [7], [3], [0, 4], [6], [1]], [[5], [2, 7], [3], [4], [0, 6], [1]], [[5, 7], [2, 3, 4, 6], [0], [1]], [[7], [5, 6], [4], [3], [2], [0, 1]]]]

theorem checked383 : fastSearch 3 10 [2, 0, 5, 3, 7, 4, 1, 6] = out383 := by decide +kernel

theorem next384 : fastNext 3 [2, 0, 5, 3, 1, 4, 7, 6] = [[[2], [0, 5], [3], [1, 4], [7], [6]], [[2], [0, 5], [3], [1], [4, 7], [6]], [[2], [0], [5], [3], [1, 4, 7], [6]]] := by decide +kernel

def out385 : List Schedule := []

theorem checked385 : fastSearch 3 10 [5, 0, 2, 3, 1, 7, 4, 6] = out385 := by decide +kernel

def out386 : List Schedule := [[[[0], [5], [2, 3, 7], [4], [1], [6]], [[0], [5], [7], [3], [2, 4], [1, 6]], [[0, 5, 7], [3, 4], [2], [6], [1]], [[7], [5], [0, 4], [3], [2, 6], [1]], [[7], [5], [4], [0, 3, 6], [2], [1]], [[7], [5], [4, 6], [3], [0, 2], [1]], [[7], [5, 6], [4], [3], [2], [0, 1]]]]

theorem checked386 : fastSearch 3 10 [0, 5, 2, 3, 7, 4, 1, 6] = out386 := by decide +kernel

def out387 : List Schedule := []

theorem checked387 : fastSearch 3 10 [0, 5, 3, 2, 7, 4, 1, 6] = out387 := by decide +kernel

theorem next388 : fastNext 3 [0, 5, 2, 3, 1, 4, 7, 6] = [[[0, 5], [2], [3], [1, 4], [7], [6]], [[0, 5], [2], [3], [1], [4, 7], [6]], [[0], [5], [2], [3], [1, 4, 7], [6]], [[0], [5], [2, 3], [1, 4, 7], [6]]] := by decide +kernel

def out389 : List Schedule := []

theorem checked389 : fastSearch 3 10 [5, 2, 0, 3, 4, 1, 7, 6] = out389 := by decide +kernel

def out390 : List Schedule := []

theorem checked390 : fastSearch 3 10 [5, 2, 0, 4, 3, 1, 7, 6] = out390 := by decide +kernel

def out391 : List Schedule := []

theorem checked391 : fastSearch 3 10 [2, 0, 5, 3, 4, 7, 1, 6] = out391 := by decide +kernel

def out392 : List Schedule := [[[[0], [5], [2, 3, 4, 7], [1, 6]], [[0, 5, 7], [4], [3], [2], [6], [1]], [[7], [5], [0, 4], [3], [2, 6], [1]], [[7], [5], [4], [0, 3, 6], [2], [1]], [[7], [5], [4, 6], [3], [0, 2], [1]], [[7], [5, 6], [4], [3], [2], [0, 1]]], [[[0, 5], [2, 3, 4, 7], [1, 6]], [[5], [0, 7], [4], [3], [2, 6], [1]], [[5, 7], [0, 4], [3], [6], [2], [1]], [[7], [5], [4], [0, 3, 6], [2], [1]], [[7], [5], [4, 6], [3], [0, 2], [1]], [[7], [5, 6], [4], [3], [2], [0, 1]]]]

theorem checked392 : fastSearch 3 10 [0, 5, 2, 3, 4, 7, 1, 6] = out392 := by decide +kernel

theorem next393 : fastNext 3 [0, 2, 5, 3, 4, 1, 7, 6] = [[[0, 2, 5], [3], [4], [1], [7], [6]], [[0, 2, 5], [3, 4], [1], [7], [6]], [[0, 2], [5], [3], [4], [1, 7], [6]], [[0], [2, 5], [3], [4], [1, 7], [6]]] := by decide +kernel

def out394 : List Schedule := []

theorem checked394 : fastSearch 3 11 [5, 2, 0, 3, 4, 1, 7, 6] = out394 := by decide +kernel

def out395 : List Schedule := [[[[0, 2], [5], [3], [1, 7], [6], [4]], [[2], [0, 5], [3], [7], [1, 6], [4]], [[2], [5], [0, 3, 7], [6], [1], [4]], [[2], [5], [7], [3], [0, 6], [1, 4]], [[2, 5, 7], [3, 6], [0], [4], [1]], [[7], [5], [2, 6], [3], [0, 4], [1]], [[7], [5], [6], [2, 3, 4], [0], [1]], [[7], [5, 6], [4], [3], [2], [0, 1]]], [[[0, 2], [5], [3], [1, 7], [6], [4]], [[2], [0, 5], [3], [7], [1, 6], [4]], [[2], [5], [0, 3, 7], [6], [1], [4]], [[2], [5], [7], [3], [0, 6], [1, 4]], [[2, 5, 7], [3, 6], [0], [4], [1]], [[7], [5], [2, 6], [3], [0, 4], [1]], [[7], [5, 6], [2], [3], [4], [0, 1]], [[7], [6], [5], [2, 3, 4], [1], [0]]], [[[0, 2], [5], [3], [1, 7], [6], [4]], [[2], [0, 5], [3], [7], [1, 6], [4]], [[2], [5], [0, 3, 7], [6], [1], [4]], [[2], [5], [7], [3], [0, 6], [1, 4]], [[2, 5, 7], [3, 6], [0], [4], [1]], [[7], [5], [2, 6], [3], [0, 4], [1]], [[7], [5, 6], [2, 3, 4], [0, 1]]]]

theorem checked395 : fastSearch 3 11 [0, 2, 5, 3, 1, 7, 6, 4] = out395 := by decide +kernel

def out396 : List Schedule := []

theorem checked396 : fastSearch 3 11 [5, 2, 0, 3, 1, 7, 6, 4] = out396 := by decide +kernel

def out397 : List Schedule := []

theorem checked397 : fastSearch 3 11 [5, 2, 0, 3, 7, 6, 4, 1] = out397 := by decide +kernel

theorem next398 : fastNext 3 [0, 2, 5, 3, 1, 4, 6, 7] = [[[0, 2, 5], [3], [1], [4], [6], [7]], [[0, 2], [5], [3], [1, 4], [6], [7]], [[0], [2, 5], [3], [1, 4], [6], [7]], [[0, 2], [5], [3], [1], [4, 6], [7]], [[0], [2, 5], [3], [1], [4, 6], [7]], [[0], [2], [5], [3], [1, 4, 6], [7]], [[0, 2, 5], [3], [1, 4, 6], [7]], [[0, 2], [5], [3], [1], [4], [6, 7]], [[0], [2, 5], [3], [1], [4], [6, 7]], [[0], [2], [5], [3], [1, 4], [6, 7]], [[0, 2, 5], [3], [1, 4], [6, 7]], [[0], [2], [5], [3], [1], [4, 6, 7]], [[0, 2, 5], [3], [1], [4, 6, 7]], [[0, 2, 5], [3], [1, 4, 6, 7]]] := by decide +kernel

def out399 : List Schedule := []

theorem checked399 : fastSearch 3 11 [2, 6, 5, 3, 1, 0, 4, 7] = out399 := by decide +kernel

end MarkedDeterminantCoverage3
