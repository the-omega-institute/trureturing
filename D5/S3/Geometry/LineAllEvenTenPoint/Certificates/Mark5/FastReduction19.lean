/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction19
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction19.checked380
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out380 : List Schedule := []

theorem checked380 : fastSearch 5 11 [6, 2, 1, 0, 5, 3, 7, 4] = out380 := by decide +kernel

def out381 : List Schedule := []

theorem checked381 : fastSearch 5 11 [2, 1, 0, 6, 3, 7, 5, 4] = out381 := by decide +kernel

def out382 : List Schedule := []

theorem checked382 : fastSearch 5 11 [0, 6, 2, 1, 3, 7, 5, 4] = out382 := by decide +kernel

def out383 : List Schedule := []

theorem checked383 : fastSearch 5 11 [6, 2, 1, 0, 3, 7, 5, 4] = out383 := by decide +kernel

def out384 : List Schedule := []

theorem checked384 : fastSearch 5 11 [0, 1, 2, 6, 7, 5, 3, 4] = out384 := by decide +kernel

def out385 : List Schedule := []

theorem checked385 : fastSearch 5 11 [2, 1, 0, 6, 7, 5, 3, 4] = out385 := by decide +kernel

def out386 : List Schedule := []

theorem checked386 : fastSearch 5 11 [1, 0, 6, 2, 7, 5, 3, 4] = out386 := by decide +kernel

def out387 : List Schedule := []

theorem checked387 : fastSearch 5 11 [0, 6, 2, 1, 7, 5, 3, 4] = out387 := by decide +kernel

def out388 : List Schedule := []

theorem checked388 : fastSearch 5 11 [6, 2, 1, 0, 7, 5, 3, 4] = out388 := by decide +kernel

theorem next389 : fastNext 5 [0, 1, 2, 6, 3, 5, 7, 4] = [[[0, 1, 2], [6], [3], [5], [7], [4]], [[0, 1], [2, 6], [3], [5], [7], [4]], [[0], [1, 2, 6], [3], [5], [7], [4]], [[0, 1, 2], [6], [3, 5], [7], [4]], [[0], [1, 2, 6], [3, 5], [7], [4]], [[0, 1, 2, 6], [3, 5], [7], [4]], [[0, 1, 2], [6], [3], [5, 7], [4]], [[0], [1, 2, 6], [3], [5, 7], [4]], [[0, 1, 2, 6], [3], [5, 7], [4]], [[0], [1], [2], [6], [3, 5, 7], [4]], [[0, 1, 2], [6], [3, 5, 7], [4]], [[0, 1], [2, 6], [3, 5, 7], [4]], [[0], [1, 2, 6], [3, 5, 7], [4]], [[0, 1, 2, 6], [3, 5, 7], [4]]] := by decide +kernel

def out390 : List Schedule := []

theorem checked390 : fastSearch 5 12 [2, 1, 0, 6, 3, 5, 7, 4] = out390 := by decide +kernel

def out391 : List Schedule := []

theorem checked391 : fastSearch 5 12 [1, 0, 6, 3, 2, 5, 7, 4] = out391 := by decide +kernel

theorem next392 : fastNext 5 [0, 1, 2, 3, 6, 5, 4, 7] = [[[0, 1, 2], [3], [6], [5], [4], [7]], [[0, 1], [2, 3], [6], [5], [4], [7]], [[0], [1, 2, 3], [6], [5], [4], [7]], [[0, 1], [2], [3, 6], [5], [4], [7]], [[0], [1, 2], [3, 6], [5], [4], [7]], [[0], [1], [2, 3, 6], [5], [4], [7]], [[0, 1, 2, 3, 6], [5], [4], [7]], [[0, 1], [2], [3], [6], [5], [4, 7]], [[0], [1, 2], [3], [6], [5], [4, 7]], [[0], [1], [2, 3], [6], [5], [4, 7]], [[0], [1], [2], [3, 6], [5], [4, 7]], [[0, 1, 2], [3, 6], [5], [4, 7]], [[0, 1], [2, 3, 6], [5], [4, 7]]] := by decide +kernel

def out393 : List Schedule := []

theorem checked393 : fastSearch 5 13 [2, 1, 0, 3, 6, 5, 4, 7] = out393 := by decide +kernel

def out394 : List Schedule := []

theorem checked394 : fastSearch 5 12 [1, 3, 0, 6, 2, 5, 4, 7] = out394 := by decide +kernel

def out395 : List Schedule := []

theorem checked395 : fastSearch 5 12 [1, 3, 0, 2, 6, 5, 7, 4] = out395 := by decide +kernel

def out396 : List Schedule := []

theorem checked396 : fastSearch 5 12 [1, 0, 3, 6, 2, 5, 7, 4] = out396 := by decide +kernel

theorem next397 : fastNext 5 [1, 0, 3, 2, 6, 5, 4, 7] = [[[1], [0, 3], [2, 6], [5], [4], [7]], [[1], [0, 3], [2], [6], [5], [4, 7]], [[1], [0], [3], [2, 6], [5], [4, 7]]] := by decide +kernel

def out398 : List Schedule := []

theorem checked398 : fastSearch 5 13 [0, 3, 2, 1, 6, 5, 4, 7] = out398 := by decide +kernel

def out399 : List Schedule := []

theorem checked399 : fastSearch 5 13 [3, 2, 1, 0, 6, 5, 4, 7] = out399 := by decide +kernel

end MarkedDeterminantCoverage5
