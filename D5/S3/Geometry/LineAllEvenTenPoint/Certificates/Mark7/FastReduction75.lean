/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction75
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction75.checked1500
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1500 : List Schedule := []

theorem checked1500 : fastSearch 7 9 [4, 3, 0, 6, 1, 5, 7, 2] = out1500 := by decide +kernel

def out1501 : List Schedule := []

theorem checked1501 : fastSearch 7 9 [0, 6, 4, 3, 1, 5, 7, 2] = out1501 := by decide +kernel

def out1502 : List Schedule := []

theorem checked1502 : fastSearch 7 9 [6, 4, 3, 0, 1, 5, 7, 2] = out1502 := by decide +kernel

def out1503 : List Schedule := []

theorem checked1503 : fastSearch 7 9 [3, 0, 6, 4, 5, 1, 7, 2] = out1503 := by decide +kernel

def out1504 : List Schedule := []

theorem checked1504 : fastSearch 7 9 [6, 4, 3, 0, 5, 1, 7, 2] = out1504 := by decide +kernel

theorem next1505 : fastNext 7 [0, 3, 4, 6, 1, 5, 2, 7] = [[[0, 3, 4], [6], [1], [5], [2], [7]], [[0, 3], [4, 6], [1], [5], [2], [7]], [[0], [3, 4, 6], [1], [5], [2], [7]], [[0, 3], [4], [6], [1, 5], [2], [7]], [[0], [3, 4], [6], [1, 5], [2], [7]], [[0], [3], [4, 6], [1, 5], [2], [7]], [[0, 3, 4], [6], [1], [5], [2, 7]], [[0], [3, 4, 6], [1], [5], [2, 7]], [[0, 3, 4, 6], [1], [5], [2, 7]], [[0, 3], [4, 6], [1, 5], [2, 7]], [[0, 3, 4, 6], [1, 5], [2, 7]]] := by decide +kernel

def out1506 : List Schedule := []

theorem checked1506 : fastSearch 7 10 [4, 3, 0, 6, 1, 5, 2, 7] = out1506 := by decide +kernel

def out1507 : List Schedule := []

theorem checked1507 : fastSearch 7 10 [4, 3, 0, 1, 6, 2, 7, 5] = out1507 := by decide +kernel

def out1508 : List Schedule := []

theorem checked1508 : fastSearch 7 10 [4, 3, 0, 1, 6, 7, 5, 2] = out1508 := by decide +kernel

def out1509 : List Schedule := []

theorem checked1509 : fastSearch 7 10 [3, 0, 4, 6, 1, 7, 5, 2] = out1509 := by decide +kernel

def out1510 : List Schedule := []

theorem checked1510 : fastSearch 7 10 [0, 4, 3, 6, 1, 7, 5, 2] = out1510 := by decide +kernel

def out1511 : List Schedule := []

theorem checked1511 : fastSearch 7 10 [4, 3, 0, 6, 1, 7, 5, 2] = out1511 := by decide +kernel

theorem next1512 : fastNext 7 [0, 3, 4, 1, 6, 2, 5, 7] = [[[0, 3, 4], [1], [6], [2], [5], [7]], [[0, 3], [4], [1, 6], [2], [5], [7]], [[0], [3, 4], [1, 6], [2], [5], [7]], [[0, 3], [4], [1], [6], [2, 5], [7]], [[0], [3, 4], [1], [6], [2, 5], [7]], [[0], [3], [4], [1, 6], [2, 5], [7]], [[0, 3, 4], [1, 6], [2, 5], [7]], [[0, 3, 4], [1], [6], [2], [5, 7]], [[0, 3, 4], [1], [6], [2, 5, 7]], [[0, 3], [4], [1, 6], [2, 5, 7]], [[0], [3, 4], [1, 6], [2, 5, 7]], [[0, 3, 4], [1, 6], [2, 5, 7]]] := by decide +kernel

def out1513 : List Schedule := []

theorem checked1513 : fastSearch 7 11 [3, 0, 4, 1, 6, 2, 7, 5] = out1513 := by decide +kernel

theorem next1514 : fastNext 7 [0, 3, 1, 4, 2, 6, 5, 7] = [[[0, 3], [1, 4], [2], [6], [5], [7]], [[0, 3], [1], [4], [2, 6], [5], [7]], [[0], [3], [1, 4], [2, 6], [5], [7]], [[0, 3], [1, 4], [2, 6], [5, 7]]] := by decide +kernel

def out1515 : List Schedule := []

theorem checked1515 : fastSearch 7 11 [3, 0, 2, 1, 6, 4, 5, 7] = out1515 := by decide +kernel

def out1516 : List Schedule := []

theorem checked1516 : fastSearch 7 10 [3, 6, 1, 0, 2, 4, 5, 7] = out1516 := by decide +kernel

def out1517 : List Schedule := []

theorem checked1517 : fastSearch 7 9 [3, 6, 0, 4, 1, 2, 5, 7] = out1517 := by decide +kernel

def out1518 : List Schedule := []

theorem checked1518 : fastSearch 7 9 [3, 6, 0, 1, 4, 5, 2, 7] = out1518 := by decide +kernel

def out1519 : List Schedule := []

theorem checked1519 : fastSearch 7 9 [3, 6, 0, 4, 1, 7, 5, 2] = out1519 := by decide +kernel

end MarkedDeterminantCoverage7
