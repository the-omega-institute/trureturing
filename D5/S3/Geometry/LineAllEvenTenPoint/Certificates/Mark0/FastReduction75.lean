/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction75
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction75.checked1500
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1500 : List Schedule := []

theorem checked1500 : fastSearch 0 10 [5, 4, 1, 0, 2, 7, 6, 3] = out1500 := by decide +kernel

def out1501 : List Schedule := []

theorem checked1501 : fastSearch 0 9 [0, 5, 4, 1, 7, 2, 6, 3] = out1501 := by decide +kernel

def out1502 : List Schedule := []

theorem checked1502 : fastSearch 0 9 [0, 1, 7, 5, 4, 2, 6, 3] = out1502 := by decide +kernel

def out1503 : List Schedule := []

theorem checked1503 : fastSearch 0 9 [1, 0, 7, 5, 4, 2, 6, 3] = out1503 := by decide +kernel

def out1504 : List Schedule := []

theorem checked1504 : fastSearch 0 9 [7, 5, 4, 1, 0, 2, 6, 3] = out1504 := by decide +kernel

def out1505 : List Schedule := []

theorem checked1505 : fastSearch 0 9 [0, 4, 1, 5, 7, 6, 2, 3] = out1505 := by decide +kernel

def out1506 : List Schedule := []

theorem checked1506 : fastSearch 0 9 [0, 1, 5, 4, 7, 6, 2, 3] = out1506 := by decide +kernel

def out1507 : List Schedule := []

theorem checked1507 : fastSearch 0 9 [5, 4, 1, 0, 7, 6, 2, 3] = out1507 := by decide +kernel

def out1508 : List Schedule := []

theorem checked1508 : fastSearch 0 9 [0, 1, 4, 7, 5, 6, 2, 3] = out1508 := by decide +kernel

def out1509 : List Schedule := []

theorem checked1509 : fastSearch 0 9 [4, 1, 0, 7, 5, 6, 2, 3] = out1509 := by decide +kernel

def out1510 : List Schedule := []

theorem checked1510 : fastSearch 0 9 [7, 5, 4, 1, 0, 6, 2, 3] = out1510 := by decide +kernel

theorem next1511 : fastNext 0 [0, 1, 4, 5, 7, 2, 6, 3] = [[[0], [1, 4, 5], [7], [2], [6], [3]], [[0], [1, 4], [5, 7], [2], [6], [3]], [[0], [1], [4, 5, 7], [2], [6], [3]], [[0, 1], [4, 5, 7], [2], [6], [3]], [[0, 1, 4, 5, 7], [2], [6], [3]], [[0], [1, 4], [5], [7], [2, 6], [3]], [[0], [1], [4, 5], [7], [2, 6], [3]], [[0, 1, 4, 5], [7], [2, 6], [3]], [[0], [1], [4], [5, 7], [2, 6], [3]], [[0, 1, 4], [5, 7], [2, 6], [3]], [[0, 1, 4, 5, 7], [2, 6], [3]]] := by decide +kernel

def out1512 : List Schedule := []

theorem checked1512 : fastSearch 0 10 [4, 1, 0, 5, 7, 2, 6, 3] = out1512 := by decide +kernel

def out1513 : List Schedule := []

theorem checked1513 : fastSearch 0 10 [1, 0, 5, 4, 7, 2, 6, 3] = out1513 := by decide +kernel

def out1514 : List Schedule := []

theorem checked1514 : fastSearch 0 10 [0, 5, 4, 1, 7, 2, 6, 3] = out1514 := by decide +kernel

def out1515 : List Schedule := []

theorem checked1515 : fastSearch 0 10 [5, 4, 1, 0, 7, 2, 6, 3] = out1515 := by decide +kernel

theorem next1516 : fastNext 0 [0, 1, 4, 5, 2, 7, 3, 6] = [[[0], [1, 4, 5], [2], [7], [3], [6]], [[0], [1, 4], [5], [2, 7], [3], [6]], [[0], [1], [4, 5], [2, 7], [3], [6]], [[0, 1, 4, 5], [2, 7], [3], [6]], [[0], [1, 4], [5], [2], [7], [3, 6]], [[0], [1], [4, 5], [2], [7], [3, 6]], [[0, 1, 4, 5], [2], [7], [3, 6]], [[0], [1], [4], [5], [2, 7], [3, 6]], [[0, 1, 4], [5], [2, 7], [3, 6]], [[0, 1], [4, 5], [2, 7], [3, 6]], [[0], [1, 4, 5], [2, 7], [3, 6]], [[0, 1, 4, 5], [2, 7], [3, 6]]] := by decide +kernel

def out1517 : List Schedule := []

theorem checked1517 : fastSearch 0 11 [4, 1, 0, 5, 2, 7, 3, 6] = out1517 := by decide +kernel

theorem next1518 : fastNext 0 [0, 1, 4, 2, 5, 3, 7, 6] = [[[0], [1, 4], [2, 5], [3], [7], [6]], [[0], [1, 4], [2], [5], [3, 7], [6]], [[0], [1], [4], [2, 5], [3, 7], [6]], [[0, 1, 4], [2, 5], [3, 7], [6]]] := by decide +kernel

def out1519 : List Schedule := []

theorem checked1519 : fastSearch 0 12 [4, 2, 1, 0, 5, 3, 7, 6] = out1519 := by decide +kernel

end MarkedDeterminantCoverage0
