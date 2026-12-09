/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction76
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction76.checked1520
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1520 : List Schedule := []

theorem checked1520 : fastSearch 0 10 [4, 0, 3, 1, 7, 2, 6, 5] = out1520 := by decide +kernel

theorem next1521 : fastNext 0 [0, 4, 1, 3, 2, 7, 5, 6] = [[[0], [4], [1, 3], [2, 7], [5], [6]], [[0], [4], [1, 3], [2], [7], [5, 6]], [[0], [4], [1], [3], [2, 7], [5, 6]], [[0, 4], [1, 3], [2, 7], [5, 6]]] := by decide +kernel

def out1522 : List Schedule := []

theorem checked1522 : fastSearch 0 10 [0, 4, 7, 2, 1, 3, 5, 6] = out1522 := by decide +kernel

def out1523 : List Schedule := []

theorem checked1523 : fastSearch 0 10 [4, 0, 7, 2, 1, 3, 5, 6] = out1523 := by decide +kernel

def out1524 : List Schedule := []

theorem checked1524 : fastSearch 0 9 [0, 4, 7, 1, 5, 2, 3, 6] = out1524 := by decide +kernel

def out1525 : List Schedule := []

theorem checked1525 : fastSearch 0 9 [0, 4, 7, 1, 2, 5, 6, 3] = out1525 := by decide +kernel

def out1526 : List Schedule := []

theorem checked1526 : fastSearch 0 9 [4, 0, 7, 1, 5, 2, 6, 3] = out1526 := by decide +kernel

theorem next1527 : fastNext 0 [0, 4, 1, 7, 2, 5, 3, 6] = [[[0], [4], [1, 7], [2, 5], [3], [6]], [[0], [4], [1, 7], [2], [5], [3, 6]], [[0], [4], [1], [7], [2, 5], [3, 6]], [[0, 4], [1, 7], [2, 5], [3, 6]]] := by decide +kernel

def out1528 : List Schedule := []

theorem checked1528 : fastSearch 0 10 [0, 4, 1, 7, 2, 3, 6, 5] = out1528 := by decide +kernel

def out1529 : List Schedule := []

theorem checked1529 : fastSearch 0 10 [0, 4, 1, 2, 7, 6, 5, 3] = out1529 := by decide +kernel

def out1530 : List Schedule := []

theorem checked1530 : fastSearch 0 10 [4, 0, 1, 2, 7, 6, 5, 3] = out1530 := by decide +kernel

def out1531 : List Schedule := []

theorem checked1531 : fastSearch 0 10 [0, 4, 7, 2, 1, 6, 5, 3] = out1531 := by decide +kernel

def out1532 : List Schedule := []

theorem checked1532 : fastSearch 0 10 [4, 0, 7, 2, 1, 6, 5, 3] = out1532 := by decide +kernel

theorem next1533 : fastNext 0 [0, 4, 1, 2, 7, 3, 5, 6] = [[[0], [4], [1, 2, 7], [3], [5], [6]], [[0, 4], [1, 2, 7], [3], [5], [6]], [[0], [4], [1, 2], [7], [3, 5], [6]], [[0], [4], [1], [2, 7], [3, 5], [6]], [[0], [4], [1, 2], [7], [3], [5, 6]], [[0], [4], [1], [2, 7], [3], [5, 6]], [[0], [4], [1], [2], [7], [3, 5, 6]], [[0, 4], [1], [2], [7], [3, 5, 6]], [[0], [4], [1, 2, 7], [3, 5, 6]], [[0, 4], [1, 2, 7], [3, 5, 6]]] := by decide +kernel

def out1534 : List Schedule := []

theorem checked1534 : fastSearch 0 10 [0, 7, 4, 1, 3, 2, 5, 6] = out1534 := by decide +kernel

def out1535 : List Schedule := []

theorem checked1535 : fastSearch 0 10 [0, 4, 1, 7, 3, 5, 2, 6] = out1535 := by decide +kernel

def out1536 : List Schedule := []

theorem checked1536 : fastSearch 0 10 [0, 1, 7, 4, 3, 5, 2, 6] = out1536 := by decide +kernel

def out1537 : List Schedule := []

theorem checked1537 : fastSearch 0 10 [7, 4, 1, 0, 3, 5, 2, 6] = out1537 := by decide +kernel

def out1538 : List Schedule := []

theorem checked1538 : fastSearch 0 10 [0, 4, 1, 7, 3, 2, 6, 5] = out1538 := by decide +kernel

def out1539 : List Schedule := []

theorem checked1539 : fastSearch 0 10 [7, 4, 1, 0, 3, 2, 6, 5] = out1539 := by decide +kernel

end MarkedDeterminantCoverage0
