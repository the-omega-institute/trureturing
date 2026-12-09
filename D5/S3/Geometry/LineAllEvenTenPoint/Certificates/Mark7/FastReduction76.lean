/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction76
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction76.next1520
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next1520 : fastNext 7 [3, 0, 6, 1, 4, 2, 5, 7] = [[[3], [0, 6], [1, 4], [2], [5], [7]], [[3], [0, 6], [1], [4], [2, 5], [7]], [[3], [0], [6], [1, 4], [2, 5], [7]], [[3], [0, 6], [1, 4], [2, 5, 7]]] := by decide +kernel

def out1521 : List Schedule := []

theorem checked1521 : fastSearch 7 10 [3, 0, 6, 1, 2, 5, 4, 7] = out1521 := by decide +kernel

def out1522 : List Schedule := []

theorem checked1522 : fastSearch 7 10 [3, 0, 1, 6, 5, 4, 2, 7] = out1522 := by decide +kernel

def out1523 : List Schedule := []

theorem checked1523 : fastSearch 7 10 [3, 6, 1, 0, 5, 4, 2, 7] = out1523 := by decide +kernel

def out1524 : List Schedule := []

theorem checked1524 : fastSearch 7 10 [3, 6, 1, 0, 2, 4, 7, 5] = out1524 := by decide +kernel

def out1525 : List Schedule := []

theorem checked1525 : fastSearch 7 10 [3, 6, 1, 0, 2, 7, 5, 4] = out1525 := by decide +kernel

def out1526 : List Schedule := []

theorem checked1526 : fastSearch 7 10 [3, 0, 6, 1, 7, 5, 4, 2] = out1526 := by decide +kernel

def out1527 : List Schedule := []

theorem checked1527 : fastSearch 7 10 [3, 6, 1, 0, 7, 5, 4, 2] = out1527 := by decide +kernel

theorem next1528 : fastNext 7 [3, 0, 1, 6, 2, 4, 5, 7] = [[[3], [0, 1, 6], [2], [4], [5], [7]], [[3], [0, 1], [6], [2, 4], [5], [7]], [[3], [0], [1, 6], [2, 4], [5], [7]], [[3], [0, 1], [6], [2], [4, 5], [7]], [[3], [0], [1, 6], [2], [4, 5], [7]], [[3], [0], [1], [6], [2, 4, 5], [7]], [[3], [0, 1, 6], [2, 4, 5], [7]], [[3], [0, 1, 6], [2], [4], [5, 7]], [[3], [0, 1, 6], [2], [4, 5, 7]], [[3], [0, 1], [6], [2, 4, 5, 7]], [[3], [0], [1, 6], [2, 4, 5, 7]], [[3], [0, 1, 6], [2, 4, 5, 7]]] := by decide +kernel

def out1529 : List Schedule := []

theorem checked1529 : fastSearch 7 10 [6, 3, 0, 2, 1, 4, 5, 7] = out1529 := by decide +kernel

def out1530 : List Schedule := []

theorem checked1530 : fastSearch 7 10 [3, 0, 6, 2, 4, 1, 5, 7] = out1530 := by decide +kernel

def out1531 : List Schedule := []

theorem checked1531 : fastSearch 7 10 [0, 6, 3, 2, 4, 1, 5, 7] = out1531 := by decide +kernel

def out1532 : List Schedule := []

theorem checked1532 : fastSearch 7 10 [3, 0, 6, 2, 1, 5, 4, 7] = out1532 := by decide +kernel

def out1533 : List Schedule := []

theorem checked1533 : fastSearch 7 10 [0, 3, 6, 2, 5, 4, 1, 7] = out1533 := by decide +kernel

def out1534 : List Schedule := []

theorem checked1534 : fastSearch 7 10 [6, 3, 0, 2, 5, 4, 1, 7] = out1534 := by decide +kernel

def out1535 : List Schedule := []

theorem checked1535 : fastSearch 7 10 [6, 3, 0, 2, 1, 4, 7, 5] = out1535 := by decide +kernel

def out1536 : List Schedule := []

theorem checked1536 : fastSearch 7 10 [6, 3, 0, 2, 1, 7, 5, 4] = out1536 := by decide +kernel

def out1537 : List Schedule := []

theorem checked1537 : fastSearch 7 10 [0, 6, 3, 2, 7, 5, 4, 1] = out1537 := by decide +kernel

def out1538 : List Schedule := []

theorem checked1538 : fastSearch 7 10 [6, 3, 0, 2, 7, 5, 4, 1] = out1538 := by decide +kernel

theorem next1539 : fastNext 7 [0, 3, 6, 2, 1, 4, 5, 7] = [[[0, 3, 6], [2], [1], [4], [5], [7]], [[0, 3], [6], [2], [1, 4], [5], [7]], [[0], [3, 6], [2], [1, 4], [5], [7]], [[0, 3], [6], [2], [1], [4, 5], [7]], [[0], [3, 6], [2], [1], [4, 5], [7]], [[0], [3], [6], [2], [1, 4, 5], [7]], [[0, 3, 6], [2], [1, 4, 5], [7]], [[0, 3, 6], [2], [1], [4], [5, 7]], [[0, 3, 6], [2], [1], [4, 5, 7]], [[0, 3], [6], [2], [1, 4, 5, 7]], [[0], [3, 6], [2], [1, 4, 5, 7]], [[0, 3, 6], [2], [1, 4, 5, 7]]] := by decide +kernel

end MarkedDeterminantCoverage7
