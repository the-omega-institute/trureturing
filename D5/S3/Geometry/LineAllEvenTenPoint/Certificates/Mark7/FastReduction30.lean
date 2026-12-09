/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction30
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction30.checked600
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out600 : List Schedule := []

theorem checked600 : fastSearch 7 9 [2, 4, 0, 6, 5, 7, 3, 1] = out600 := by decide +kernel

def out601 : List Schedule := []

theorem checked601 : fastSearch 7 9 [2, 0, 6, 5, 4, 7, 3, 1] = out601 := by decide +kernel

def out602 : List Schedule := []

theorem checked602 : fastSearch 7 9 [2, 6, 5, 4, 0, 7, 3, 1] = out602 := by decide +kernel

theorem next603 : fastNext 7 [2, 0, 4, 5, 6, 1, 3, 7] = [[[2], [0, 4, 5], [6], [1], [3], [7]], [[2], [0, 4], [5, 6], [1], [3], [7]], [[2], [0], [4, 5, 6], [1], [3], [7]], [[2], [0, 4], [5], [6], [1, 3], [7]], [[2], [0], [4, 5], [6], [1, 3], [7]], [[2], [0], [4], [5, 6], [1, 3], [7]], [[2], [0, 4, 5], [6], [1], [3, 7]], [[2], [0], [4, 5, 6], [1], [3, 7]], [[2], [0, 4, 5, 6], [1], [3, 7]], [[2], [0, 4, 5], [6], [1, 3, 7]], [[2], [0, 4], [5, 6], [1, 3, 7]], [[2], [0], [4, 5, 6], [1, 3, 7]], [[2], [0, 4, 5, 6], [1, 3, 7]]] := by decide +kernel

def out604 : List Schedule := []

theorem checked604 : fastSearch 7 9 [4, 0, 5, 2, 6, 1, 3, 7] = out604 := by decide +kernel

def out605 : List Schedule := []

theorem checked605 : fastSearch 7 9 [4, 0, 2, 6, 5, 1, 3, 7] = out605 := by decide +kernel

def out606 : List Schedule := []

theorem checked606 : fastSearch 7 9 [0, 4, 6, 5, 2, 1, 3, 7] = out606 := by decide +kernel

def out607 : List Schedule := []

theorem checked607 : fastSearch 7 9 [4, 0, 2, 5, 6, 3, 1, 7] = out607 := by decide +kernel

def out608 : List Schedule := []

theorem checked608 : fastSearch 7 9 [0, 4, 5, 2, 6, 3, 1, 7] = out608 := by decide +kernel

def out609 : List Schedule := []

theorem checked609 : fastSearch 7 9 [0, 4, 2, 6, 5, 3, 1, 7] = out609 := by decide +kernel

def out610 : List Schedule := []

theorem checked610 : fastSearch 7 9 [4, 0, 6, 5, 2, 3, 1, 7] = out610 := by decide +kernel

def out611 : List Schedule := []

theorem checked611 : fastSearch 7 9 [0, 4, 6, 5, 2, 1, 7, 3] = out611 := by decide +kernel

def out612 : List Schedule := []

theorem checked612 : fastSearch 7 9 [4, 0, 5, 2, 6, 7, 3, 1] = out612 := by decide +kernel

def out613 : List Schedule := []

theorem checked613 : fastSearch 7 9 [4, 0, 2, 6, 5, 7, 3, 1] = out613 := by decide +kernel

def out614 : List Schedule := []

theorem checked614 : fastSearch 7 9 [0, 4, 6, 5, 2, 7, 3, 1] = out614 := by decide +kernel

def out615 : List Schedule := []

theorem checked615 : fastSearch 7 9 [4, 0, 6, 5, 2, 7, 3, 1] = out615 := by decide +kernel

theorem next616 : fastNext 7 [0, 4, 2, 5, 6, 1, 3, 7] = [[[0, 4], [2, 5], [6], [1], [3], [7]], [[0, 4], [2], [5, 6], [1], [3], [7]], [[0], [4], [2, 5, 6], [1], [3], [7]], [[0, 4], [2], [5], [6], [1, 3], [7]], [[0], [4], [2, 5], [6], [1, 3], [7]], [[0], [4], [2], [5, 6], [1, 3], [7]], [[0, 4], [2, 5, 6], [1, 3], [7]], [[0], [4], [2, 5, 6], [1], [3, 7]], [[0, 4], [2, 5], [6], [1, 3, 7]], [[0, 4], [2], [5, 6], [1, 3, 7]], [[0], [4], [2, 5, 6], [1, 3, 7]], [[0, 4], [2, 5, 6], [1, 3, 7]]] := by decide +kernel

def out617 : List Schedule := []

theorem checked617 : fastSearch 7 10 [0, 2, 5, 4, 6, 1, 3, 7] = out617 := by decide +kernel

def out618 : List Schedule := []

theorem checked618 : fastSearch 7 10 [4, 2, 0, 5, 1, 6, 7, 3] = out618 := by decide +kernel

def out619 : List Schedule := []

theorem checked619 : fastSearch 7 10 [0, 5, 4, 2, 1, 6, 7, 3] = out619 := by decide +kernel

end MarkedDeterminantCoverage7
