/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction30
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction30.checked600
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out600 : List Schedule := []

theorem checked600 : fastSearch 2 11 [1, 3, 7, 5, 2, 0, 6, 4] = out600 := by decide +kernel

def out601 : List Schedule := []

theorem checked601 : fastSearch 2 11 [3, 1, 7, 5, 2, 0, 6, 4] = out601 := by decide +kernel

theorem next602 : fastNext 2 [1, 3, 0, 2, 5, 7, 4, 6] = [[[1], [3], [0, 2, 5], [7], [4], [6]], [[1, 3], [0], [2], [5, 7], [4], [6]], [[1, 3], [0, 2, 5, 7], [4], [6]], [[1, 3], [0], [2], [5], [7], [4, 6]], [[1, 3], [0, 2, 5], [7], [4, 6]], [[1], [3], [0], [2], [5, 7], [4, 6]], [[1, 3], [0, 2], [5, 7], [4, 6]], [[1, 3], [0], [2, 5, 7], [4, 6]], [[1], [3], [0, 2, 5, 7], [4, 6]], [[1, 3], [0, 2, 5, 7], [4, 6]]] := by decide +kernel

theorem next603 : fastNext 2 [1, 0, 3, 2, 5, 4, 7, 6] = [[[1], [0, 3], [2], [5], [4, 7], [6]]] := by decide +kernel

def out604 : List Schedule := []

theorem checked604 : fastSearch 2 12 [3, 0, 2, 5, 1, 4, 7, 6] = out604 := by decide +kernel

def out605 : List Schedule := []

theorem checked605 : fastSearch 2 12 [3, 0, 2, 1, 5, 7, 4, 6] = out605 := by decide +kernel

def out606 : List Schedule := []

theorem checked606 : fastSearch 2 12 [0, 3, 2, 5, 1, 7, 4, 6] = out606 := by decide +kernel

theorem next607 : fastNext 2 [0, 3, 2, 1, 5, 4, 7, 6] = [[[0, 3], [2], [1, 5], [4], [7], [6]], [[0, 3], [2], [1], [5], [4, 7], [6]], [[0], [3], [2], [1, 5], [4, 7], [6]]] := by decide +kernel

def out608 : List Schedule := []

theorem checked608 : fastSearch 2 13 [3, 2, 1, 0, 5, 4, 7, 6] = out608 := by decide +kernel

def out609 : List Schedule := []

theorem checked609 : fastSearch 2 13 [1, 0, 2, 5, 4, 3, 7, 6] = out609 := by decide +kernel

def out610 : List Schedule := []

theorem checked610 : fastSearch 2 11 [2, 5, 1, 4, 0, 7, 3, 6] = out610 := by decide +kernel

def out611 : List Schedule := []

theorem checked611 : fastSearch 2 11 [2, 5, 1, 0, 7, 4, 3, 6] = out611 := by decide +kernel

def out612 : List Schedule := []

theorem checked612 : fastSearch 2 11 [2, 1, 5, 7, 4, 0, 3, 6] = out612 := by decide +kernel

def out613 : List Schedule := []

theorem checked613 : fastSearch 2 11 [2, 5, 1, 0, 4, 7, 6, 3] = out613 := by decide +kernel

def out614 : List Schedule := []

theorem checked614 : fastSearch 2 11 [2, 1, 5, 4, 0, 7, 6, 3] = out614 := by decide +kernel

def out615 : List Schedule := []

theorem checked615 : fastSearch 2 11 [2, 1, 5, 0, 7, 4, 6, 3] = out615 := by decide +kernel

def out616 : List Schedule := []

theorem checked616 : fastSearch 2 11 [2, 5, 1, 7, 4, 0, 6, 3] = out616 := by decide +kernel

theorem next617 : fastNext 2 [2, 1, 5, 0, 4, 7, 3, 6] = [[[2], [1, 5], [0, 4], [7], [3], [6]], [[2], [1, 5], [0], [4, 7], [3], [6]], [[2], [1], [5], [0, 4, 7], [3], [6]], [[2], [1, 5], [0], [4], [7], [3, 6]], [[2], [1], [5], [0, 4], [7], [3, 6]], [[2], [1], [5], [0], [4, 7], [3, 6]], [[2], [1, 5], [0, 4, 7], [3, 6]]] := by decide +kernel

theorem next618 : fastNext 2 [2, 1, 0, 5, 4, 3, 7, 6] = [[[2], [1], [0, 5], [4], [3, 7], [6]]] := by decide +kernel

def out619 : List Schedule := []

theorem checked619 : fastSearch 2 13 [0, 1, 5, 4, 3, 2, 7, 6] = out619 := by decide +kernel

end MarkedDeterminantCoverage2
