/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction30
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction30.next600
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next600 : fastNext 5 [1, 4, 0, 7, 2, 3, 6, 5] = [[[1, 4], [0, 7], [2], [3], [6], [5]], [[1, 4], [0], [7], [2, 3], [6], [5]], [[1], [4], [0, 7], [2, 3], [6], [5]], [[1, 4], [0], [7], [2], [3, 6], [5]], [[1], [4], [0, 7], [2], [3, 6], [5]], [[1], [4], [0], [7], [2, 3, 6], [5]], [[1, 4], [0, 7], [2, 3, 6], [5]]] := by decide +kernel

def out601 : List Schedule := []

theorem checked601 : fastSearch 5 11 [1, 4, 0, 2, 7, 6, 3, 5] = out601 := by decide +kernel

def out602 : List Schedule := []

theorem checked602 : fastSearch 5 11 [1, 0, 4, 7, 2, 6, 3, 5] = out602 := by decide +kernel

theorem next603 : fastNext 5 [1, 0, 4, 2, 7, 3, 6, 5] = [[[1], [0, 4], [2, 7], [3], [6], [5]], [[1], [0, 4], [2], [7], [3, 6], [5]], [[1], [0], [4], [2, 7], [3, 6], [5]]] := by decide +kernel

theorem next604 : fastNext 5 [1, 0, 2, 4, 3, 7, 6, 5] = [[[1], [0, 2, 4], [3], [7], [6], [5]], [[1], [0, 2], [4], [3, 7], [6], [5]], [[1], [0], [2, 4], [3, 7], [6], [5]]] := by decide +kernel

def out605 : List Schedule := []

theorem checked605 : fastSearch 5 11 [2, 4, 1, 0, 7, 3, 6, 5] = out605 := by decide +kernel

def out606 : List Schedule := []

theorem checked606 : fastSearch 5 11 [2, 0, 7, 4, 1, 3, 6, 5] = out606 := by decide +kernel

def out607 : List Schedule := []

theorem checked607 : fastSearch 5 11 [2, 0, 4, 1, 7, 6, 3, 5] = out607 := by decide +kernel

def out608 : List Schedule := []

theorem checked608 : fastSearch 5 11 [2, 0, 1, 7, 4, 6, 3, 5] = out608 := by decide +kernel

theorem next609 : fastNext 5 [2, 0, 1, 4, 7, 3, 6, 5] = [[[2], [0, 1, 4], [7], [3], [6], [5]], [[2], [0, 1], [4, 7], [3], [6], [5]], [[2], [0], [1, 4, 7], [3], [6], [5]], [[2], [0, 1], [4], [7], [3, 6], [5]], [[2], [0], [1, 4], [7], [3, 6], [5]], [[2], [0], [1], [4, 7], [3, 6], [5]]] := by decide +kernel

def out610 : List Schedule := []

theorem checked610 : fastSearch 5 11 [4, 2, 0, 1, 7, 3, 6, 5] = out610 := by decide +kernel

def out611 : List Schedule := []

theorem checked611 : fastSearch 5 10 [2, 7, 4, 0, 1, 3, 6, 5] = out611 := by decide +kernel

def out612 : List Schedule := []

theorem checked612 : fastSearch 5 10 [2, 4, 0, 7, 3, 1, 6, 5] = out612 := by decide +kernel

def out613 : List Schedule := []

theorem checked613 : fastSearch 5 10 [2, 0, 7, 4, 3, 1, 6, 5] = out613 := by decide +kernel

def out614 : List Schedule := []

theorem checked614 : fastSearch 5 10 [2, 0, 7, 4, 1, 6, 3, 5] = out614 := by decide +kernel

def out615 : List Schedule := []

theorem checked615 : fastSearch 5 10 [2, 0, 4, 7, 6, 3, 1, 5] = out615 := by decide +kernel

def out616 : List Schedule := []

theorem checked616 : fastSearch 5 10 [2, 7, 4, 0, 6, 3, 1, 5] = out616 := by decide +kernel

theorem next617 : fastNext 5 [2, 0, 4, 7, 1, 3, 6, 5] = [[[2], [0, 4, 7], [1], [3], [6], [5]], [[2], [0, 4], [7], [1, 3], [6], [5]], [[2], [0], [4, 7], [1, 3], [6], [5]], [[2], [0, 4], [7], [1], [3, 6], [5]], [[2], [0], [4, 7], [1], [3, 6], [5]], [[2], [0], [4], [7], [1, 3, 6], [5]], [[2], [0, 4, 7], [1, 3, 6], [5]]] := by decide +kernel

def out618 : List Schedule := []

theorem checked618 : fastSearch 5 10 [4, 0, 7, 2, 1, 3, 6, 5] = out618 := by decide +kernel

def out619 : List Schedule := []

theorem checked619 : fastSearch 5 10 [4, 0, 2, 7, 3, 1, 6, 5] = out619 := by decide +kernel

end MarkedDeterminantCoverage5
