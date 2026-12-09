/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction30
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction30.checked600
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out600 : List Schedule := []

theorem checked600 : fastSearch 0 11 [0, 5, 3, 1, 2, 4, 7, 6] = out600 := by decide +kernel

def out601 : List Schedule := []

theorem checked601 : fastSearch 0 11 [0, 1, 5, 3, 4, 2, 7, 6] = out601 := by decide +kernel

def out602 : List Schedule := []

theorem checked602 : fastSearch 0 11 [5, 3, 1, 0, 4, 2, 7, 6] = out602 := by decide +kernel

def out603 : List Schedule := []

theorem checked603 : fastSearch 0 9 [0, 5, 7, 3, 1, 2, 4, 6] = out603 := by decide +kernel

def out604 : List Schedule := []

theorem checked604 : fastSearch 0 9 [5, 0, 7, 3, 1, 2, 4, 6] = out604 := by decide +kernel

def out605 : List Schedule := []

theorem checked605 : fastSearch 0 9 [0, 5, 1, 7, 3, 4, 2, 6] = out605 := by decide +kernel

def out606 : List Schedule := []

theorem checked606 : fastSearch 0 9 [0, 5, 1, 7, 3, 2, 6, 4] = out606 := by decide +kernel

def out607 : List Schedule := []

theorem checked607 : fastSearch 0 9 [0, 5, 1, 3, 7, 6, 4, 2] = out607 := by decide +kernel

def out608 : List Schedule := []

theorem checked608 : fastSearch 0 9 [5, 0, 1, 3, 7, 6, 4, 2] = out608 := by decide +kernel

def out609 : List Schedule := []

theorem checked609 : fastSearch 0 9 [0, 5, 7, 3, 1, 6, 4, 2] = out609 := by decide +kernel

def out610 : List Schedule := []

theorem checked610 : fastSearch 0 9 [5, 0, 7, 3, 1, 6, 4, 2] = out610 := by decide +kernel

theorem next611 : fastNext 0 [0, 5, 1, 3, 7, 2, 4, 6] = [[[0], [5], [1, 3, 7], [2], [4], [6]], [[0, 5], [1, 3, 7], [2], [4], [6]], [[0], [5], [1, 3], [7], [2, 4], [6]], [[0], [5], [1], [3, 7], [2, 4], [6]], [[0], [5], [1, 3], [7], [2], [4, 6]], [[0], [5], [1], [3, 7], [2], [4, 6]], [[0], [5], [1], [3], [7], [2, 4, 6]], [[0, 5], [1], [3], [7], [2, 4, 6]], [[0], [5], [1, 3, 7], [2, 4, 6]], [[0, 5], [1, 3, 7], [2, 4, 6]]] := by decide +kernel

def out612 : List Schedule := []

theorem checked612 : fastSearch 0 10 [0, 1, 5, 3, 7, 2, 6, 4] = out612 := by decide +kernel

def out613 : List Schedule := []

theorem checked613 : fastSearch 0 10 [5, 1, 0, 3, 7, 2, 6, 4] = out613 := by decide +kernel

theorem next614 : fastNext 0 [0, 1, 5, 3, 2, 7, 4, 6] = [[[0], [1, 5], [3], [2, 7], [4], [6]], [[0], [1, 5], [3], [2], [7], [4, 6]], [[0], [1], [5], [3], [2, 7], [4, 6]], [[0, 1, 5], [3], [2, 7], [4, 6]]] := by decide +kernel

def out615 : List Schedule := []

theorem checked615 : fastSearch 0 11 [5, 3, 1, 0, 2, 7, 4, 6] = out615 := by decide +kernel

def out616 : List Schedule := []

theorem checked616 : fastSearch 0 11 [0, 1, 3, 5, 7, 4, 2, 6] = out616 := by decide +kernel

def out617 : List Schedule := []

theorem checked617 : fastSearch 0 11 [1, 0, 3, 5, 7, 4, 2, 6] = out617 := by decide +kernel

def out618 : List Schedule := []

theorem checked618 : fastSearch 0 11 [3, 1, 0, 5, 7, 4, 2, 6] = out618 := by decide +kernel

def out619 : List Schedule := []

theorem checked619 : fastSearch 0 11 [0, 5, 3, 1, 7, 4, 2, 6] = out619 := by decide +kernel

end MarkedDeterminantCoverage0
