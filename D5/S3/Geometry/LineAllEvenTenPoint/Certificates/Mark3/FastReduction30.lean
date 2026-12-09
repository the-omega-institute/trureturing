/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction30
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction30.next600
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next600 : fastNext 3 [2, 0, 1, 3, 4, 6, 7, 5] = [[[2], [0], [1, 3, 4], [6], [7], [5]], [[2], [0, 1], [3], [4, 6], [7], [5]], [[2], [0, 1, 3, 4, 6], [7], [5]], [[2], [0, 1], [3], [4], [6, 7], [5]], [[2], [0, 1, 3, 4], [6, 7], [5]], [[2], [0], [1], [3], [4, 6, 7], [5]], [[2], [0], [1, 3], [4, 6, 7], [5]], [[2], [0, 1, 3], [4, 6, 7], [5]], [[2], [0, 1], [3, 4, 6, 7], [5]], [[2], [0], [1, 3, 4, 6, 7], [5]], [[2], [0, 1, 3, 4, 6, 7], [5]]] := by decide +kernel

def out601 : List Schedule := [[[[2], [4], [0, 3, 6], [1], [7], [5]], [[2], [4, 6], [3], [0], [1, 7], [5]], [[2, 6], [4], [3], [0, 7], [1], [5]], [[6], [2], [4], [3, 7], [0, 1, 5]], [[6], [2, 4, 7], [3], [5], [1], [0]], [[6], [7], [4], [2, 3, 5], [1], [0]], [[6, 7], [4, 5], [3], [2], [1], [0]]], [[[2], [4], [0, 3, 6], [1], [7], [5]], [[2], [4], [6], [3], [0, 1, 7], [5]], [[2, 4, 6], [3, 7], [1], [0], [5]], [[6], [4], [2, 7], [3], [1], [0, 5]], [[6], [4, 7], [2], [3], [1, 5], [0]], [[6], [7], [4], [2, 3, 5], [1], [0]], [[6, 7], [4, 5], [3], [2], [1], [0]]]]

theorem checked601 : fastSearch 3 11 [2, 4, 0, 3, 6, 1, 7, 5] = out601 := by decide +kernel

def out602 : List Schedule := []

theorem checked602 : fastSearch 3 11 [2, 4, 0, 3, 1, 7, 6, 5] = out602 := by decide +kernel

def out603 : List Schedule := []

theorem checked603 : fastSearch 3 11 [2, 0, 4, 3, 7, 6, 1, 5] = out603 := by decide +kernel

theorem next604 : fastNext 3 [2, 0, 4, 3, 1, 6, 7, 5] = [[[2], [0, 4], [3], [1, 6], [7], [5]], [[2], [0, 4], [3], [1], [6, 7], [5]], [[2], [0], [4], [3], [1, 6, 7], [5]]] := by decide +kernel

def out605 : List Schedule := [[[[6], [2], [0], [3], [1, 4, 7], [5]], [[6], [2], [0, 3, 7], [4], [1], [5]], [[6], [2, 7], [3], [0, 4], [1], [5]], [[6], [7], [2], [3], [4], [0, 1, 5]], [[6, 7], [2, 3, 4, 5], [1], [0]]], [[[6], [2], [0], [3], [1, 4, 7], [5]], [[6], [2], [0, 3, 7], [4], [1], [5]], [[6], [2], [7], [3], [0, 4], [1, 5]], [[6], [2, 7], [3], [4], [0, 5], [1]], [[6, 7], [2, 3, 4, 5], [0, 1]]]]

theorem checked605 : fastSearch 3 10 [6, 2, 0, 3, 1, 4, 7, 5] = out605 := by decide +kernel

def out606 : List Schedule := [[[[0, 6], [2], [3], [4], [1, 7], [5]], [[6], [0, 2], [3], [4, 7], [1], [5]], [[6], [2], [0, 3, 7], [4], [1], [5]], [[6], [2, 7], [3], [0, 4], [1], [5]], [[6], [7], [2], [3], [4], [0, 1, 5]], [[6, 7], [2, 3, 4, 5], [1], [0]]], [[[0, 6], [2], [3], [4], [1, 7], [5]], [[6], [0, 2], [3], [4, 7], [1], [5]], [[6], [2], [0, 3, 7], [4], [1], [5]], [[6], [2], [7], [3], [0, 4], [1, 5]], [[6], [2, 7], [3], [4], [0, 5], [1]], [[6, 7], [2, 3, 4, 5], [0, 1]]]]

theorem checked606 : fastSearch 3 10 [0, 6, 2, 3, 4, 1, 7, 5] = out606 := by decide +kernel

def out607 : List Schedule := [[[[2, 6], [7], [3], [0], [1, 4], [5]], [[6], [2, 7], [3], [0, 4], [1], [5]], [[6], [7], [2], [3], [4], [0, 1, 5]], [[6, 7], [2, 3, 4, 5], [1], [0]]], [[[2, 6], [7], [3], [0], [1, 4], [5]], [[6], [2], [7], [3], [0, 4], [1, 5]], [[6], [2, 7], [3], [4], [0, 5], [1]], [[6, 7], [2, 3, 4, 5], [0, 1]]], [[[2], [6], [7], [3], [0, 1, 4], [5]], [[2, 6], [7], [3], [4], [1], [0, 5]], [[6], [2, 7], [3], [4], [1, 5], [0]], [[6, 7], [2, 3, 4, 5], [1], [0]]]]

theorem checked607 : fastSearch 3 8 [2, 6, 7, 3, 0, 1, 4, 5] = out607 := by decide +kernel

def out608 : List Schedule := [[[[6], [2], [0, 3, 7], [4], [1], [5]], [[6], [2, 7], [3], [0, 4], [1], [5]], [[6], [7], [2], [3], [4], [0, 1, 5]], [[6, 7], [2, 3, 4, 5], [1], [0]]], [[[6], [2], [0, 3, 7], [4], [1], [5]], [[6], [2], [7], [3], [0, 4], [1, 5]], [[6], [2, 7], [3], [4], [0, 5], [1]], [[6, 7], [2, 3, 4, 5], [0, 1]]]]

theorem checked608 : fastSearch 3 8 [6, 2, 0, 3, 7, 4, 1, 5] = out608 := by decide +kernel

def out609 : List Schedule := [[[[6], [2, 7], [3], [0, 4], [1], [5]], [[6], [7], [2], [3], [4], [0, 1, 5]], [[6, 7], [2, 3, 4, 5], [1], [0]]], [[[6], [2], [7], [3], [0, 4], [1, 5]], [[6], [2, 7], [3], [4], [0, 5], [1]], [[6, 7], [2, 3, 4, 5], [0, 1]]]]

theorem checked609 : fastSearch 3 8 [6, 2, 7, 3, 0, 4, 1, 5] = out609 := by decide +kernel

def out610 : List Schedule := []

theorem checked610 : fastSearch 3 8 [6, 2, 0, 3, 7, 1, 5, 4] = out610 := by decide +kernel

def out611 : List Schedule := []

theorem checked611 : fastSearch 3 8 [6, 2, 7, 3, 0, 1, 5, 4] = out611 := by decide +kernel

def out612 : List Schedule := []

theorem checked612 : fastSearch 3 8 [2, 6, 0, 3, 7, 5, 4, 1] = out612 := by decide +kernel

def out613 : List Schedule := []

theorem checked613 : fastSearch 3 8 [2, 6, 3, 0, 7, 5, 4, 1] = out613 := by decide +kernel

def out614 : List Schedule := []

theorem checked614 : fastSearch 3 8 [2, 6, 0, 7, 3, 5, 4, 1] = out614 := by decide +kernel

def out615 : List Schedule := []

theorem checked615 : fastSearch 3 8 [2, 6, 7, 3, 0, 5, 4, 1] = out615 := by decide +kernel

def out616 : List Schedule := []

theorem checked616 : fastSearch 3 8 [6, 2, 7, 3, 0, 5, 4, 1] = out616 := by decide +kernel

theorem next617 : fastNext 3 [2, 6, 0, 3, 7, 1, 4, 5] = [[[2], [6], [0, 3, 7], [1], [4], [5]], [[2, 6], [0], [3], [7], [1, 4], [5]], [[2, 6], [0, 3, 7], [1, 4], [5]], [[2, 6], [0], [3], [7], [1], [4, 5]], [[2, 6], [0, 3, 7], [1], [4, 5]], [[2], [6], [0], [3], [7], [1, 4, 5]], [[2], [6], [0, 3], [7], [1, 4, 5]], [[2], [6], [0], [3, 7], [1, 4, 5]], [[2], [6], [0, 3, 7], [1, 4, 5]], [[2, 6], [0, 3, 7], [1, 4, 5]]] := by decide +kernel

def out618 : List Schedule := []

theorem checked618 : fastSearch 3 9 [2, 6, 0, 3, 1, 7, 5, 4] = out618 := by decide +kernel

def out619 : List Schedule := []

theorem checked619 : fastSearch 3 9 [2, 0, 6, 3, 7, 1, 5, 4] = out619 := by decide +kernel

end MarkedDeterminantCoverage3
