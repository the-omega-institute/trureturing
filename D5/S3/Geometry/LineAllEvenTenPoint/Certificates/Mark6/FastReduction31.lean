/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction31
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction31.checked620
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out620 : List Schedule := []

theorem checked620 : fastSearch 6 10 [4, 0, 3, 7, 1, 6, 5, 2] = out620 := by decide +kernel

theorem next621 : fastNext 6 [0, 4, 3, 1, 7, 2, 5, 6] = [[[0, 4], [3], [1, 7], [2], [5], [6]], [[0, 4], [3], [1], [7], [2, 5], [6]], [[0], [4], [3], [1, 7], [2, 5], [6]], [[0, 4], [3], [1, 7], [2, 5, 6]]] := by decide +kernel

def out622 : List Schedule := []

theorem checked622 : fastSearch 6 11 [4, 0, 3, 1, 7, 2, 6, 5] = out622 := by decide +kernel

theorem next623 : fastNext 6 [0, 4, 1, 3, 2, 7, 5, 6] = [[[0, 4], [1, 3], [2], [7], [5], [6]], [[0, 4], [1], [3], [2, 7], [5], [6]], [[0], [4], [1, 3], [2, 7], [5], [6]], [[0, 4], [1, 3], [2, 7], [5, 6]]] := by decide +kernel

def out624 : List Schedule := []

theorem checked624 : fastSearch 6 12 [0, 1, 4, 3, 7, 5, 2, 6] = out624 := by decide +kernel

def out625 : List Schedule := []

theorem checked625 : fastSearch 6 12 [4, 1, 0, 3, 7, 5, 2, 6] = out625 := by decide +kernel

theorem next626 : fastNext 6 [0, 1, 4, 3, 2, 5, 7, 6] = [[[0, 1, 4], [3], [2], [5], [7], [6]], [[0, 1], [4], [3], [2, 5], [7], [6]], [[0], [1, 4], [3], [2, 5], [7], [6]], [[0, 1], [4], [3], [2], [5, 7], [6]], [[0], [1, 4], [3], [2], [5, 7], [6]], [[0], [1], [4], [3], [2, 5, 7], [6]], [[0, 1, 4], [3], [2, 5, 7], [6]]] := by decide +kernel

def out627 : List Schedule := []

theorem checked627 : fastSearch 6 13 [0, 4, 3, 2, 1, 5, 7, 6] = out627 := by decide +kernel

def out628 : List Schedule := []

theorem checked628 : fastSearch 6 13 [4, 3, 2, 1, 0, 5, 7, 6] = out628 := by decide +kernel

def out629 : List Schedule := []

theorem checked629 : fastSearch 6 10 [3, 5, 1, 2, 0, 4, 7, 6] = out629 := by decide +kernel

def out630 : List Schedule := []

theorem checked630 : fastSearch 6 10 [3, 5, 1, 0, 4, 2, 7, 6] = out630 := by decide +kernel

def out631 : List Schedule := []

theorem checked631 : fastSearch 6 10 [3, 1, 5, 4, 2, 0, 7, 6] = out631 := by decide +kernel

def out632 : List Schedule := []

theorem checked632 : fastSearch 6 10 [3, 5, 1, 0, 2, 7, 4, 6] = out632 := by decide +kernel

def out633 : List Schedule := []

theorem checked633 : fastSearch 6 10 [3, 1, 5, 0, 7, 4, 2, 6] = out633 := by decide +kernel

theorem next634 : fastNext 6 [3, 1, 5, 0, 2, 4, 7, 6] = [[[3], [1, 5], [0, 2], [4], [7], [6]], [[3], [1, 5], [0], [2, 4], [7], [6]], [[3], [1], [5], [0, 2, 4], [7], [6]], [[3], [1, 5], [0], [2], [4, 7], [6]], [[3], [1], [5], [0, 2], [4, 7], [6]], [[3], [1], [5], [0], [2, 4, 7], [6]]] := by decide +kernel

def out635 : List Schedule := []

theorem checked635 : fastSearch 6 11 [3, 1, 0, 5, 4, 2, 7, 6] = out635 := by decide +kernel

def out636 : List Schedule := []

theorem checked636 : fastSearch 6 10 [5, 3, 1, 0, 4, 2, 7, 6] = out636 := by decide +kernel

def out637 : List Schedule := []

theorem checked637 : fastSearch 6 10 [3, 1, 5, 4, 0, 2, 7, 6] = out637 := by decide +kernel

def out638 : List Schedule := []

theorem checked638 : fastSearch 6 10 [1, 5, 3, 4, 0, 2, 7, 6] = out638 := by decide +kernel

def out639 : List Schedule := []

theorem checked639 : fastSearch 6 10 [3, 1, 5, 0, 4, 7, 2, 6] = out639 := by decide +kernel

end MarkedDeterminantCoverage6
