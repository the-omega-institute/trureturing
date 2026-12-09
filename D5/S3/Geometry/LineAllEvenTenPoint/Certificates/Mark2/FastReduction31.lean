/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction31
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction31.checked620
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out620 : List Schedule := []

theorem checked620 : fastSearch 2 13 [1, 0, 5, 4, 3, 2, 7, 6] = out620 := by decide +kernel

def out621 : List Schedule := []

theorem checked621 : fastSearch 2 13 [0, 5, 4, 3, 2, 1, 7, 6] = out621 := by decide +kernel

def out622 : List Schedule := []

theorem checked622 : fastSearch 2 13 [5, 4, 3, 2, 1, 0, 7, 6] = out622 := by decide +kernel

def out623 : List Schedule := []

theorem checked623 : fastSearch 2 12 [4, 3, 2, 1, 0, 7, 6, 5] = out623 := by decide +kernel

def out624 : List Schedule := []

theorem checked624 : fastSearch 2 11 [1, 3, 2, 0, 7, 4, 6, 5] = out624 := by decide +kernel

def out625 : List Schedule := []

theorem checked625 : fastSearch 2 11 [1, 0, 2, 7, 3, 6, 4, 5] = out625 := by decide +kernel

def out626 : List Schedule := []

theorem checked626 : fastSearch 2 11 [1, 7, 3, 2, 0, 6, 4, 5] = out626 := by decide +kernel

theorem next627 : fastNext 2 [1, 0, 2, 3, 7, 4, 6, 5] = [[[1], [0, 2, 3], [7], [4], [6], [5]], [[1], [0], [2], [3, 7], [4, 6], [5]], [[1], [0, 2, 3, 7], [4, 6], [5]]] := by decide +kernel

def out628 : List Schedule := []

theorem checked628 : fastSearch 2 12 [3, 2, 1, 0, 7, 4, 6, 5] = out628 := by decide +kernel

def out629 : List Schedule := []

theorem checked629 : fastSearch 2 12 [0, 1, 2, 7, 4, 3, 6, 5] = out629 := by decide +kernel

def out630 : List Schedule := []

theorem checked630 : fastSearch 2 12 [0, 2, 1, 7, 4, 3, 6, 5] = out630 := by decide +kernel

def out631 : List Schedule := []

theorem checked631 : fastSearch 2 12 [2, 1, 0, 7, 4, 3, 6, 5] = out631 := by decide +kernel

def out632 : List Schedule := []

theorem checked632 : fastSearch 2 12 [1, 0, 7, 4, 3, 2, 6, 5] = out632 := by decide +kernel

def out633 : List Schedule := []

theorem checked633 : fastSearch 2 12 [0, 7, 4, 3, 2, 1, 6, 5] = out633 := by decide +kernel

def out634 : List Schedule := []

theorem checked634 : fastSearch 2 12 [7, 4, 3, 2, 1, 0, 6, 5] = out634 := by decide +kernel

theorem next635 : fastNext 2 [0, 1, 2, 3, 4, 7, 6, 5] = [[[0], [1, 2, 3], [4], [7], [6], [5]], [[0, 1], [2], [3, 4], [7], [6], [5]], [[0, 1, 2, 3, 4], [7], [6], [5]], [[0, 1], [2], [3], [4, 7], [6], [5]], [[0, 1, 2, 3], [4, 7], [6], [5]], [[0], [1], [2], [3, 4, 7], [6], [5]], [[0], [1, 2], [3, 4, 7], [6], [5]], [[0, 1, 2], [3, 4, 7], [6], [5]], [[0, 1], [2, 3, 4, 7], [6], [5]], [[0], [1, 2, 3, 4, 7], [6], [5]], [[0, 1, 2, 3, 4, 7], [6], [5]]] := by decide +kernel

def out636 : List Schedule := []

theorem checked636 : fastSearch 2 12 [0, 2, 4, 3, 1, 7, 6, 5] = out636 := by decide +kernel

def out637 : List Schedule := []

theorem checked637 : fastSearch 2 12 [2, 0, 4, 3, 1, 7, 6, 5] = out637 := by decide +kernel

def out638 : List Schedule := []

theorem checked638 : fastSearch 2 12 [0, 2, 3, 1, 7, 4, 6, 5] = out638 := by decide +kernel

def out639 : List Schedule := []

theorem checked639 : fastSearch 2 11 [2, 7, 1, 0, 4, 3, 6, 5] = out639 := by decide +kernel

end MarkedDeterminantCoverage2
