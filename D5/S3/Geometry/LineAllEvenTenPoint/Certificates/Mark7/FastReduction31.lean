/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction31
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction31.checked620
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out620 : List Schedule := []

theorem checked620 : fastSearch 7 10 [5, 4, 2, 0, 1, 6, 7, 3] = out620 := by decide +kernel

def out621 : List Schedule := []

theorem checked621 : fastSearch 7 10 [2, 0, 5, 4, 6, 1, 7, 3] = out621 := by decide +kernel

def out622 : List Schedule := []

theorem checked622 : fastSearch 7 10 [5, 4, 2, 0, 6, 1, 7, 3] = out622 := by decide +kernel

theorem next623 : fastNext 7 [0, 2, 4, 5, 1, 6, 3, 7] = [[[0, 2, 4], [5], [1], [6], [3], [7]], [[0, 2], [4, 5], [1], [6], [3], [7]], [[0], [2, 4, 5], [1], [6], [3], [7]], [[0, 2], [4], [5], [1, 6], [3], [7]], [[0], [2, 4], [5], [1, 6], [3], [7]], [[0], [2], [4, 5], [1, 6], [3], [7]], [[0, 2, 4], [5], [1], [6], [3, 7]], [[0], [2, 4, 5], [1], [6], [3, 7]], [[0, 2, 4, 5], [1], [6], [3, 7]], [[0, 2], [4, 5], [1, 6], [3, 7]], [[0, 2, 4, 5], [1, 6], [3, 7]]] := by decide +kernel

def out624 : List Schedule := []

theorem checked624 : fastSearch 7 11 [4, 2, 0, 5, 1, 6, 3, 7] = out624 := by decide +kernel

def out625 : List Schedule := []

theorem checked625 : fastSearch 7 11 [4, 2, 0, 1, 5, 3, 7, 6] = out625 := by decide +kernel

def out626 : List Schedule := []

theorem checked626 : fastSearch 7 11 [4, 2, 0, 1, 5, 7, 6, 3] = out626 := by decide +kernel

def out627 : List Schedule := []

theorem checked627 : fastSearch 7 11 [2, 0, 4, 5, 1, 7, 6, 3] = out627 := by decide +kernel

def out628 : List Schedule := []

theorem checked628 : fastSearch 7 11 [0, 4, 2, 5, 1, 7, 6, 3] = out628 := by decide +kernel

def out629 : List Schedule := []

theorem checked629 : fastSearch 7 11 [4, 2, 0, 5, 1, 7, 6, 3] = out629 := by decide +kernel

theorem next630 : fastNext 7 [0, 2, 4, 1, 5, 3, 6, 7] = [[[0, 2, 4], [1], [5], [3], [6], [7]], [[0, 2], [4], [1, 5], [3], [6], [7]], [[0], [2, 4], [1, 5], [3], [6], [7]], [[0, 2], [4], [1], [5], [3, 6], [7]], [[0], [2, 4], [1], [5], [3, 6], [7]], [[0], [2], [4], [1, 5], [3, 6], [7]], [[0, 2, 4], [1, 5], [3, 6], [7]], [[0, 2, 4], [1], [5], [3], [6, 7]], [[0, 2, 4], [1], [5], [3, 6, 7]], [[0, 2], [4], [1, 5], [3, 6, 7]], [[0], [2, 4], [1, 5], [3, 6, 7]], [[0, 2, 4], [1, 5], [3, 6, 7]]] := by decide +kernel

def out631 : List Schedule := []

theorem checked631 : fastSearch 7 11 [2, 4, 1, 0, 3, 6, 5, 7] = out631 := by decide +kernel

def out632 : List Schedule := []

theorem checked632 : fastSearch 7 9 [4, 2, 6, 0, 1, 3, 5, 7] = out632 := by decide +kernel

def out633 : List Schedule := []

theorem checked633 : fastSearch 7 9 [2, 4, 6, 0, 3, 1, 5, 7] = out633 := by decide +kernel

def out634 : List Schedule := []

theorem checked634 : fastSearch 7 9 [4, 2, 0, 6, 1, 5, 3, 7] = out634 := by decide +kernel

def out635 : List Schedule := []

theorem checked635 : fastSearch 7 9 [2, 4, 6, 0, 1, 5, 3, 7] = out635 := by decide +kernel

def out636 : List Schedule := []

theorem checked636 : fastSearch 7 9 [2, 4, 0, 6, 5, 3, 1, 7] = out636 := by decide +kernel

def out637 : List Schedule := []

theorem checked637 : fastSearch 7 9 [4, 2, 6, 0, 5, 3, 1, 7] = out637 := by decide +kernel

def out638 : List Schedule := []

theorem checked638 : fastSearch 7 9 [4, 2, 6, 0, 3, 1, 7, 5] = out638 := by decide +kernel

def out639 : List Schedule := []

theorem checked639 : fastSearch 7 9 [4, 2, 6, 0, 1, 7, 5, 3] = out639 := by decide +kernel

end MarkedDeterminantCoverage7
