/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction31
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction31.checked620
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out620 : List Schedule := []

theorem checked620 : fastSearch 0 11 [5, 3, 1, 0, 7, 4, 2, 6] = out620 := by decide +kernel

theorem next621 : fastNext 0 [0, 1, 3, 5, 2, 4, 7, 6] = [[[0], [1, 3, 5], [2], [4], [7], [6]], [[0], [1, 3], [5], [2, 4], [7], [6]], [[0], [1], [3, 5], [2, 4], [7], [6]], [[0, 1, 3, 5], [2, 4], [7], [6]], [[0], [1, 3], [5], [2], [4, 7], [6]], [[0], [1], [3, 5], [2], [4, 7], [6]], [[0, 1, 3, 5], [2], [4, 7], [6]], [[0], [1], [3], [5], [2, 4, 7], [6]], [[0, 1], [3], [5], [2, 4, 7], [6]], [[0, 1, 3], [5], [2, 4, 7], [6]], [[0], [1, 3, 5], [2, 4, 7], [6]], [[0, 1, 3, 5], [2, 4, 7], [6]]] := by decide +kernel

def out622 : List Schedule := []

theorem checked622 : fastSearch 0 12 [3, 1, 0, 5, 2, 4, 7, 6] = out622 := by decide +kernel

def out623 : List Schedule := []

theorem checked623 : fastSearch 0 11 [0, 3, 1, 2, 7, 5, 6, 4] = out623 := by decide +kernel

def out624 : List Schedule := []

theorem checked624 : fastSearch 0 11 [0, 1, 3, 7, 5, 2, 6, 4] = out624 := by decide +kernel

def out625 : List Schedule := []

theorem checked625 : fastSearch 0 11 [1, 0, 3, 7, 5, 2, 6, 4] = out625 := by decide +kernel

def out626 : List Schedule := []

theorem checked626 : fastSearch 0 11 [3, 1, 0, 7, 5, 2, 6, 4] = out626 := by decide +kernel

theorem next627 : fastNext 0 [0, 1, 3, 2, 5, 7, 6, 4] = [[[0], [1, 3], [2, 5], [7], [6], [4]], [[0], [1, 3], [2], [5, 7], [6], [4]], [[0], [1], [3], [2, 5, 7], [6], [4]], [[0, 1], [3], [2, 5, 7], [6], [4]], [[0, 1, 3], [2, 5, 7], [6], [4]]] := by decide +kernel

def out628 : List Schedule := []

theorem checked628 : fastSearch 0 12 [1, 0, 3, 2, 5, 7, 6, 4] = out628 := by decide +kernel

def out629 : List Schedule := []

theorem checked629 : fastSearch 0 12 [3, 1, 0, 2, 5, 7, 6, 4] = out629 := by decide +kernel

def out630 : List Schedule := []

theorem checked630 : fastSearch 0 12 [0, 3, 1, 5, 2, 7, 6, 4] = out630 := by decide +kernel

def out631 : List Schedule := []

theorem checked631 : fastSearch 0 12 [3, 1, 0, 5, 2, 7, 6, 4] = out631 := by decide +kernel

theorem next632 : fastNext 0 [0, 1, 3, 2, 5, 4, 6, 7] = [[[0], [1, 3], [2, 5], [4], [6], [7]], [[0], [1, 3], [2], [5], [4, 6], [7]], [[0], [1], [3], [2, 5], [4, 6], [7]], [[0, 1, 3], [2, 5], [4, 6], [7]], [[0], [1, 3], [2], [5], [4], [6, 7]], [[0], [1], [3], [2, 5], [4], [6, 7]], [[0, 1, 3], [2, 5], [4], [6, 7]], [[0], [1], [3], [2], [5], [4, 6, 7]], [[0, 1], [3], [2], [5], [4, 6, 7]], [[0, 1, 3], [2], [5], [4, 6, 7]], [[0], [1, 3], [2, 5], [4, 6, 7]], [[0, 1, 3], [2, 5], [4, 6, 7]]] := by decide +kernel

def out633 : List Schedule := []

theorem checked633 : fastSearch 0 13 [3, 2, 1, 0, 5, 4, 6, 7] = out633 := by decide +kernel

def out634 : List Schedule := []

theorem checked634 : fastSearch 0 12 [0, 5, 2, 1, 4, 3, 6, 7] = out634 := by decide +kernel

def out635 : List Schedule := []

theorem checked635 : fastSearch 0 10 [0, 5, 2, 6, 1, 4, 3, 7] = out635 := by decide +kernel

def out636 : List Schedule := []

theorem checked636 : fastSearch 0 10 [0, 5, 2, 1, 6, 4, 7, 3] = out636 := by decide +kernel

def out637 : List Schedule := []

theorem checked637 : fastSearch 0 10 [0, 2, 5, 6, 1, 4, 7, 3] = out637 := by decide +kernel

def out638 : List Schedule := []

theorem checked638 : fastSearch 0 10 [5, 2, 0, 6, 1, 4, 7, 3] = out638 := by decide +kernel

theorem next639 : fastNext 0 [0, 2, 5, 1, 6, 4, 3, 7] = [[[0], [2, 5], [1, 6], [4], [3], [7]], [[0], [2, 5], [1], [6], [4], [3, 7]], [[0], [2], [5], [1, 6], [4], [3, 7]], [[0, 2, 5], [1, 6], [4], [3, 7]]] := by decide +kernel

end MarkedDeterminantCoverage0
