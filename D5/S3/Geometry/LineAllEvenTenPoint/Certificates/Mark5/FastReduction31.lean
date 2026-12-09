/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction31
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction31.checked620
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out620 : List Schedule := []

theorem checked620 : fastSearch 5 10 [0, 4, 7, 2, 3, 1, 6, 5] = out620 := by decide +kernel

def out621 : List Schedule := []

theorem checked621 : fastSearch 5 10 [4, 0, 2, 7, 1, 6, 3, 5] = out621 := by decide +kernel

def out622 : List Schedule := []

theorem checked622 : fastSearch 5 10 [0, 4, 7, 2, 1, 6, 3, 5] = out622 := by decide +kernel

def out623 : List Schedule := []

theorem checked623 : fastSearch 5 10 [0, 4, 2, 7, 6, 3, 1, 5] = out623 := by decide +kernel

def out624 : List Schedule := []

theorem checked624 : fastSearch 5 10 [4, 0, 7, 2, 6, 3, 1, 5] = out624 := by decide +kernel

theorem next625 : fastNext 5 [0, 4, 2, 7, 1, 3, 6, 5] = [[[0, 4], [2, 7], [1], [3], [6], [5]], [[0, 4], [2], [7], [1, 3], [6], [5]], [[0], [4], [2, 7], [1, 3], [6], [5]], [[0, 4], [2], [7], [1], [3, 6], [5]], [[0], [4], [2, 7], [1], [3, 6], [5]], [[0], [4], [2], [7], [1, 3, 6], [5]], [[0, 4], [2, 7], [1, 3, 6], [5]]] := by decide +kernel

def out626 : List Schedule := []

theorem checked626 : fastSearch 5 11 [0, 4, 2, 1, 7, 6, 3, 5] = out626 := by decide +kernel

def out627 : List Schedule := []

theorem checked627 : fastSearch 5 10 [4, 2, 0, 7, 1, 6, 3, 5] = out627 := by decide +kernel

def out628 : List Schedule := []

theorem checked628 : fastSearch 5 10 [0, 7, 4, 2, 1, 6, 3, 5] = out628 := by decide +kernel

def out629 : List Schedule := []

theorem checked629 : fastSearch 5 10 [2, 0, 4, 7, 6, 1, 3, 5] = out629 := by decide +kernel

def out630 : List Schedule := []

theorem checked630 : fastSearch 5 10 [0, 4, 2, 7, 6, 1, 3, 5] = out630 := by decide +kernel

def out631 : List Schedule := []

theorem checked631 : fastSearch 5 10 [0, 2, 7, 4, 6, 1, 3, 5] = out631 := by decide +kernel

def out632 : List Schedule := []

theorem checked632 : fastSearch 5 10 [4, 2, 0, 7, 1, 6, 5, 3] = out632 := by decide +kernel

def out633 : List Schedule := []

theorem checked633 : fastSearch 5 10 [0, 7, 4, 2, 1, 6, 5, 3] = out633 := by decide +kernel

def out634 : List Schedule := []

theorem checked634 : fastSearch 5 10 [7, 4, 2, 0, 1, 6, 5, 3] = out634 := by decide +kernel

def out635 : List Schedule := []

theorem checked635 : fastSearch 5 10 [2, 0, 7, 4, 6, 1, 5, 3] = out635 := by decide +kernel

def out636 : List Schedule := []

theorem checked636 : fastSearch 5 10 [7, 4, 2, 0, 6, 1, 5, 3] = out636 := by decide +kernel

theorem next637 : fastNext 5 [0, 2, 4, 7, 1, 6, 3, 5] = [[[0, 2, 4], [7], [1], [6], [3], [5]], [[0, 2], [4, 7], [1], [6], [3], [5]], [[0], [2, 4, 7], [1], [6], [3], [5]], [[0, 2], [4], [7], [1, 6], [3], [5]], [[0], [2, 4], [7], [1, 6], [3], [5]], [[0], [2], [4, 7], [1, 6], [3], [5]], [[0, 2, 4], [7], [1], [6], [3, 5]], [[0], [2, 4, 7], [1], [6], [3, 5]], [[0, 2, 4, 7], [1], [6], [3, 5]], [[0, 2], [4, 7], [1, 6], [3, 5]], [[0, 2, 4, 7], [1, 6], [3, 5]]] := by decide +kernel

def out638 : List Schedule := []

theorem checked638 : fastSearch 5 11 [4, 2, 0, 7, 1, 6, 3, 5] = out638 := by decide +kernel

theorem next639 : fastNext 5 [0, 2, 4, 1, 7, 3, 6, 5] = [[[0, 2, 4], [1], [7], [3], [6], [5]], [[0, 2], [4], [1, 7], [3], [6], [5]], [[0], [2, 4], [1, 7], [3], [6], [5]], [[0, 2], [4], [1], [7], [3, 6], [5]], [[0], [2, 4], [1], [7], [3, 6], [5]], [[0], [2], [4], [1, 7], [3, 6], [5]], [[0, 2, 4], [1, 7], [3, 6], [5]]] := by decide +kernel

end MarkedDeterminantCoverage5
