/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction31
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction31.next620
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next620 : fastNext 1 [0, 1, 2, 5, 7, 3, 6, 4] = [[[0, 1, 2], [5], [7], [3], [6], [4]], [[0], [1], [2, 5, 7], [3], [6], [4]], [[0, 1], [2, 5, 7], [3], [6], [4]], [[0, 1, 2, 5, 7], [3], [6], [4]], [[0], [1], [2, 5], [7], [3, 6], [4]], [[0, 1, 2, 5], [7], [3, 6], [4]], [[0], [1], [2], [5, 7], [3, 6], [4]], [[0, 1, 2], [5, 7], [3, 6], [4]], [[0], [1, 2, 5, 7], [3, 6], [4]], [[0, 1, 2, 5, 7], [3, 6], [4]]] := by decide +kernel

def out621 : List Schedule := []

theorem checked621 : fastSearch 1 11 [2, 1, 0, 5, 7, 3, 6, 4] = out621 := by decide +kernel

def out622 : List Schedule := []

theorem checked622 : fastSearch 1 10 [1, 5, 0, 7, 2, 3, 6, 4] = out622 := by decide +kernel

def out623 : List Schedule := []

theorem checked623 : fastSearch 1 10 [1, 5, 0, 2, 7, 6, 3, 4] = out623 := by decide +kernel

def out624 : List Schedule := []

theorem checked624 : fastSearch 1 10 [1, 0, 5, 7, 2, 6, 3, 4] = out624 := by decide +kernel

theorem next625 : fastNext 1 [1, 0, 5, 2, 7, 3, 6, 4] = [[[1], [0, 5], [2, 7], [3], [6], [4]], [[1], [0, 5], [2], [7], [3, 6], [4]], [[1], [0], [5], [2, 7], [3, 6], [4]]] := by decide +kernel

def out626 : List Schedule := []

theorem checked626 : fastSearch 1 11 [0, 5, 2, 1, 7, 3, 6, 4] = out626 := by decide +kernel

def out627 : List Schedule := []

theorem checked627 : fastSearch 1 11 [5, 2, 1, 0, 7, 3, 6, 4] = out627 := by decide +kernel

theorem next628 : fastNext 1 [0, 1, 2, 5, 3, 7, 4, 6] = [[[0, 1, 2], [5], [3], [7], [4], [6]], [[0], [1], [2, 5], [3, 7], [4], [6]], [[0, 1, 2, 5], [3, 7], [4], [6]], [[0], [1], [2, 5], [3], [7], [4, 6]], [[0, 1, 2, 5], [3], [7], [4, 6]], [[0], [1], [2], [5], [3, 7], [4, 6]], [[0, 1, 2], [5], [3, 7], [4, 6]], [[0, 1], [2, 5], [3, 7], [4, 6]], [[0], [1, 2, 5], [3, 7], [4, 6]], [[0, 1, 2, 5], [3, 7], [4, 6]]] := by decide +kernel

def out629 : List Schedule := []

theorem checked629 : fastSearch 1 12 [2, 1, 0, 5, 3, 7, 4, 6] = out629 := by decide +kernel

def out630 : List Schedule := []

theorem checked630 : fastSearch 1 12 [0, 5, 3, 2, 1, 7, 4, 6] = out630 := by decide +kernel

def out631 : List Schedule := []

theorem checked631 : fastSearch 1 12 [5, 3, 2, 1, 0, 7, 4, 6] = out631 := by decide +kernel

theorem next632 : fastNext 1 [0, 1, 2, 3, 5, 4, 7, 6] = [[[0, 1, 2], [3], [5], [4], [7], [6]], [[0], [1], [2, 3, 5], [4], [7], [6]], [[0, 1], [2, 3, 5], [4], [7], [6]], [[0, 1, 2, 3, 5], [4], [7], [6]], [[0], [1], [2, 3], [5], [4, 7], [6]], [[0, 1, 2, 3], [5], [4, 7], [6]], [[0], [1], [2], [3, 5], [4, 7], [6]], [[0, 1, 2], [3, 5], [4, 7], [6]], [[0], [1, 2, 3, 5], [4, 7], [6]], [[0, 1, 2, 3, 5], [4, 7], [6]]] := by decide +kernel

def out633 : List Schedule := []

theorem checked633 : fastSearch 1 13 [2, 1, 0, 3, 5, 4, 7, 6] = out633 := by decide +kernel

def out634 : List Schedule := []

theorem checked634 : fastSearch 1 11 [1, 3, 5, 0, 4, 2, 7, 6] = out634 := by decide +kernel

def out635 : List Schedule := []

theorem checked635 : fastSearch 1 10 [1, 5, 3, 2, 0, 7, 4, 6] = out635 := by decide +kernel

def out636 : List Schedule := []

theorem checked636 : fastSearch 1 10 [1, 5, 3, 0, 7, 2, 4, 6] = out636 := by decide +kernel

def out637 : List Schedule := []

theorem checked637 : fastSearch 1 10 [1, 3, 5, 7, 2, 0, 4, 6] = out637 := by decide +kernel

def out638 : List Schedule := []

theorem checked638 : fastSearch 1 10 [3, 1, 5, 7, 2, 0, 4, 6] = out638 := by decide +kernel

def out639 : List Schedule := []

theorem checked639 : fastSearch 1 10 [5, 3, 1, 7, 2, 0, 4, 6] = out639 := by decide +kernel

end MarkedDeterminantCoverage1
