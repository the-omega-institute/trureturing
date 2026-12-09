/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction35
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction35.checked700
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out700 : List Schedule := []

theorem checked700 : fastSearch 7 11 [4, 0, 3, 1, 5, 7, 6, 2] = out700 := by decide +kernel

def out701 : List Schedule := []

theorem checked701 : fastSearch 7 11 [4, 0, 1, 5, 3, 7, 6, 2] = out701 := by decide +kernel

def out702 : List Schedule := []

theorem checked702 : fastSearch 7 11 [0, 4, 5, 3, 1, 7, 6, 2] = out702 := by decide +kernel

def out703 : List Schedule := []

theorem checked703 : fastSearch 7 11 [4, 0, 5, 3, 1, 7, 6, 2] = out703 := by decide +kernel

theorem next704 : fastNext 7 [0, 4, 1, 3, 5, 2, 6, 7] = [[[0, 4], [1, 3], [5], [2], [6], [7]], [[0, 4], [1], [3, 5], [2], [6], [7]], [[0], [4], [1, 3, 5], [2], [6], [7]], [[0, 4], [1], [3], [5], [2, 6], [7]], [[0], [4], [1, 3], [5], [2, 6], [7]], [[0], [4], [1], [3, 5], [2, 6], [7]], [[0, 4], [1, 3, 5], [2, 6], [7]], [[0], [4], [1, 3, 5], [2], [6, 7]], [[0, 4], [1, 3], [5], [2, 6, 7]], [[0, 4], [1], [3, 5], [2, 6, 7]], [[0], [4], [1, 3, 5], [2, 6, 7]], [[0, 4], [1, 3, 5], [2, 6, 7]]] := by decide +kernel

def out705 : List Schedule := []

theorem checked705 : fastSearch 7 10 [4, 1, 3, 0, 6, 2, 5, 7] = out705 := by decide +kernel

def out706 : List Schedule := []

theorem checked706 : fastSearch 7 10 [4, 1, 0, 6, 3, 2, 5, 7] = out706 := by decide +kernel

def out707 : List Schedule := []

theorem checked707 : fastSearch 7 10 [1, 4, 6, 3, 0, 2, 5, 7] = out707 := by decide +kernel

def out708 : List Schedule := []

theorem checked708 : fastSearch 7 10 [1, 4, 0, 6, 3, 5, 2, 7] = out708 := by decide +kernel

def out709 : List Schedule := []

theorem checked709 : fastSearch 7 10 [4, 1, 6, 3, 0, 5, 2, 7] = out709 := by decide +kernel

def out710 : List Schedule := []

theorem checked710 : fastSearch 7 10 [1, 4, 6, 3, 0, 2, 7, 5] = out710 := by decide +kernel

def out711 : List Schedule := []

theorem checked711 : fastSearch 7 10 [4, 1, 3, 0, 6, 7, 5, 2] = out711 := by decide +kernel

def out712 : List Schedule := []

theorem checked712 : fastSearch 7 10 [4, 1, 0, 6, 3, 7, 5, 2] = out712 := by decide +kernel

def out713 : List Schedule := []

theorem checked713 : fastSearch 7 10 [1, 4, 6, 3, 0, 7, 5, 2] = out713 := by decide +kernel

def out714 : List Schedule := []

theorem checked714 : fastSearch 7 10 [4, 1, 6, 3, 0, 7, 5, 2] = out714 := by decide +kernel

theorem next715 : fastNext 7 [1, 4, 0, 3, 6, 2, 5, 7] = [[[1, 4], [0, 3], [6], [2], [5], [7]], [[1, 4], [0], [3, 6], [2], [5], [7]], [[1], [4], [0, 3, 6], [2], [5], [7]], [[1, 4], [0], [3], [6], [2, 5], [7]], [[1], [4], [0, 3], [6], [2, 5], [7]], [[1], [4], [0], [3, 6], [2, 5], [7]], [[1, 4], [0, 3, 6], [2, 5], [7]], [[1], [4], [0, 3, 6], [2], [5, 7]], [[1, 4], [0, 3], [6], [2, 5, 7]], [[1, 4], [0], [3, 6], [2, 5, 7]], [[1], [4], [0, 3, 6], [2, 5, 7]], [[1, 4], [0, 3, 6], [2, 5, 7]]] := by decide +kernel

theorem next716 : fastNext 7 [1, 0, 4, 3, 2, 6, 5, 7] = [[[1], [0, 4], [3], [2, 6], [5], [7]]] := by decide +kernel

def out717 : List Schedule := []

theorem checked717 : fastSearch 7 11 [4, 0, 3, 1, 2, 6, 5, 7] = out717 := by decide +kernel

def out718 : List Schedule := []

theorem checked718 : fastSearch 7 11 [4, 0, 1, 3, 6, 2, 5, 7] = out718 := by decide +kernel

def out719 : List Schedule := []

theorem checked719 : fastSearch 7 10 [4, 0, 3, 6, 1, 2, 5, 7] = out719 := by decide +kernel

end MarkedDeterminantCoverage7
