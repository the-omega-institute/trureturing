/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction35
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction35.checked700
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out700 : List Schedule := []

theorem checked700 : fastSearch 6 11 [2, 0, 5, 1, 7, 4, 6, 3] = out700 := by decide +kernel

theorem next701 : fastNext 6 [0, 2, 1, 5, 4, 7, 3, 6] = [[[0, 2], [1, 5], [4], [7], [3], [6]], [[0, 2], [1], [5], [4, 7], [3], [6]], [[0], [2], [1, 5], [4, 7], [3], [6]], [[0, 2], [1, 5], [4, 7], [3, 6]]] := by decide +kernel

def out702 : List Schedule := []

theorem checked702 : fastSearch 6 11 [5, 1, 0, 2, 4, 7, 3, 6] = out702 := by decide +kernel

def out703 : List Schedule := []

theorem checked703 : fastSearch 6 10 [5, 0, 4, 1, 2, 7, 3, 6] = out703 := by decide +kernel

def out704 : List Schedule := []

theorem checked704 : fastSearch 6 10 [5, 0, 1, 4, 7, 2, 3, 6] = out704 := by decide +kernel

def out705 : List Schedule := []

theorem checked705 : fastSearch 6 10 [0, 5, 4, 1, 7, 2, 3, 6] = out705 := by decide +kernel

def out706 : List Schedule := []

theorem checked706 : fastSearch 6 10 [5, 0, 4, 1, 7, 2, 6, 3] = out706 := by decide +kernel

theorem next707 : fastNext 6 [0, 5, 1, 4, 2, 7, 3, 6] = [[[0, 5], [1, 4], [2], [7], [3], [6]], [[0, 5], [1], [4], [2, 7], [3], [6]], [[0], [5], [1, 4], [2, 7], [3], [6]], [[0, 5], [1, 4], [2, 7], [3, 6]]] := by decide +kernel

def out708 : List Schedule := []

theorem checked708 : fastSearch 6 11 [0, 5, 1, 2, 7, 4, 3, 6] = out708 := by decide +kernel

def out709 : List Schedule := []

theorem checked709 : fastSearch 6 11 [0, 1, 5, 7, 4, 2, 3, 6] = out709 := by decide +kernel

def out710 : List Schedule := []

theorem checked710 : fastSearch 6 11 [5, 1, 0, 7, 4, 2, 3, 6] = out710 := by decide +kernel

def out711 : List Schedule := []

theorem checked711 : fastSearch 6 11 [5, 1, 0, 2, 4, 7, 6, 3] = out711 := by decide +kernel

def out712 : List Schedule := []

theorem checked712 : fastSearch 6 11 [0, 1, 5, 7, 4, 2, 6, 3] = out712 := by decide +kernel

def out713 : List Schedule := []

theorem checked713 : fastSearch 6 11 [5, 1, 0, 7, 4, 2, 6, 3] = out713 := by decide +kernel

theorem next714 : fastNext 6 [0, 1, 5, 2, 4, 7, 3, 6] = [[[0, 1, 5], [2], [4], [7], [3], [6]], [[0, 1], [5], [2, 4], [7], [3], [6]], [[0], [1, 5], [2, 4], [7], [3], [6]], [[0, 1], [5], [2], [4, 7], [3], [6]], [[0], [1, 5], [2], [4, 7], [3], [6]], [[0], [1], [5], [2, 4, 7], [3], [6]], [[0, 1, 5], [2, 4, 7], [3], [6]], [[0, 1, 5], [2], [4], [7], [3, 6]], [[0], [1], [5], [2, 4, 7], [3, 6]], [[0, 1, 5], [2, 4, 7], [3, 6]]] := by decide +kernel

theorem next715 : fastNext 6 [0, 1, 2, 5, 4, 3, 7, 6] = [[[0, 1, 2], [5], [4], [3], [7], [6]], [[0, 1], [2, 5], [4], [3], [7], [6]], [[0], [1, 2, 5], [4], [3], [7], [6]], [[0, 1], [2], [5], [4], [3, 7], [6]], [[0], [1, 2], [5], [4], [3, 7], [6]], [[0], [1], [2, 5], [4], [3, 7], [6]]] := by decide +kernel

def out716 : List Schedule := []

theorem checked716 : fastSearch 6 13 [2, 1, 0, 5, 4, 3, 7, 6] = out716 := by decide +kernel

def out717 : List Schedule := []

theorem checked717 : fastSearch 6 13 [0, 1, 5, 4, 3, 2, 7, 6] = out717 := by decide +kernel

def out718 : List Schedule := []

theorem checked718 : fastSearch 6 13 [1, 0, 5, 4, 3, 2, 7, 6] = out718 := by decide +kernel

def out719 : List Schedule := []

theorem checked719 : fastSearch 6 13 [0, 5, 4, 3, 2, 1, 7, 6] = out719 := by decide +kernel

end MarkedDeterminantCoverage6
