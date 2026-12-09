/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction35
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction35.checked700
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out700 : List Schedule := []

theorem checked700 : fastSearch 1 12 [2, 1, 0, 7, 4, 3, 6, 5] = out700 := by decide +kernel

def out701 : List Schedule := []

theorem checked701 : fastSearch 1 12 [1, 0, 7, 4, 3, 2, 6, 5] = out701 := by decide +kernel

def out702 : List Schedule := []

theorem checked702 : fastSearch 1 12 [0, 7, 4, 3, 2, 1, 6, 5] = out702 := by decide +kernel

def out703 : List Schedule := []

theorem checked703 : fastSearch 1 12 [7, 4, 3, 2, 1, 0, 6, 5] = out703 := by decide +kernel

theorem next704 : fastNext 1 [0, 1, 2, 3, 4, 7, 6, 5] = [[[0, 1, 2], [3], [4], [7], [6], [5]], [[0], [1], [2, 3, 4], [7], [6], [5]], [[0, 1], [2, 3, 4], [7], [6], [5]], [[0, 1, 2, 3, 4], [7], [6], [5]], [[0], [1], [2, 3], [4, 7], [6], [5]], [[0, 1, 2, 3], [4, 7], [6], [5]], [[0], [1], [2], [3, 4, 7], [6], [5]], [[0, 1], [2], [3, 4, 7], [6], [5]], [[0], [1, 2], [3, 4, 7], [6], [5]], [[0, 1, 2], [3, 4, 7], [6], [5]], [[0, 1], [2, 3, 4, 7], [6], [5]], [[0], [1, 2, 3, 4, 7], [6], [5]], [[0, 1, 2, 3, 4, 7], [6], [5]]] := by decide +kernel

def out705 : List Schedule := []

theorem checked705 : fastSearch 1 12 [1, 3, 2, 0, 4, 7, 6, 5] = out705 := by decide +kernel

def out706 : List Schedule := []

theorem checked706 : fastSearch 1 10 [1, 4, 2, 7, 0, 3, 6, 5] = out706 := by decide +kernel

def out707 : List Schedule := []

theorem checked707 : fastSearch 1 10 [1, 2, 4, 7, 0, 6, 3, 5] = out707 := by decide +kernel

def out708 : List Schedule := []

theorem checked708 : fastSearch 1 10 [4, 2, 1, 7, 0, 6, 3, 5] = out708 := by decide +kernel

theorem next709 : fastNext 1 [1, 2, 4, 0, 7, 3, 6, 5] = [[[1], [2, 4], [0, 7], [3], [6], [5]], [[1], [2, 4], [0], [7], [3, 6], [5]], [[1], [2], [4], [0, 7], [3, 6], [5]], [[1, 2, 4], [0, 7], [3, 6], [5]]] := by decide +kernel

theorem next710 : fastNext 1 [1, 2, 0, 4, 3, 7, 6, 5] = [[[1], [2], [0, 4], [3, 7], [6], [5]]] := by decide +kernel

def out711 : List Schedule := []

theorem checked711 : fastSearch 1 11 [1, 2, 7, 3, 0, 4, 6, 5] = out711 := by decide +kernel

def out712 : List Schedule := []

theorem checked712 : fastSearch 1 11 [2, 1, 7, 3, 0, 4, 6, 5] = out712 := by decide +kernel

def out713 : List Schedule := []

theorem checked713 : fastSearch 1 11 [1, 2, 3, 0, 7, 6, 4, 5] = out713 := by decide +kernel

def out714 : List Schedule := []

theorem checked714 : fastSearch 1 11 [1, 2, 0, 7, 3, 6, 4, 5] = out714 := by decide +kernel

theorem next715 : fastNext 1 [1, 2, 0, 3, 7, 4, 6, 5] = [[[1], [2], [0, 3, 7], [4], [6], [5]], [[1, 2], [0, 3, 7], [4], [6], [5]], [[1], [2], [0, 3], [7], [4, 6], [5]], [[1], [2], [0], [3, 7], [4, 6], [5]]] := by decide +kernel

def out716 : List Schedule := []

theorem checked716 : fastSearch 1 10 [1, 3, 7, 0, 4, 2, 6, 5] = out716 := by decide +kernel

def out717 : List Schedule := []

theorem checked717 : fastSearch 1 10 [1, 3, 7, 0, 2, 6, 4, 5] = out717 := by decide +kernel

def out718 : List Schedule := []

theorem checked718 : fastSearch 1 10 [1, 3, 0, 7, 6, 4, 2, 5] = out718 := by decide +kernel

def out719 : List Schedule := []

theorem checked719 : fastSearch 1 10 [3, 1, 0, 7, 6, 4, 2, 5] = out719 := by decide +kernel

end MarkedDeterminantCoverage1
