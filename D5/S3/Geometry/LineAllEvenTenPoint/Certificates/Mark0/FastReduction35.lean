/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction35
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction35.checked700
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out700 : List Schedule := []

theorem checked700 : fastSearch 0 13 [5, 4, 3, 2, 1, 0, 6, 7] = out700 := by decide +kernel

def out701 : List Schedule := []

theorem checked701 : fastSearch 0 11 [0, 4, 2, 3, 6, 1, 5, 7] = out701 := by decide +kernel

def out702 : List Schedule := []

theorem checked702 : fastSearch 0 11 [0, 4, 2, 3, 1, 6, 7, 5] = out702 := by decide +kernel

def out703 : List Schedule := []

theorem checked703 : fastSearch 0 10 [0, 4, 2, 3, 6, 7, 1, 5] = out703 := by decide +kernel

def out704 : List Schedule := []

theorem checked704 : fastSearch 0 10 [0, 2, 4, 6, 3, 7, 1, 5] = out704 := by decide +kernel

def out705 : List Schedule := []

theorem checked705 : fastSearch 0 10 [4, 2, 0, 6, 3, 7, 1, 5] = out705 := by decide +kernel

theorem next706 : fastNext 0 [0, 2, 4, 3, 6, 1, 7, 5] = [[[0], [2, 4], [3, 6], [1], [7], [5]], [[0], [2, 4], [3], [6], [1, 7], [5]], [[0], [2], [4], [3, 6], [1, 7], [5]], [[0, 2, 4], [3, 6], [1, 7], [5]]] := by decide +kernel

def out707 : List Schedule := []

theorem checked707 : fastSearch 0 11 [4, 2, 0, 3, 6, 1, 7, 5] = out707 := by decide +kernel

theorem next708 : fastNext 0 [0, 2, 4, 3, 1, 6, 5, 7] = [[[0], [2, 4], [3], [1, 6], [5], [7]], [[0], [2, 4], [3], [1], [6], [5, 7]], [[0], [2], [4], [3], [1, 6], [5, 7]], [[0, 2, 4], [3], [1, 6], [5, 7]]] := by decide +kernel

def out709 : List Schedule := []

theorem checked709 : fastSearch 0 12 [2, 0, 4, 3, 1, 6, 5, 7] = out709 := by decide +kernel

def out710 : List Schedule := []

theorem checked710 : fastSearch 0 10 [0, 3, 6, 2, 4, 1, 5, 7] = out710 := by decide +kernel

def out711 : List Schedule := []

theorem checked711 : fastSearch 0 10 [0, 3, 6, 2, 1, 5, 4, 7] = out711 := by decide +kernel

def out712 : List Schedule := []

theorem checked712 : fastSearch 0 10 [3, 0, 2, 6, 5, 4, 1, 7] = out712 := by decide +kernel

def out713 : List Schedule := []

theorem checked713 : fastSearch 0 10 [0, 3, 6, 2, 1, 4, 7, 5] = out713 := by decide +kernel

def out714 : List Schedule := []

theorem checked714 : fastSearch 0 10 [0, 3, 2, 6, 4, 1, 7, 5] = out714 := by decide +kernel

def out715 : List Schedule := []

theorem checked715 : fastSearch 0 10 [3, 0, 6, 2, 4, 1, 7, 5] = out715 := by decide +kernel

def out716 : List Schedule := []

theorem checked716 : fastSearch 0 10 [0, 3, 2, 6, 1, 7, 5, 4] = out716 := by decide +kernel

def out717 : List Schedule := []

theorem checked717 : fastSearch 0 10 [3, 0, 2, 6, 1, 7, 5, 4] = out717 := by decide +kernel

def out718 : List Schedule := []

theorem checked718 : fastSearch 0 10 [3, 0, 2, 6, 7, 5, 4, 1] = out718 := by decide +kernel

def out719 : List Schedule := []

theorem checked719 : fastSearch 0 10 [3, 0, 6, 2, 7, 5, 4, 1] = out719 := by decide +kernel

end MarkedDeterminantCoverage0
