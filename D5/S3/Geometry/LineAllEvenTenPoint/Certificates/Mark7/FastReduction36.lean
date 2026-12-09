/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction36
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction36.checked720
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out720 : List Schedule := []

theorem checked720 : fastSearch 7 10 [4, 0, 3, 1, 6, 5, 2, 7] = out720 := by decide +kernel

def out721 : List Schedule := []

theorem checked721 : fastSearch 7 10 [0, 4, 3, 6, 1, 5, 2, 7] = out721 := by decide +kernel

def out722 : List Schedule := []

theorem checked722 : fastSearch 7 10 [4, 0, 3, 6, 1, 7, 5, 2] = out722 := by decide +kernel

theorem next723 : fastNext 7 [0, 4, 3, 1, 6, 2, 5, 7] = [[[0, 4], [3], [1, 6], [2], [5], [7]], [[0, 4], [3], [1], [6], [2, 5], [7]], [[0], [4], [3], [1, 6], [2, 5], [7]], [[0, 4], [3], [1, 6], [2, 5, 7]]] := by decide +kernel

def out724 : List Schedule := []

theorem checked724 : fastSearch 7 11 [4, 0, 3, 1, 6, 2, 7, 5] = out724 := by decide +kernel

theorem next725 : fastNext 7 [0, 4, 1, 3, 2, 6, 5, 7] = [[[0, 4], [1, 3], [2], [6], [5], [7]], [[0, 4], [1], [3], [2, 6], [5], [7]], [[0], [4], [1, 3], [2, 6], [5], [7]], [[0, 4], [1, 3], [2, 6], [5, 7]]] := by decide +kernel

def out726 : List Schedule := []

theorem checked726 : fastSearch 7 12 [0, 1, 4, 3, 6, 5, 2, 7] = out726 := by decide +kernel

def out727 : List Schedule := []

theorem checked727 : fastSearch 7 12 [4, 1, 0, 3, 6, 5, 2, 7] = out727 := by decide +kernel

def out728 : List Schedule := []

theorem checked728 : fastSearch 7 12 [4, 1, 0, 3, 2, 5, 7, 6] = out728 := by decide +kernel

def out729 : List Schedule := []

theorem checked729 : fastSearch 7 12 [4, 1, 0, 3, 2, 7, 6, 5] = out729 := by decide +kernel

def out730 : List Schedule := []

theorem checked730 : fastSearch 7 12 [1, 0, 4, 3, 7, 6, 5, 2] = out730 := by decide +kernel

def out731 : List Schedule := []

theorem checked731 : fastSearch 7 12 [0, 4, 1, 3, 7, 6, 5, 2] = out731 := by decide +kernel

def out732 : List Schedule := []

theorem checked732 : fastSearch 7 12 [4, 1, 0, 3, 7, 6, 5, 2] = out732 := by decide +kernel

theorem next733 : fastNext 7 [0, 1, 4, 3, 2, 5, 6, 7] = [[[0, 1, 4], [3], [2], [5], [6], [7]], [[0, 1], [4], [3], [2, 5], [6], [7]], [[0], [1, 4], [3], [2, 5], [6], [7]], [[0, 1], [4], [3], [2], [5, 6], [7]], [[0], [1, 4], [3], [2], [5, 6], [7]], [[0], [1], [4], [3], [2, 5, 6], [7]], [[0, 1, 4], [3], [2, 5, 6], [7]], [[0, 1, 4], [3], [2], [5], [6, 7]], [[0, 1, 4], [3], [2], [5, 6, 7]], [[0, 1], [4], [3], [2, 5, 6, 7]], [[0], [1, 4], [3], [2, 5, 6, 7]], [[0, 1, 4], [3], [2, 5, 6, 7]]] := by decide +kernel

def out734 : List Schedule := []

theorem checked734 : fastSearch 7 13 [4, 3, 2, 1, 0, 5, 6, 7] = out734 := by decide +kernel

def out735 : List Schedule := []

theorem checked735 : fastSearch 7 11 [3, 1, 2, 5, 0, 4, 6, 7] = out735 := by decide +kernel

def out736 : List Schedule := []

theorem checked736 : fastSearch 7 11 [3, 1, 2, 0, 5, 6, 4, 7] = out736 := by decide +kernel

def out737 : List Schedule := []

theorem checked737 : fastSearch 7 10 [3, 1, 2, 5, 6, 0, 4, 7] = out737 := by decide +kernel

def out738 : List Schedule := []

theorem checked738 : fastSearch 7 10 [1, 3, 5, 2, 6, 0, 4, 7] = out738 := by decide +kernel

def out739 : List Schedule := []

theorem checked739 : fastSearch 7 10 [3, 1, 5, 2, 6, 0, 7, 4] = out739 := by decide +kernel

end MarkedDeterminantCoverage7
