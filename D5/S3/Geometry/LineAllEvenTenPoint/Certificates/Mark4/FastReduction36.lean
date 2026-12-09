/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction36
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction36.checked720
   digest: Kernel-checked exact fast sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out720 : List Schedule := []

theorem checked720 : fastSearch 4 8 [3, 0, 6, 7, 4, 2, 1, 5] = out720 := by decide +kernel

def out721 : List Schedule := []

theorem checked721 : fastSearch 4 8 [0, 6, 3, 7, 4, 2, 1, 5] = out721 := by decide +kernel

def out722 : List Schedule := []

theorem checked722 : fastSearch 4 8 [0, 3, 7, 6, 4, 2, 1, 5] = out722 := by decide +kernel

def out723 : List Schedule := []

theorem checked723 : fastSearch 4 8 [3, 0, 6, 7, 4, 1, 5, 2] = out723 := by decide +kernel

def out724 : List Schedule := [[[[0, 6], [3, 7], [4], [1], [5], [2]], [[6], [0, 7], [3], [4], [1, 5], [2]], [[6, 7], [0, 3, 4, 5], [1], [2]], [[7], [6], [5], [4], [3], [0, 1, 2]]], [[[0, 6], [3], [7], [4], [1, 5], [2]], [[6], [0, 3, 7], [4], [5], [1], [2]], [[6], [7], [3], [0, 4, 5], [1], [2]], [[6, 7], [3, 5], [4], [0], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]]]

theorem checked724 : fastSearch 4 8 [0, 6, 3, 7, 4, 1, 5, 2] = out724 := by decide +kernel

def out725 : List Schedule := []

theorem checked725 : fastSearch 4 8 [0, 3, 7, 6, 4, 1, 5, 2] = out725 := by decide +kernel

def out726 : List Schedule := []

theorem checked726 : fastSearch 4 8 [0, 3, 6, 7, 4, 5, 2, 1] = out726 := by decide +kernel

def out727 : List Schedule := []

theorem checked727 : fastSearch 4 8 [6, 3, 0, 7, 4, 5, 2, 1] = out727 := by decide +kernel

def out728 : List Schedule := []

theorem checked728 : fastSearch 4 8 [3, 0, 7, 6, 4, 5, 2, 1] = out728 := by decide +kernel

def out729 : List Schedule := []

theorem checked729 : fastSearch 4 8 [0, 7, 6, 3, 4, 5, 2, 1] = out729 := by decide +kernel

def out730 : List Schedule := []

theorem checked730 : fastSearch 4 8 [7, 6, 3, 0, 4, 5, 2, 1] = out730 := by decide +kernel

theorem next731 : fastNext 4 [0, 3, 6, 7, 4, 1, 2, 5] = [[[0, 3, 6], [7], [4], [1], [2], [5]], [[0, 3], [6, 7], [4], [1], [2], [5]], [[0], [3, 6, 7], [4], [1], [2], [5]], [[0, 3], [6], [7], [4], [1, 2], [5]], [[0], [3, 6], [7], [4], [1, 2], [5]], [[0], [3], [6, 7], [4], [1, 2], [5]], [[0, 3], [6], [7], [4], [1], [2, 5]], [[0], [3, 6], [7], [4], [1], [2, 5]], [[0], [3], [6, 7], [4], [1], [2, 5]], [[0], [3], [6], [7], [4], [1, 2, 5]], [[0, 3, 6], [7], [4], [1, 2, 5]], [[0, 3], [6, 7], [4], [1, 2, 5]], [[0], [3, 6, 7], [4], [1, 2, 5]], [[0, 3, 6, 7], [4], [1, 2, 5]]] := by decide +kernel

def out732 : List Schedule := [[[[6], [3], [0, 7], [4], [1], [2, 5]], [[6], [3, 7], [0], [4], [1, 5], [2]], [[6], [7], [3], [0, 4, 5], [1], [2]], [[6, 7], [3, 5], [4], [0], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]]]

theorem checked732 : fastSearch 4 9 [6, 3, 0, 7, 4, 1, 2, 5] = out732 := by decide +kernel

def out733 : List Schedule := []

theorem checked733 : fastSearch 4 9 [3, 0, 6, 7, 4, 1, 5, 2] = out733 := by decide +kernel

def out734 : List Schedule := [[[[0, 6], [3, 7], [4], [1], [5], [2]], [[6], [0, 7], [3], [4], [1, 5], [2]], [[6, 7], [0, 3, 4, 5], [1], [2]], [[7], [6], [5], [4], [3], [0, 1, 2]]], [[[0, 6], [3], [7], [4], [1, 5], [2]], [[6], [0, 3, 7], [4], [5], [1], [2]], [[6], [7], [3], [0, 4, 5], [1], [2]], [[6, 7], [3, 5], [4], [0], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]]]

theorem checked734 : fastSearch 4 9 [0, 6, 3, 7, 4, 1, 5, 2] = out734 := by decide +kernel

def out735 : List Schedule := []

theorem checked735 : fastSearch 4 9 [6, 3, 0, 7, 4, 1, 5, 2] = out735 := by decide +kernel

theorem next736 : fastNext 4 [0, 3, 6, 1, 4, 7, 2, 5] = [[[0, 3, 6], [1], [4], [7], [2], [5]], [[0, 3, 6], [1, 4], [7], [2], [5]], [[0, 3, 6], [1], [4, 7], [2], [5]], [[0], [3], [6], [1, 4, 7], [2], [5]], [[0, 3, 6], [1, 4, 7], [2], [5]], [[0, 3], [6], [1], [4], [7], [2, 5]], [[0], [3, 6], [1], [4], [7], [2, 5]], [[0, 3], [6], [1, 4, 7], [2, 5]], [[0], [3, 6], [1, 4, 7], [2, 5]], [[0, 3, 6], [1, 4, 7], [2, 5]]] := by decide +kernel

theorem next737 : fastNext 4 [0, 3, 1, 6, 4, 2, 7, 5] = [[[0, 3], [1, 6], [4], [2], [7], [5]], [[0, 3], [1], [6], [4], [2, 7], [5]], [[0], [3], [1, 6], [4], [2, 7], [5]]] := by decide +kernel

def out738 : List Schedule := [[[[6], [1], [0, 3], [4], [2, 7], [5]], [[6], [1], [3], [0, 4, 7], [2], [5]], [[6], [1], [3, 7], [4], [0], [2, 5]], [[6], [1, 7], [3], [4], [0, 5], [2]], [[6], [7], [1, 3, 4, 5], [0, 2]], [[6, 7], [5], [4], [3], [1, 2], [0]]]]

theorem checked738 : fastSearch 4 10 [6, 1, 0, 3, 4, 2, 7, 5] = out738 := by decide +kernel

def out739 : List Schedule := []

theorem checked739 : fastSearch 4 10 [6, 1, 0, 4, 3, 2, 7, 5] = out739 := by decide +kernel

end MarkedDeterminantCoverage4
