/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction37
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction37.checked740
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out740 : List Schedule := []

theorem checked740 : fastSearch 3 10 [6, 1, 3, 2, 0, 5, 4, 7] = out740 := by decide +kernel

def out741 : List Schedule := []

theorem checked741 : fastSearch 3 10 [6, 1, 3, 0, 5, 2, 4, 7] = out741 := by decide +kernel

def out742 : List Schedule := []

theorem checked742 : fastSearch 3 10 [1, 6, 3, 5, 2, 0, 4, 7] = out742 := by decide +kernel

def out743 : List Schedule := []

theorem checked743 : fastSearch 3 10 [6, 1, 3, 0, 2, 5, 7, 4] = out743 := by decide +kernel

def out744 : List Schedule := []

theorem checked744 : fastSearch 3 10 [1, 6, 3, 2, 0, 5, 7, 4] = out744 := by decide +kernel

def out745 : List Schedule := []

theorem checked745 : fastSearch 3 10 [1, 6, 3, 0, 5, 2, 7, 4] = out745 := by decide +kernel

def out746 : List Schedule := []

theorem checked746 : fastSearch 3 10 [6, 1, 3, 5, 2, 0, 7, 4] = out746 := by decide +kernel

theorem next747 : fastNext 3 [1, 6, 3, 0, 2, 5, 4, 7] = [[[1, 6], [3], [0, 2], [5], [4], [7]], [[1, 6], [3], [0], [2, 5], [4], [7]], [[1], [6], [3], [0, 2, 5], [4], [7]], [[1, 6], [3], [0], [2], [5], [4, 7]], [[1], [6], [3], [0, 2], [5], [4, 7]], [[1], [6], [3], [0], [2, 5], [4, 7]], [[1, 6], [3], [0, 2, 5], [4, 7]]] := by decide +kernel

def out748 : List Schedule := []

theorem checked748 : fastSearch 3 11 [1, 0, 3, 6, 5, 2, 7, 4] = out748 := by decide +kernel

def out749 : List Schedule := []

theorem checked749 : fastSearch 3 11 [1, 6, 3, 0, 5, 2, 7, 4] = out749 := by decide +kernel

theorem next750 : fastNext 3 [1, 0, 3, 6, 2, 5, 4, 7] = [[[1], [0, 3, 6], [2], [5], [4], [7]], [[1], [0], [3], [6], [2, 5], [4, 7]], [[1], [0, 3, 6], [2, 5], [4, 7]]] := by decide +kernel

def out751 : List Schedule := []

theorem checked751 : fastSearch 3 12 [1, 0, 3, 2, 6, 5, 7, 4] = out751 := by decide +kernel

def out752 : List Schedule := [[[[0, 6], [3], [1], [2, 5], [7], [4]], [[6], [0], [3], [1, 5], [2, 7], [4]], [[6], [0], [3], [5], [1, 7], [2, 4]], [[6], [0, 3, 5, 7], [1, 4], [2]], [[6, 7], [5], [3], [0, 4], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]]]

theorem checked752 : fastSearch 3 11 [0, 6, 3, 1, 2, 5, 7, 4] = out752 := by decide +kernel

def out753 : List Schedule := []

theorem checked753 : fastSearch 3 11 [6, 3, 1, 0, 5, 2, 7, 4] = out753 := by decide +kernel

def out754 : List Schedule := []

theorem checked754 : fastSearch 3 11 [1, 0, 3, 6, 2, 7, 5, 4] = out754 := by decide +kernel

def out755 : List Schedule := []

theorem checked755 : fastSearch 3 11 [6, 3, 1, 0, 2, 7, 5, 4] = out755 := by decide +kernel

def out756 : List Schedule := []

theorem checked756 : fastSearch 3 11 [0, 1, 3, 6, 7, 5, 2, 4] = out756 := by decide +kernel

def out757 : List Schedule := []

theorem checked757 : fastSearch 3 11 [0, 3, 1, 6, 7, 5, 2, 4] = out757 := by decide +kernel

def out758 : List Schedule := []

theorem checked758 : fastSearch 3 11 [3, 1, 0, 6, 7, 5, 2, 4] = out758 := by decide +kernel

def out759 : List Schedule := [[[[0, 1, 6], [3, 7], [5], [2], [4]], [[6], [1], [0, 7], [3], [5], [2, 4]], [[6], [1], [7], [0, 3, 5], [4], [2]], [[6], [1, 7], [5], [3], [0, 4], [2]], [[6], [7], [1, 5], [3], [4], [0, 2]], [[6], [7], [5], [1, 3, 4], [2], [0]], [[6, 7], [5], [4], [3], [1, 2], [0]]], [[[0], [1, 6], [3], [7], [5], [2, 4]], [[0], [6], [1, 3, 7], [5], [4], [2]], [[0, 6], [7], [3], [1, 5], [4], [2]], [[6], [0, 7], [3], [5], [1, 4], [2]], [[6], [7], [0, 3, 5], [4], [1], [2]], [[6, 7], [5], [3], [0, 4], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]]]

theorem checked759 : fastSearch 3 11 [0, 1, 6, 3, 7, 5, 2, 4] = out759 := by decide +kernel

end MarkedDeterminantCoverage3
