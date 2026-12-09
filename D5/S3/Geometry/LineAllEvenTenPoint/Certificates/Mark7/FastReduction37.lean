/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction37
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction37.next740
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next740 : fastNext 7 [1, 3, 2, 5, 0, 6, 4, 7] = [[[1, 3], [2, 5], [0], [6], [4], [7]], [[1, 3], [2], [5], [0, 6], [4], [7]], [[1], [3], [2, 5], [0, 6], [4], [7]], [[1, 3], [2, 5], [0, 6], [4, 7]]] := by decide +kernel

def out741 : List Schedule := []

theorem checked741 : fastSearch 7 11 [3, 1, 2, 5, 0, 7, 6, 4] = out741 := by decide +kernel

theorem next742 : fastNext 7 [1, 3, 2, 0, 5, 4, 6, 7] = [[[1, 3], [2], [0, 5], [4], [6], [7]], [[1, 3], [2], [0], [5], [4, 6], [7]], [[1], [3], [2], [0, 5], [4, 6], [7]], [[1, 3], [2], [0, 5], [4, 6, 7]]] := by decide +kernel

def out743 : List Schedule := []

theorem checked743 : fastSearch 7 10 [2, 5, 1, 3, 0, 4, 6, 7] = out743 := by decide +kernel

def out744 : List Schedule := []

theorem checked744 : fastSearch 7 10 [2, 5, 1, 0, 4, 3, 6, 7] = out744 := by decide +kernel

def out745 : List Schedule := []

theorem checked745 : fastSearch 7 10 [2, 5, 1, 0, 3, 6, 4, 7] = out745 := by decide +kernel

def out746 : List Schedule := []

theorem checked746 : fastSearch 7 10 [2, 1, 5, 3, 0, 6, 4, 7] = out746 := by decide +kernel

def out747 : List Schedule := []

theorem checked747 : fastSearch 7 10 [2, 1, 5, 0, 6, 4, 3, 7] = out747 := by decide +kernel

def out748 : List Schedule := []

theorem checked748 : fastSearch 7 10 [2, 1, 5, 4, 3, 0, 7, 6] = out748 := by decide +kernel

def out749 : List Schedule := []

theorem checked749 : fastSearch 7 10 [2, 5, 1, 3, 0, 7, 6, 4] = out749 := by decide +kernel

def out750 : List Schedule := []

theorem checked750 : fastSearch 7 10 [2, 5, 1, 0, 7, 6, 4, 3] = out750 := by decide +kernel

def out751 : List Schedule := []

theorem checked751 : fastSearch 7 10 [2, 1, 5, 7, 6, 4, 3, 0] = out751 := by decide +kernel

def out752 : List Schedule := []

theorem checked752 : fastSearch 7 10 [2, 5, 1, 7, 6, 4, 3, 0] = out752 := by decide +kernel

theorem next753 : fastNext 7 [2, 1, 5, 0, 3, 4, 6, 7] = [[[2], [1, 5], [0, 3], [4], [6], [7]], [[2], [1, 5], [0], [3, 4], [6], [7]], [[2], [1], [5], [0, 3, 4], [6], [7]], [[2], [1, 5], [0], [3], [4, 6], [7]], [[2], [1], [5], [0, 3], [4, 6], [7]], [[2], [1], [5], [0], [3, 4, 6], [7]], [[2], [1], [5], [0, 3, 4], [6, 7]], [[2], [1, 5], [0, 3], [4, 6, 7]], [[2], [1, 5], [0], [3, 4, 6, 7]], [[2], [1], [5], [0, 3, 4, 6, 7]], [[2], [1, 5], [0, 3, 4, 6, 7]]] := by decide +kernel

def out754 : List Schedule := []

theorem checked754 : fastSearch 7 10 [5, 2, 1, 0, 4, 3, 6, 7] = out754 := by decide +kernel

def out755 : List Schedule := []

theorem checked755 : fastSearch 7 10 [2, 1, 5, 4, 0, 3, 6, 7] = out755 := by decide +kernel

def out756 : List Schedule := []

theorem checked756 : fastSearch 7 10 [1, 5, 2, 4, 0, 3, 6, 7] = out756 := by decide +kernel

def out757 : List Schedule := []

theorem checked757 : fastSearch 7 10 [1, 5, 2, 0, 4, 6, 3, 7] = out757 := by decide +kernel

def out758 : List Schedule := []

theorem checked758 : fastSearch 7 10 [1, 2, 5, 4, 0, 6, 3, 7] = out758 := by decide +kernel

def out759 : List Schedule := []

theorem checked759 : fastSearch 7 10 [5, 2, 1, 4, 0, 6, 3, 7] = out759 := by decide +kernel

end MarkedDeterminantCoverage7
