/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction37
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction37.checked740
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out740 : List Schedule := []

theorem checked740 : fastSearch 0 10 [6, 3, 2, 0, 1, 7, 4, 5] = out740 := by decide +kernel

def out741 : List Schedule := []

theorem checked741 : fastSearch 0 10 [0, 2, 3, 6, 7, 4, 1, 5] = out741 := by decide +kernel

def out742 : List Schedule := []

theorem checked742 : fastSearch 0 10 [2, 0, 3, 6, 7, 4, 1, 5] = out742 := by decide +kernel

def out743 : List Schedule := []

theorem checked743 : fastSearch 0 10 [3, 2, 0, 6, 7, 4, 1, 5] = out743 := by decide +kernel

def out744 : List Schedule := []

theorem checked744 : fastSearch 0 10 [0, 6, 3, 2, 7, 4, 1, 5] = out744 := by decide +kernel

def out745 : List Schedule := []

theorem checked745 : fastSearch 0 10 [6, 3, 2, 0, 7, 4, 1, 5] = out745 := by decide +kernel

theorem next746 : fastNext 0 [0, 2, 3, 6, 1, 4, 7, 5] = [[[0], [2, 3, 6], [1], [4], [7], [5]], [[0], [2, 3], [6], [1, 4], [7], [5]], [[0], [2], [3, 6], [1, 4], [7], [5]], [[0, 2, 3, 6], [1, 4], [7], [5]], [[0], [2, 3], [6], [1], [4, 7], [5]], [[0], [2], [3, 6], [1], [4, 7], [5]], [[0, 2, 3, 6], [1], [4, 7], [5]], [[0], [2], [3], [6], [1, 4, 7], [5]], [[0, 2], [3], [6], [1, 4, 7], [5]], [[0, 2, 3], [6], [1, 4, 7], [5]], [[0], [2, 3, 6], [1, 4, 7], [5]], [[0, 2, 3, 6], [1, 4, 7], [5]]] := by decide +kernel

def out747 : List Schedule := []

theorem checked747 : fastSearch 0 11 [3, 2, 0, 6, 1, 4, 7, 5] = out747 := by decide +kernel

def out748 : List Schedule := []

theorem checked748 : fastSearch 0 11 [0, 2, 3, 1, 6, 7, 5, 4] = out748 := by decide +kernel

def out749 : List Schedule := []

theorem checked749 : fastSearch 0 11 [2, 0, 3, 1, 6, 7, 5, 4] = out749 := by decide +kernel

def out750 : List Schedule := []

theorem checked750 : fastSearch 0 11 [3, 2, 0, 1, 6, 7, 5, 4] = out750 := by decide +kernel

def out751 : List Schedule := []

theorem checked751 : fastSearch 0 11 [0, 3, 2, 6, 1, 7, 5, 4] = out751 := by decide +kernel

def out752 : List Schedule := []

theorem checked752 : fastSearch 0 11 [3, 2, 0, 6, 1, 7, 5, 4] = out752 := by decide +kernel

theorem next753 : fastNext 0 [0, 2, 3, 1, 6, 4, 5, 7] = [[[0], [2, 3], [1, 6], [4], [5], [7]], [[0], [2, 3], [1], [6], [4, 5], [7]], [[0], [2], [3], [1, 6], [4, 5], [7]], [[0, 2, 3], [1, 6], [4, 5], [7]], [[0], [2, 3], [1], [6], [4], [5, 7]], [[0], [2], [3], [1, 6], [4], [5, 7]], [[0, 2, 3], [1, 6], [4], [5, 7]], [[0], [2], [3], [1], [6], [4, 5, 7]], [[0, 2], [3], [1], [6], [4, 5, 7]], [[0, 2, 3], [1], [6], [4, 5, 7]], [[0], [2, 3], [1, 6], [4, 5, 7]], [[0, 2, 3], [1, 6], [4, 5, 7]]] := by decide +kernel

def out754 : List Schedule := []

theorem checked754 : fastSearch 0 10 [0, 6, 2, 4, 1, 5, 3, 7] = out754 := by decide +kernel

def out755 : List Schedule := []

theorem checked755 : fastSearch 0 10 [0, 6, 2, 1, 5, 4, 3, 7] = out755 := by decide +kernel

def out756 : List Schedule := []

theorem checked756 : fastSearch 0 10 [0, 2, 6, 5, 4, 1, 3, 7] = out756 := by decide +kernel

def out757 : List Schedule := []

theorem checked757 : fastSearch 0 10 [2, 0, 6, 5, 4, 1, 3, 7] = out757 := by decide +kernel

def out758 : List Schedule := []

theorem checked758 : fastSearch 0 10 [6, 2, 0, 5, 4, 1, 3, 7] = out758 := by decide +kernel

def out759 : List Schedule := []

theorem checked759 : fastSearch 0 10 [0, 6, 2, 1, 4, 5, 7, 3] = out759 := by decide +kernel

end MarkedDeterminantCoverage0
