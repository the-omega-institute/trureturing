/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction37
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction37.checked740
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out740 : List Schedule := []

theorem checked740 : fastSearch 1 13 [0, 4, 3, 2, 1, 7, 6, 5] = out740 := by decide +kernel

def out741 : List Schedule := []

theorem checked741 : fastSearch 1 13 [4, 3, 2, 1, 0, 7, 6, 5] = out741 := by decide +kernel

def out742 : List Schedule := []

theorem checked742 : fastSearch 1 13 [1, 0, 2, 3, 7, 6, 5, 4] = out742 := by decide +kernel

def out743 : List Schedule := []

theorem checked743 : fastSearch 1 13 [0, 2, 1, 3, 7, 6, 5, 4] = out743 := by decide +kernel

def out744 : List Schedule := []

theorem checked744 : fastSearch 1 13 [2, 1, 0, 3, 7, 6, 5, 4] = out744 := by decide +kernel

def out745 : List Schedule := []

theorem checked745 : fastSearch 1 13 [1, 0, 3, 2, 7, 6, 5, 4] = out745 := by decide +kernel

def out746 : List Schedule := []

theorem checked746 : fastSearch 1 13 [0, 3, 2, 1, 7, 6, 5, 4] = out746 := by decide +kernel

def out747 : List Schedule := []

theorem checked747 : fastSearch 1 13 [3, 2, 1, 0, 7, 6, 5, 4] = out747 := by decide +kernel

def out748 : List Schedule := []

theorem checked748 : fastSearch 1 13 [0, 1, 2, 7, 6, 5, 4, 3] = out748 := by decide +kernel

def out749 : List Schedule := []

theorem checked749 : fastSearch 1 13 [1, 0, 2, 7, 6, 5, 4, 3] = out749 := by decide +kernel

def out750 : List Schedule := []

theorem checked750 : fastSearch 1 13 [0, 2, 1, 7, 6, 5, 4, 3] = out750 := by decide +kernel

def out751 : List Schedule := []

theorem checked751 : fastSearch 1 13 [2, 1, 0, 7, 6, 5, 4, 3] = out751 := by decide +kernel

def out752 : List Schedule := []

theorem checked752 : fastSearch 1 13 [0, 1, 7, 6, 5, 4, 3, 2] = out752 := by decide +kernel

def out753 : List Schedule := []

theorem checked753 : fastSearch 1 13 [1, 0, 7, 6, 5, 4, 3, 2] = out753 := by decide +kernel

def out754 : List Schedule := []

theorem checked754 : fastSearch 1 13 [0, 7, 6, 5, 4, 3, 2, 1] = out754 := by decide +kernel

theorem next755 : fastNext 1 (List.range 8) = [[[0, 1, 2], [3], [4], [5], [6], [7]], [[0], [1], [2, 3, 4], [5], [6], [7]], [[0, 1], [2, 3, 4], [5], [6], [7]], [[0, 1, 2, 3, 4], [5], [6], [7]], [[0], [1], [2, 3], [4, 5], [6], [7]], [[0, 1, 2, 3], [4, 5], [6], [7]], [[0], [1], [2], [3, 4, 5], [6], [7]], [[0, 1], [2], [3, 4, 5], [6], [7]], [[0], [1, 2], [3, 4, 5], [6], [7]], [[0, 1, 2], [3, 4, 5], [6], [7]], [[0, 1], [2, 3, 4, 5], [6], [7]], [[0], [1, 2, 3, 4, 5], [6], [7]], [[0, 1, 2, 3, 4, 5], [6], [7]], [[0], [1], [2, 3], [4], [5, 6], [7]], [[0, 1, 2, 3], [4], [5, 6], [7]], [[0], [1], [2], [3, 4], [5, 6], [7]], [[0, 1, 2], [3, 4], [5, 6], [7]], [[0], [1, 2, 3, 4], [5, 6], [7]], [[0, 1, 2, 3, 4], [5, 6], [7]], [[0], [1], [2], [3], [4, 5, 6], [7]], [[0, 1], [2], [3], [4, 5, 6], [7]], [[0], [1, 2], [3], [4, 5, 6], [7]], [[0, 1, 2], [3], [4, 5, 6], [7]], [[0], [1, 2, 3], [4, 5, 6], [7]], [[0, 1, 2, 3], [4, 5, 6], [7]], [[0, 1], [2], [3, 4, 5, 6], [7]], [[0], [1, 2], [3, 4, 5, 6], [7]], [[0, 1, 2], [3, 4, 5, 6], [7]], [[0], [1], [2, 3, 4, 5, 6], [7]], [[0, 1], [2, 3, 4, 5, 6], [7]], [[0], [1, 2, 3, 4, 5, 6], [7]], [[0, 1, 2, 3, 4, 5, 6], [7]], [[0], [1], [2, 3], [4], [5], [6, 7]], [[0, 1, 2, 3], [4], [5], [6, 7]], [[0], [1], [2], [3, 4], [5], [6, 7]], [[0, 1, 2], [3, 4], [5], [6, 7]], [[0], [1, 2, 3, 4], [5], [6, 7]], [[0, 1, 2, 3, 4], [5], [6, 7]], [[0], [1], [2], [3], [4, 5], [6, 7]], [[0, 1, 2], [3], [4, 5], [6, 7]], [[0, 1], [2, 3], [4, 5], [6, 7]], [[0], [1, 2, 3], [4, 5], [6, 7]], [[0, 1, 2, 3], [4, 5], [6, 7]], [[0, 1, 2], [3, 4, 5], [6, 7]], [[0, 1], [2, 3, 4, 5], [6, 7]], [[0], [1, 2, 3, 4, 5], [6, 7]], [[0, 1, 2, 3, 4, 5], [6, 7]], [[0], [1], [2], [3], [4], [5, 6, 7]], [[0, 1], [2], [3], [4], [5, 6, 7]], [[0], [1, 2], [3], [4], [5, 6, 7]], [[0, 1, 2], [3], [4], [5, 6, 7]], [[0], [1, 2, 3], [4], [5, 6, 7]], [[0, 1, 2, 3], [4], [5, 6, 7]], [[0, 1, 2], [3, 4], [5, 6, 7]], [[0], [1], [2, 3, 4], [5, 6, 7]], [[0, 1], [2, 3, 4], [5, 6, 7]], [[0], [1, 2, 3, 4], [5, 6, 7]], [[0, 1, 2, 3, 4], [5, 6, 7]], [[0, 1], [2], [3], [4, 5, 6, 7]], [[0], [1, 2], [3], [4, 5, 6, 7]], [[0, 1, 2], [3], [4, 5, 6, 7]], [[0, 1], [2, 3], [4, 5, 6, 7]], [[0], [1, 2, 3], [4, 5, 6, 7]], [[0, 1, 2, 3], [4, 5, 6, 7]], [[0], [1], [2], [3, 4, 5, 6, 7]], [[0, 1], [2], [3, 4, 5, 6, 7]], [[0], [1, 2], [3, 4, 5, 6, 7]], [[0, 1, 2], [3, 4, 5, 6, 7]], [[0], [1], [2, 3, 4, 5, 6, 7]], [[0, 1], [2, 3, 4, 5, 6, 7]], [[0], [1, 2, 3, 4, 5, 6, 7]]] := by decide +kernel

end MarkedDeterminantCoverage1
