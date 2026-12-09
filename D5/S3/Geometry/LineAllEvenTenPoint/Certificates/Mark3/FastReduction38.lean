/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction38
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction38.checked760
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out760 : List Schedule := []

theorem checked760 : fastSearch 3 11 [0, 6, 3, 1, 7, 5, 2, 4] = out760 := by decide +kernel

def out761 : List Schedule := []

theorem checked761 : fastSearch 3 11 [6, 3, 1, 0, 7, 5, 2, 4] = out761 := by decide +kernel

theorem next762 : fastNext 3 [0, 1, 3, 6, 2, 5, 7, 4] = [[[0], [1, 3, 6], [2], [5], [7], [4]], [[0, 1], [3], [6], [2, 5], [7], [4]], [[0, 1, 3, 6], [2, 5], [7], [4]], [[0, 1], [3], [6], [2], [5, 7], [4]], [[0, 1, 3, 6], [2], [5, 7], [4]], [[0], [1], [3], [6], [2, 5, 7], [4]], [[0], [1, 3], [6], [2, 5, 7], [4]], [[0, 1, 3], [6], [2, 5, 7], [4]], [[0], [1], [3, 6], [2, 5, 7], [4]], [[0], [1, 3, 6], [2, 5, 7], [4]], [[0, 1, 3, 6], [2, 5, 7], [4]]] := by decide +kernel

def out763 : List Schedule := []

theorem checked763 : fastSearch 3 11 [3, 1, 6, 0, 5, 2, 7, 4] = out763 := by decide +kernel

def out764 : List Schedule := []

theorem checked764 : fastSearch 3 11 [3, 1, 6, 0, 2, 7, 5, 4] = out764 := by decide +kernel

theorem next765 : fastNext 3 [3, 1, 0, 6, 2, 5, 7, 4] = [[[3], [1], [0, 6], [2, 5], [7], [4]], [[3], [1], [0, 6], [2], [5, 7], [4]], [[3], [1], [0], [6], [2, 5, 7], [4]]] := by decide +kernel

theorem next766 : fastNext 3 [0, 1, 3, 2, 6, 5, 4, 7] = [[[0, 1], [3], [2, 6], [5], [4], [7]], [[0, 1], [3], [2], [6], [5], [4, 7]], [[0], [1], [3], [2, 6], [5], [4, 7]], [[0, 1, 3], [2, 6], [5], [4, 7]]] := by decide +kernel

def out767 : List Schedule := []

theorem checked767 : fastSearch 3 13 [0, 3, 2, 1, 6, 5, 4, 7] = out767 := by decide +kernel

def out768 : List Schedule := []

theorem checked768 : fastSearch 3 13 [3, 2, 1, 0, 6, 5, 4, 7] = out768 := by decide +kernel

def out769 : List Schedule := []

theorem checked769 : fastSearch 3 13 [1, 0, 2, 6, 5, 4, 3, 7] = out769 := by decide +kernel

def out770 : List Schedule := []

theorem checked770 : fastSearch 3 13 [0, 2, 1, 6, 5, 4, 3, 7] = out770 := by decide +kernel

def out771 : List Schedule := []

theorem checked771 : fastSearch 3 13 [2, 1, 0, 6, 5, 4, 3, 7] = out771 := by decide +kernel

def out772 : List Schedule := []

theorem checked772 : fastSearch 3 13 [0, 1, 6, 5, 4, 3, 2, 7] = out772 := by decide +kernel

def out773 : List Schedule := []

theorem checked773 : fastSearch 3 13 [1, 0, 6, 5, 4, 3, 2, 7] = out773 := by decide +kernel

def out774 : List Schedule := []

theorem checked774 : fastSearch 3 13 [0, 6, 5, 4, 3, 2, 1, 7] = out774 := by decide +kernel

def out775 : List Schedule := []

theorem checked775 : fastSearch 3 13 [6, 5, 4, 3, 2, 1, 0, 7] = out775 := by decide +kernel

def out776 : List Schedule := []

theorem checked776 : fastSearch 3 12 [1, 5, 4, 3, 2, 0, 7, 6] = out776 := by decide +kernel

def out777 : List Schedule := []

theorem checked777 : fastSearch 3 10 [4, 2, 1, 3, 0, 7, 5, 6] = out777 := by decide +kernel

def out778 : List Schedule := [[[[2], [1, 4], [3], [7], [0, 5], [6]], [[2], [4], [1, 3, 7], [5], [0], [6]], [[2], [4], [7], [3], [1, 5], [0, 6]], [[2, 4, 7], [3, 5], [1], [6], [0]], [[7], [4], [2, 5], [3], [1, 6], [0]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]]]

theorem checked778 : fastSearch 3 10 [2, 1, 4, 3, 7, 0, 5, 6] = out778 := by decide +kernel

def out779 : List Schedule := []

theorem checked779 : fastSearch 3 10 [1, 4, 2, 3, 7, 0, 5, 6] = out779 := by decide +kernel

end MarkedDeterminantCoverage3
