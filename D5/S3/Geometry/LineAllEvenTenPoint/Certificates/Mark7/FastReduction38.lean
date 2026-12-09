/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction38
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction38.checked760
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out760 : List Schedule := []

theorem checked760 : fastSearch 7 10 [5, 2, 1, 0, 4, 3, 7, 6] = out760 := by decide +kernel

def out761 : List Schedule := []

theorem checked761 : fastSearch 7 10 [5, 2, 1, 0, 4, 7, 6, 3] = out761 := by decide +kernel

def out762 : List Schedule := []

theorem checked762 : fastSearch 7 10 [2, 1, 5, 4, 0, 7, 6, 3] = out762 := by decide +kernel

def out763 : List Schedule := []

theorem checked763 : fastSearch 7 10 [1, 5, 2, 4, 0, 7, 6, 3] = out763 := by decide +kernel

theorem next764 : fastNext 7 [1, 2, 5, 0, 4, 3, 6, 7] = [[[1, 2, 5], [0], [4], [3], [6], [7]], [[1, 2], [5], [0, 4], [3], [6], [7]], [[1], [2, 5], [0, 4], [3], [6], [7]], [[1, 2], [5], [0], [4], [3, 6], [7]], [[1], [2, 5], [0], [4], [3, 6], [7]], [[1], [2], [5], [0, 4], [3, 6], [7]], [[1, 2, 5], [0, 4], [3, 6], [7]], [[1, 2, 5], [0], [4], [3], [6, 7]], [[1, 2, 5], [0], [4], [3, 6, 7]], [[1, 2], [5], [0, 4], [3, 6, 7]], [[1], [2, 5], [0, 4], [3, 6, 7]], [[1, 2, 5], [0, 4], [3, 6, 7]]] := by decide +kernel

def out765 : List Schedule := []

theorem checked765 : fastSearch 7 11 [2, 1, 0, 5, 3, 6, 4, 7] = out765 := by decide +kernel

def out766 : List Schedule := []

theorem checked766 : fastSearch 7 10 [5, 2, 1, 0, 3, 6, 4, 7] = out766 := by decide +kernel

def out767 : List Schedule := []

theorem checked767 : fastSearch 7 10 [1, 5, 2, 3, 0, 6, 4, 7] = out767 := by decide +kernel

def out768 : List Schedule := []

theorem checked768 : fastSearch 7 10 [2, 1, 5, 0, 6, 3, 4, 7] = out768 := by decide +kernel

def out769 : List Schedule := []

theorem checked769 : fastSearch 7 10 [1, 5, 2, 0, 6, 3, 4, 7] = out769 := by decide +kernel

def out770 : List Schedule := []

theorem checked770 : fastSearch 7 10 [1, 2, 5, 6, 3, 0, 4, 7] = out770 := by decide +kernel

def out771 : List Schedule := []

theorem checked771 : fastSearch 7 10 [5, 2, 1, 6, 3, 0, 4, 7] = out771 := by decide +kernel

def out772 : List Schedule := []

theorem checked772 : fastSearch 7 10 [5, 2, 1, 0, 3, 6, 7, 4] = out772 := by decide +kernel

def out773 : List Schedule := []

theorem checked773 : fastSearch 7 10 [1, 2, 5, 6, 3, 0, 7, 4] = out773 := by decide +kernel

def out774 : List Schedule := []

theorem checked774 : fastSearch 7 10 [5, 2, 1, 6, 3, 0, 7, 4] = out774 := by decide +kernel

theorem next775 : fastNext 7 [1, 2, 5, 0, 3, 6, 4, 7] = [[[1, 2, 5], [0], [3], [6], [4], [7]], [[1, 2], [5], [0, 3], [6], [4], [7]], [[1], [2, 5], [0, 3], [6], [4], [7]], [[1, 2], [5], [0], [3, 6], [4], [7]], [[1], [2, 5], [0], [3, 6], [4], [7]], [[1], [2], [5], [0, 3, 6], [4], [7]], [[1, 2, 5], [0, 3, 6], [4], [7]], [[1, 2, 5], [0], [3], [6], [4, 7]], [[1], [2], [5], [0, 3, 6], [4, 7]], [[1, 2, 5], [0, 3, 6], [4, 7]]] := by decide +kernel

def out776 : List Schedule := []

theorem checked776 : fastSearch 7 11 [1, 2, 0, 5, 6, 4, 3, 7] = out776 := by decide +kernel

def out777 : List Schedule := []

theorem checked777 : fastSearch 7 11 [2, 1, 5, 0, 6, 4, 3, 7] = out777 := by decide +kernel

def out778 : List Schedule := []

theorem checked778 : fastSearch 7 11 [2, 1, 5, 0, 4, 3, 7, 6] = out778 := by decide +kernel

def out779 : List Schedule := []

theorem checked779 : fastSearch 7 11 [2, 1, 5, 0, 3, 7, 6, 4] = out779 := by decide +kernel

end MarkedDeterminantCoverage7
