/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction38
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction38.checked760
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out760 : List Schedule := []

theorem checked760 : fastSearch 0 10 [0, 2, 6, 4, 1, 5, 7, 3] = out760 := by decide +kernel

def out761 : List Schedule := []

theorem checked761 : fastSearch 0 10 [6, 2, 0, 4, 1, 5, 7, 3] = out761 := by decide +kernel

def out762 : List Schedule := []

theorem checked762 : fastSearch 0 10 [0, 2, 6, 1, 5, 4, 7, 3] = out762 := by decide +kernel

def out763 : List Schedule := []

theorem checked763 : fastSearch 0 10 [6, 2, 0, 1, 5, 4, 7, 3] = out763 := by decide +kernel

def out764 : List Schedule := []

theorem checked764 : fastSearch 0 10 [0, 6, 2, 5, 4, 1, 7, 3] = out764 := by decide +kernel

def out765 : List Schedule := []

theorem checked765 : fastSearch 0 10 [6, 2, 0, 5, 4, 1, 7, 3] = out765 := by decide +kernel

theorem next766 : fastNext 0 [0, 2, 6, 1, 4, 5, 3, 7] = [[[0], [2, 6], [1, 4], [5], [3], [7]], [[0], [2, 6], [1], [4, 5], [3], [7]], [[0], [2], [6], [1, 4, 5], [3], [7]], [[0, 2], [6], [1, 4, 5], [3], [7]], [[0, 2, 6], [1, 4, 5], [3], [7]], [[0], [2, 6], [1], [4], [5], [3, 7]], [[0], [2], [6], [1, 4], [5], [3, 7]], [[0, 2, 6], [1, 4], [5], [3, 7]], [[0], [2], [6], [1], [4, 5], [3, 7]], [[0, 2, 6], [1], [4, 5], [3, 7]], [[0], [2, 6], [1, 4, 5], [3, 7]], [[0, 2, 6], [1, 4, 5], [3, 7]]] := by decide +kernel

def out767 : List Schedule := []

theorem checked767 : fastSearch 0 10 [0, 6, 2, 4, 1, 3, 7, 5] = out767 := by decide +kernel

def out768 : List Schedule := []

theorem checked768 : fastSearch 0 10 [0, 6, 2, 1, 4, 7, 3, 5] = out768 := by decide +kernel

def out769 : List Schedule := []

theorem checked769 : fastSearch 0 10 [0, 2, 6, 4, 1, 7, 3, 5] = out769 := by decide +kernel

def out770 : List Schedule := []

theorem checked770 : fastSearch 0 10 [6, 2, 0, 4, 1, 7, 3, 5] = out770 := by decide +kernel

theorem next771 : fastNext 0 [0, 2, 6, 1, 4, 3, 7, 5] = [[[0], [2, 6], [1, 4], [3], [7], [5]], [[0], [2, 6], [1], [4], [3, 7], [5]], [[0], [2], [6], [1, 4], [3, 7], [5]], [[0, 2, 6], [1, 4], [3, 7], [5]]] := by decide +kernel

def out772 : List Schedule := []

theorem checked772 : fastSearch 0 11 [0, 2, 1, 6, 4, 7, 5, 3] = out772 := by decide +kernel

def out773 : List Schedule := []

theorem checked773 : fastSearch 0 11 [2, 0, 1, 6, 4, 7, 5, 3] = out773 := by decide +kernel

theorem next774 : fastNext 0 [0, 2, 1, 6, 4, 3, 5, 7] = [[[0], [2], [1, 6], [4], [3, 5], [7]], [[0], [2], [1, 6], [4], [3], [5, 7]], [[0], [2], [1], [6], [4], [3, 5, 7]], [[0, 2], [1], [6], [4], [3, 5, 7]]] := by decide +kernel

def out775 : List Schedule := []

theorem checked775 : fastSearch 0 12 [2, 0, 1, 6, 4, 3, 5, 7] = out775 := by decide +kernel

def out776 : List Schedule := []

theorem checked776 : fastSearch 0 12 [2, 0, 6, 4, 3, 1, 5, 7] = out776 := by decide +kernel

def out777 : List Schedule := []

theorem checked777 : fastSearch 0 11 [0, 3, 2, 4, 1, 6, 7, 5] = out777 := by decide +kernel

def out778 : List Schedule := []

theorem checked778 : fastSearch 0 10 [0, 6, 3, 2, 4, 1, 7, 5] = out778 := by decide +kernel

def out779 : List Schedule := []

theorem checked779 : fastSearch 0 10 [0, 3, 2, 6, 4, 7, 1, 5] = out779 := by decide +kernel

end MarkedDeterminantCoverage0
