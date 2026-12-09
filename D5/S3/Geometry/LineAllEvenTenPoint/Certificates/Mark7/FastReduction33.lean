/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction33
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction33.next660
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next660 : fastNext 7 [0, 2, 4, 1, 3, 6, 5, 7] = [[[0, 2, 4], [1], [3], [6], [5], [7]], [[0, 2], [4], [1, 3], [6], [5], [7]], [[0], [2, 4], [1, 3], [6], [5], [7]], [[0, 2], [4], [1], [3, 6], [5], [7]], [[0], [2, 4], [1], [3, 6], [5], [7]], [[0], [2], [4], [1, 3, 6], [5], [7]], [[0, 2, 4], [1, 3, 6], [5], [7]], [[0, 2, 4], [1], [3], [6], [5, 7]], [[0], [2], [4], [1, 3, 6], [5, 7]], [[0, 2, 4], [1, 3, 6], [5, 7]]] := by decide +kernel

def out661 : List Schedule := []

theorem checked661 : fastSearch 7 11 [2, 0, 1, 6, 4, 5, 3, 7] = out661 := by decide +kernel

def out662 : List Schedule := []

theorem checked662 : fastSearch 7 11 [0, 2, 6, 4, 1, 5, 3, 7] = out662 := by decide +kernel

def out663 : List Schedule := []

theorem checked663 : fastSearch 7 11 [0, 2, 6, 4, 1, 5, 7, 3] = out663 := by decide +kernel

theorem next664 : fastNext 7 [0, 2, 1, 4, 6, 5, 3, 7] = [[[0, 2], [1, 4], [6], [5], [3], [7]], [[0, 2], [1], [4, 6], [5], [3], [7]], [[0], [2], [1, 4, 6], [5], [3], [7]], [[0], [2], [1, 4, 6], [5], [3, 7]]] := by decide +kernel

def out665 : List Schedule := []

theorem checked665 : fastSearch 7 12 [2, 0, 4, 1, 6, 5, 3, 7] = out665 := by decide +kernel

def out666 : List Schedule := []

theorem checked666 : fastSearch 7 12 [2, 0, 4, 1, 5, 3, 7, 6] = out666 := by decide +kernel

def out667 : List Schedule := []

theorem checked667 : fastSearch 7 12 [2, 0, 4, 1, 3, 7, 6, 5] = out667 := by decide +kernel

def out668 : List Schedule := []

theorem checked668 : fastSearch 7 12 [2, 0, 1, 4, 7, 6, 5, 3] = out668 := by decide +kernel

def out669 : List Schedule := []

theorem checked669 : fastSearch 7 12 [0, 2, 4, 1, 7, 6, 5, 3] = out669 := by decide +kernel

def out670 : List Schedule := []

theorem checked670 : fastSearch 7 12 [2, 0, 4, 1, 7, 6, 5, 3] = out670 := by decide +kernel

theorem next671 : fastNext 7 [0, 2, 1, 4, 3, 5, 6, 7] = [[[0, 2], [1, 4], [3], [5], [6], [7]], [[0, 2], [1], [4], [3, 5], [6], [7]], [[0], [2], [1, 4], [3, 5], [6], [7]], [[0, 2], [1], [4], [3], [5, 6], [7]], [[0], [2], [1, 4], [3], [5, 6], [7]], [[0], [2], [1], [4], [3, 5, 6], [7]], [[0, 2], [1, 4], [3, 5, 6], [7]], [[0, 2], [1, 4], [3, 5], [6, 7]], [[0, 2], [1, 4], [3], [5, 6, 7]], [[0, 2], [1], [4], [3, 5, 6, 7]], [[0], [2], [1, 4], [3, 5, 6, 7]], [[0, 2], [1, 4], [3, 5, 6, 7]]] := by decide +kernel

def out672 : List Schedule := []

theorem checked672 : fastSearch 7 12 [4, 1, 0, 3, 2, 5, 6, 7] = out672 := by decide +kernel

def out673 : List Schedule := []

theorem checked673 : fastSearch 7 10 [4, 1, 5, 0, 3, 2, 6, 7] = out673 := by decide +kernel

def out674 : List Schedule := []

theorem checked674 : fastSearch 7 10 [4, 1, 0, 5, 3, 6, 2, 7] = out674 := by decide +kernel

def out675 : List Schedule := []

theorem checked675 : fastSearch 7 10 [1, 4, 5, 0, 3, 6, 2, 7] = out675 := by decide +kernel

def out676 : List Schedule := []

theorem checked676 : fastSearch 7 10 [4, 1, 5, 0, 3, 7, 6, 2] = out676 := by decide +kernel

theorem next677 : fastNext 7 [1, 4, 0, 5, 3, 2, 6, 7] = [[[1, 4], [0, 5], [3], [2], [6], [7]], [[1, 4], [0], [5], [3], [2, 6], [7]], [[1], [4], [0, 5], [3], [2, 6], [7]], [[1, 4], [0, 5], [3], [2, 6, 7]]] := by decide +kernel

def out678 : List Schedule := []

theorem checked678 : fastSearch 7 10 [4, 1, 3, 0, 5, 6, 2, 7] = out678 := by decide +kernel

def out679 : List Schedule := []

theorem checked679 : fastSearch 7 10 [1, 4, 5, 3, 0, 6, 2, 7] = out679 := by decide +kernel

end MarkedDeterminantCoverage7
