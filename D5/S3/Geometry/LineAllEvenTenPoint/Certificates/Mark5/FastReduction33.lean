/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction33
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction33.checked660
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out660 : List Schedule := []

theorem checked660 : fastSearch 5 11 [4, 1, 0, 7, 3, 2, 6, 5] = out660 := by decide +kernel

def out661 : List Schedule := []

theorem checked661 : fastSearch 5 11 [1, 4, 7, 3, 0, 2, 6, 5] = out661 := by decide +kernel

def out662 : List Schedule := []

theorem checked662 : fastSearch 5 11 [4, 1, 0, 3, 7, 6, 2, 5] = out662 := by decide +kernel

def out663 : List Schedule := []

theorem checked663 : fastSearch 5 11 [1, 4, 3, 0, 7, 6, 2, 5] = out663 := by decide +kernel

def out664 : List Schedule := []

theorem checked664 : fastSearch 5 11 [1, 4, 0, 7, 3, 6, 2, 5] = out664 := by decide +kernel

def out665 : List Schedule := []

theorem checked665 : fastSearch 5 11 [4, 1, 7, 3, 0, 6, 2, 5] = out665 := by decide +kernel

theorem next666 : fastNext 5 [1, 4, 0, 3, 7, 2, 6, 5] = [[[1, 4], [0, 3], [7], [2], [6], [5]], [[1, 4], [0], [3, 7], [2], [6], [5]], [[1], [4], [0, 3, 7], [2], [6], [5]], [[1, 4], [0], [3], [7], [2, 6], [5]], [[1], [4], [0, 3], [7], [2, 6], [5]], [[1], [4], [0], [3, 7], [2, 6], [5]], [[1, 4], [0, 3, 7], [2, 6], [5]]] := by decide +kernel

theorem next667 : fastNext 5 [1, 0, 4, 3, 2, 7, 6, 5] = [[[1], [0, 4], [3], [2, 7], [6], [5]]] := by decide +kernel

def out668 : List Schedule := []

theorem checked668 : fastSearch 5 13 [0, 4, 3, 2, 1, 7, 6, 5] = out668 := by decide +kernel

def out669 : List Schedule := []

theorem checked669 : fastSearch 5 13 [4, 3, 2, 1, 0, 7, 6, 5] = out669 := by decide +kernel

def out670 : List Schedule := []

theorem checked670 : fastSearch 5 13 [1, 0, 2, 3, 7, 6, 5, 4] = out670 := by decide +kernel

def out671 : List Schedule := []

theorem checked671 : fastSearch 5 13 [0, 2, 1, 3, 7, 6, 5, 4] = out671 := by decide +kernel

def out672 : List Schedule := []

theorem checked672 : fastSearch 5 13 [2, 1, 0, 3, 7, 6, 5, 4] = out672 := by decide +kernel

def out673 : List Schedule := []

theorem checked673 : fastSearch 5 13 [0, 1, 3, 2, 7, 6, 5, 4] = out673 := by decide +kernel

def out674 : List Schedule := []

theorem checked674 : fastSearch 5 13 [1, 0, 3, 2, 7, 6, 5, 4] = out674 := by decide +kernel

def out675 : List Schedule := []

theorem checked675 : fastSearch 5 13 [0, 3, 2, 1, 7, 6, 5, 4] = out675 := by decide +kernel

def out676 : List Schedule := []

theorem checked676 : fastSearch 5 13 [3, 2, 1, 0, 7, 6, 5, 4] = out676 := by decide +kernel

def out677 : List Schedule := []

theorem checked677 : fastSearch 5 13 [0, 1, 2, 7, 6, 5, 4, 3] = out677 := by decide +kernel

def out678 : List Schedule := []

theorem checked678 : fastSearch 5 13 [1, 0, 2, 7, 6, 5, 4, 3] = out678 := by decide +kernel

def out679 : List Schedule := []

theorem checked679 : fastSearch 5 13 [0, 2, 1, 7, 6, 5, 4, 3] = out679 := by decide +kernel

end MarkedDeterminantCoverage5
