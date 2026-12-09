/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction33
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction33.checked660
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out660 : List Schedule := []

theorem checked660 : fastSearch 0 10 [0, 2, 5, 7, 4, 1, 3, 6] = out660 := by decide +kernel

def out661 : List Schedule := []

theorem checked661 : fastSearch 0 10 [2, 0, 5, 7, 4, 1, 3, 6] = out661 := by decide +kernel

def out662 : List Schedule := []

theorem checked662 : fastSearch 0 10 [5, 2, 0, 7, 4, 1, 3, 6] = out662 := by decide +kernel

def out663 : List Schedule := []

theorem checked663 : fastSearch 0 10 [0, 5, 2, 1, 4, 7, 6, 3] = out663 := by decide +kernel

def out664 : List Schedule := []

theorem checked664 : fastSearch 0 10 [0, 2, 5, 4, 1, 7, 6, 3] = out664 := by decide +kernel

def out665 : List Schedule := []

theorem checked665 : fastSearch 0 10 [5, 2, 0, 4, 1, 7, 6, 3] = out665 := by decide +kernel

def out666 : List Schedule := []

theorem checked666 : fastSearch 0 10 [0, 2, 5, 1, 7, 4, 6, 3] = out666 := by decide +kernel

def out667 : List Schedule := []

theorem checked667 : fastSearch 0 10 [5, 2, 0, 1, 7, 4, 6, 3] = out667 := by decide +kernel

def out668 : List Schedule := []

theorem checked668 : fastSearch 0 10 [0, 5, 2, 7, 4, 1, 6, 3] = out668 := by decide +kernel

def out669 : List Schedule := []

theorem checked669 : fastSearch 0 10 [5, 2, 0, 7, 4, 1, 6, 3] = out669 := by decide +kernel

theorem next670 : fastNext 0 [0, 2, 5, 1, 4, 7, 3, 6] = [[[0], [2, 5], [1, 4], [7], [3], [6]], [[0], [2, 5], [1], [4, 7], [3], [6]], [[0], [2], [5], [1, 4, 7], [3], [6]], [[0, 2], [5], [1, 4, 7], [3], [6]], [[0, 2, 5], [1, 4, 7], [3], [6]], [[0], [2, 5], [1], [4], [7], [3, 6]], [[0], [2], [5], [1, 4], [7], [3, 6]], [[0, 2, 5], [1, 4], [7], [3, 6]], [[0], [2], [5], [1], [4, 7], [3, 6]], [[0, 2, 5], [1], [4, 7], [3, 6]], [[0], [2, 5], [1, 4, 7], [3, 6]], [[0, 2, 5], [1, 4, 7], [3, 6]]] := by decide +kernel

theorem next671 : fastNext 0 [0, 2, 1, 5, 4, 3, 7, 6] = [[[0], [2], [1, 5], [4], [3, 7], [6]]] := by decide +kernel

def out672 : List Schedule := []

theorem checked672 : fastSearch 0 11 [0, 5, 1, 4, 2, 3, 7, 6] = out672 := by decide +kernel

def out673 : List Schedule := []

theorem checked673 : fastSearch 0 10 [0, 5, 4, 2, 1, 7, 3, 6] = out673 := by decide +kernel

def out674 : List Schedule := []

theorem checked674 : fastSearch 0 10 [5, 0, 4, 2, 1, 7, 3, 6] = out674 := by decide +kernel

def out675 : List Schedule := []

theorem checked675 : fastSearch 0 10 [0, 5, 1, 7, 4, 2, 3, 6] = out675 := by decide +kernel

def out676 : List Schedule := []

theorem checked676 : fastSearch 0 10 [5, 0, 1, 7, 4, 2, 3, 6] = out676 := by decide +kernel

def out677 : List Schedule := []

theorem checked677 : fastSearch 0 10 [5, 0, 7, 4, 2, 1, 3, 6] = out677 := by decide +kernel

def out678 : List Schedule := []

theorem checked678 : fastSearch 0 10 [0, 5, 1, 4, 2, 7, 6, 3] = out678 := by decide +kernel

def out679 : List Schedule := []

theorem checked679 : fastSearch 0 10 [0, 5, 1, 2, 7, 4, 6, 3] = out679 := by decide +kernel

end MarkedDeterminantCoverage0
