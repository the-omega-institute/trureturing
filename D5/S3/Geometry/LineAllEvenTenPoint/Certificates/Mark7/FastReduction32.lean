/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction32
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction32.checked640
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out640 : List Schedule := []

theorem checked640 : fastSearch 7 9 [4, 2, 0, 6, 7, 5, 3, 1] = out640 := by decide +kernel

def out641 : List Schedule := []

theorem checked641 : fastSearch 7 9 [2, 4, 6, 0, 7, 5, 3, 1] = out641 := by decide +kernel

def out642 : List Schedule := []

theorem checked642 : fastSearch 7 9 [4, 2, 6, 0, 7, 5, 3, 1] = out642 := by decide +kernel

theorem next643 : fastNext 7 [2, 4, 0, 6, 1, 3, 5, 7] = [[[2, 4], [0, 6], [1], [3], [5], [7]], [[2, 4], [0], [6], [1, 3], [5], [7]], [[2], [4], [0, 6], [1, 3], [5], [7]], [[2, 4], [0], [6], [1], [3, 5], [7]], [[2], [4], [0, 6], [1], [3, 5], [7]], [[2], [4], [0], [6], [1, 3, 5], [7]], [[2, 4], [0, 6], [1, 3, 5], [7]], [[2, 4], [0, 6], [1, 3], [5, 7]], [[2, 4], [0, 6], [1], [3, 5, 7]], [[2, 4], [0], [6], [1, 3, 5, 7]], [[2], [4], [0, 6], [1, 3, 5, 7]], [[2, 4], [0, 6], [1, 3, 5, 7]]] := by decide +kernel

def out644 : List Schedule := []

theorem checked644 : fastSearch 7 10 [2, 0, 4, 6, 1, 5, 3, 7] = out644 := by decide +kernel

def out645 : List Schedule := []

theorem checked645 : fastSearch 7 10 [2, 4, 0, 6, 1, 7, 5, 3] = out645 := by decide +kernel

theorem next646 : fastNext 7 [2, 0, 4, 1, 6, 3, 5, 7] = [[[2], [0, 4], [1, 6], [3], [5], [7]], [[2], [0, 4], [1], [6], [3, 5], [7]], [[2], [0], [4], [1, 6], [3, 5], [7]], [[2], [0, 4], [1, 6], [3, 5, 7]]] := by decide +kernel

def out647 : List Schedule := []

theorem checked647 : fastSearch 7 11 [2, 4, 1, 0, 3, 6, 7, 5] = out647 := by decide +kernel

theorem next648 : fastNext 7 [2, 0, 1, 4, 3, 6, 5, 7] = [[[2], [0, 1, 4], [3], [6], [5], [7]], [[2], [0, 1], [4], [3, 6], [5], [7]], [[2], [0], [1, 4], [3, 6], [5], [7]], [[2], [0, 1, 4], [3], [6], [5, 7]]] := by decide +kernel

def out649 : List Schedule := []

theorem checked649 : fastSearch 7 11 [4, 2, 0, 1, 3, 6, 5, 7] = out649 := by decide +kernel

def out650 : List Schedule := []

theorem checked650 : fastSearch 7 11 [0, 4, 2, 3, 1, 6, 5, 7] = out650 := by decide +kernel

def out651 : List Schedule := []

theorem checked651 : fastSearch 7 10 [4, 0, 2, 6, 1, 3, 5, 7] = out651 := by decide +kernel

def out652 : List Schedule := []

theorem checked652 : fastSearch 7 10 [0, 4, 2, 6, 1, 5, 3, 7] = out652 := by decide +kernel

def out653 : List Schedule := []

theorem checked653 : fastSearch 7 10 [4, 0, 2, 6, 1, 7, 5, 3] = out653 := by decide +kernel

theorem next654 : fastNext 7 [0, 4, 2, 1, 6, 3, 5, 7] = [[[0, 4], [2], [1, 6], [3], [5], [7]], [[0, 4], [2], [1], [6], [3, 5], [7]], [[0], [4], [2], [1, 6], [3, 5], [7]], [[0, 4], [2], [1, 6], [3, 5, 7]]] := by decide +kernel

def out655 : List Schedule := []

theorem checked655 : fastSearch 7 11 [0, 2, 4, 6, 3, 1, 5, 7] = out655 := by decide +kernel

def out656 : List Schedule := []

theorem checked656 : fastSearch 7 11 [4, 2, 0, 6, 3, 1, 5, 7] = out656 := by decide +kernel

def out657 : List Schedule := []

theorem checked657 : fastSearch 7 11 [4, 2, 0, 1, 3, 6, 7, 5] = out657 := by decide +kernel

def out658 : List Schedule := []

theorem checked658 : fastSearch 7 11 [0, 2, 4, 6, 3, 1, 7, 5] = out658 := by decide +kernel

def out659 : List Schedule := []

theorem checked659 : fastSearch 7 11 [4, 2, 0, 6, 3, 1, 7, 5] = out659 := by decide +kernel

end MarkedDeterminantCoverage7
