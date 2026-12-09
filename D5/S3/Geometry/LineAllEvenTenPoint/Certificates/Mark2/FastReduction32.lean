/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction32
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction32.checked640
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out640 : List Schedule := []

theorem checked640 : fastSearch 2 11 [2, 1, 0, 7, 4, 6, 3, 5] = out640 := by decide +kernel

def out641 : List Schedule := []

theorem checked641 : fastSearch 2 11 [2, 0, 7, 1, 4, 6, 3, 5] = out641 := by decide +kernel

theorem next642 : fastNext 2 [2, 0, 1, 7, 4, 3, 6, 5] = [[[2], [0, 1, 7], [4], [3], [6], [5]], [[2], [0, 1], [7], [4], [3, 6], [5]], [[2], [0], [1, 7], [4], [3, 6], [5]]] := by decide +kernel

def out643 : List Schedule := []

theorem checked643 : fastSearch 2 12 [2, 0, 7, 4, 3, 1, 6, 5] = out643 := by decide +kernel

theorem next644 : fastNext 2 [0, 2, 1, 3, 4, 7, 6, 5] = [[[0], [2], [1, 3, 4], [7], [6], [5]], [[0, 2], [1, 3, 4], [7], [6], [5]], [[0], [2], [1, 3], [4, 7], [6], [5]], [[0], [2], [1], [3, 4, 7], [6], [5]], [[0, 2], [1], [3, 4, 7], [6], [5]], [[0, 2], [1, 3, 4, 7], [6], [5]]] := by decide +kernel

def out645 : List Schedule := []

theorem checked645 : fastSearch 2 12 [2, 1, 4, 3, 0, 7, 6, 5] = out645 := by decide +kernel

def out646 : List Schedule := []

theorem checked646 : fastSearch 2 11 [2, 3, 1, 7, 0, 4, 6, 5] = out646 := by decide +kernel

def out647 : List Schedule := []

theorem checked647 : fastSearch 2 11 [2, 3, 1, 0, 7, 6, 4, 5] = out647 := by decide +kernel

def out648 : List Schedule := []

theorem checked648 : fastSearch 2 11 [2, 1, 3, 7, 0, 6, 4, 5] = out648 := by decide +kernel

theorem next649 : fastNext 2 [2, 1, 3, 0, 7, 4, 6, 5] = [[[2], [1, 3], [0, 7], [4], [6], [5]], [[2], [1, 3], [0], [7], [4, 6], [5]], [[2], [1], [3], [0, 7], [4, 6], [5]]] := by decide +kernel

theorem next650 : fastNext 2 [2, 1, 0, 3, 4, 7, 6, 5] = [[[2], [1], [0, 3, 4], [7], [6], [5]], [[2], [1], [0, 3], [4, 7], [6], [5]], [[2], [1], [0], [3, 4, 7], [6], [5]]] := by decide +kernel

def out651 : List Schedule := []

theorem checked651 : fastSearch 2 12 [3, 1, 0, 2, 4, 7, 6, 5] = out651 := by decide +kernel

def out652 : List Schedule := []

theorem checked652 : fastSearch 2 12 [3, 1, 0, 4, 2, 7, 6, 5] = out652 := by decide +kernel

def out653 : List Schedule := []

theorem checked653 : fastSearch 2 12 [1, 0, 3, 2, 7, 4, 6, 5] = out653 := by decide +kernel

def out654 : List Schedule := []

theorem checked654 : fastSearch 2 11 [0, 3, 7, 2, 1, 4, 6, 5] = out654 := by decide +kernel

def out655 : List Schedule := []

theorem checked655 : fastSearch 2 11 [3, 0, 1, 2, 7, 6, 4, 5] = out655 := by decide +kernel

def out656 : List Schedule := []

theorem checked656 : fastSearch 2 11 [3, 0, 7, 2, 1, 6, 4, 5] = out656 := by decide +kernel

theorem next657 : fastNext 2 [0, 3, 1, 2, 7, 4, 6, 5] = [[[0], [3], [1, 2, 7], [4], [6], [5]], [[0, 3], [1], [2], [7], [4, 6], [5]], [[0, 3], [1, 2, 7], [4, 6], [5]]] := by decide +kernel

def out658 : List Schedule := []

theorem checked658 : fastSearch 2 12 [3, 1, 0, 7, 4, 2, 6, 5] = out658 := by decide +kernel

theorem next659 : fastNext 2 [0, 1, 3, 2, 4, 7, 6, 5] = [[[0, 1, 3], [2], [4], [7], [6], [5]], [[0, 1, 3], [2, 4], [7], [6], [5]], [[0, 1], [3], [2], [4, 7], [6], [5]], [[0], [1, 3], [2], [4, 7], [6], [5]], [[0, 1, 3], [2, 4, 7], [6], [5]]] := by decide +kernel

end MarkedDeterminantCoverage2
