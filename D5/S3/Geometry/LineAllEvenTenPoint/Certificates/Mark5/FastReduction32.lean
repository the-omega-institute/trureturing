/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction32
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction32.next640
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next640 : fastNext 5 [0, 2, 1, 4, 3, 7, 6, 5] = [[[0, 2], [1, 4], [3], [7], [6], [5]], [[0, 2], [1], [4], [3, 7], [6], [5]], [[0], [2], [1, 4], [3, 7], [6], [5]]] := by decide +kernel

def out641 : List Schedule := []

theorem checked641 : fastSearch 5 11 [2, 4, 1, 7, 0, 3, 6, 5] = out641 := by decide +kernel

def out642 : List Schedule := []

theorem checked642 : fastSearch 5 11 [2, 4, 1, 0, 7, 6, 3, 5] = out642 := by decide +kernel

def out643 : List Schedule := []

theorem checked643 : fastSearch 5 11 [2, 1, 4, 7, 0, 6, 3, 5] = out643 := by decide +kernel

theorem next644 : fastNext 5 [2, 1, 4, 0, 7, 3, 6, 5] = [[[2], [1, 4], [0, 7], [3], [6], [5]], [[2], [1, 4], [0], [7], [3, 6], [5]], [[2], [1], [4], [0, 7], [3, 6], [5]]] := by decide +kernel

theorem next645 : fastNext 5 [2, 1, 0, 4, 3, 7, 6, 5] = [[[2], [1], [0, 4], [3, 7], [6], [5]]] := by decide +kernel

def out646 : List Schedule := []

theorem checked646 : fastSearch 5 11 [1, 4, 0, 7, 3, 2, 6, 5] = out646 := by decide +kernel

def out647 : List Schedule := []

theorem checked647 : fastSearch 5 11 [1, 4, 0, 3, 7, 6, 2, 5] = out647 := by decide +kernel

def out648 : List Schedule := []

theorem checked648 : fastSearch 5 11 [1, 0, 4, 7, 3, 6, 2, 5] = out648 := by decide +kernel

theorem next649 : fastNext 5 [1, 0, 4, 3, 7, 2, 6, 5] = [[[1], [0, 4], [3, 7], [2], [6], [5]], [[1], [0, 4], [3], [7], [2, 6], [5]], [[1], [0], [4], [3, 7], [2, 6], [5]]] := by decide +kernel

def out650 : List Schedule := []

theorem checked650 : fastSearch 5 11 [4, 0, 3, 1, 7, 2, 6, 5] = out650 := by decide +kernel

def out651 : List Schedule := []

theorem checked651 : fastSearch 5 11 [4, 0, 1, 7, 3, 2, 6, 5] = out651 := by decide +kernel

def out652 : List Schedule := []

theorem checked652 : fastSearch 5 11 [0, 4, 7, 3, 1, 2, 6, 5] = out652 := by decide +kernel

def out653 : List Schedule := []

theorem checked653 : fastSearch 5 11 [4, 0, 1, 3, 7, 6, 2, 5] = out653 := by decide +kernel

def out654 : List Schedule := []

theorem checked654 : fastSearch 5 11 [0, 4, 3, 1, 7, 6, 2, 5] = out654 := by decide +kernel

def out655 : List Schedule := []

theorem checked655 : fastSearch 5 11 [0, 4, 1, 7, 3, 6, 2, 5] = out655 := by decide +kernel

def out656 : List Schedule := []

theorem checked656 : fastSearch 5 11 [4, 0, 7, 3, 1, 6, 2, 5] = out656 := by decide +kernel

theorem next657 : fastNext 5 [0, 4, 1, 3, 7, 2, 6, 5] = [[[0, 4], [1, 3], [7], [2], [6], [5]], [[0, 4], [1], [3, 7], [2], [6], [5]], [[0], [4], [1, 3, 7], [2], [6], [5]], [[0, 4], [1], [3], [7], [2, 6], [5]], [[0], [4], [1, 3], [7], [2, 6], [5]], [[0], [4], [1], [3, 7], [2, 6], [5]], [[0, 4], [1, 3, 7], [2, 6], [5]]] := by decide +kernel

theorem next658 : fastNext 5 [0, 1, 4, 3, 2, 7, 6, 5] = [[[0, 1, 4], [3], [2], [7], [6], [5]], [[0, 1], [4], [3], [2, 7], [6], [5]], [[0], [1, 4], [3], [2, 7], [6], [5]]] := by decide +kernel

def out659 : List Schedule := []

theorem checked659 : fastSearch 5 11 [4, 1, 3, 0, 7, 2, 6, 5] = out659 := by decide +kernel

end MarkedDeterminantCoverage5
