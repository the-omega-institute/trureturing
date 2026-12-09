/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction32
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction32.checked640
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out640 : List Schedule := []

theorem checked640 : fastSearch 1 10 [1, 5, 3, 0, 2, 7, 6, 4] = out640 := by decide +kernel

def out641 : List Schedule := []

theorem checked641 : fastSearch 1 10 [1, 3, 5, 2, 0, 7, 6, 4] = out641 := by decide +kernel

def out642 : List Schedule := []

theorem checked642 : fastSearch 1 10 [5, 3, 1, 2, 0, 7, 6, 4] = out642 := by decide +kernel

def out643 : List Schedule := []

theorem checked643 : fastSearch 1 10 [1, 3, 5, 0, 7, 2, 6, 4] = out643 := by decide +kernel

def out644 : List Schedule := []

theorem checked644 : fastSearch 1 10 [5, 3, 1, 0, 7, 2, 6, 4] = out644 := by decide +kernel

def out645 : List Schedule := []

theorem checked645 : fastSearch 1 10 [1, 5, 3, 7, 2, 0, 6, 4] = out645 := by decide +kernel

def out646 : List Schedule := []

theorem checked646 : fastSearch 1 10 [5, 3, 1, 7, 2, 0, 6, 4] = out646 := by decide +kernel

theorem next647 : fastNext 1 [1, 3, 5, 0, 2, 7, 4, 6] = [[[1], [3, 5], [0, 2], [7], [4], [6]], [[1], [3, 5], [0], [2, 7], [4], [6]], [[1], [3], [5], [0, 2, 7], [4], [6]], [[1, 3], [5], [0, 2, 7], [4], [6]], [[1, 3, 5], [0, 2, 7], [4], [6]], [[1], [3, 5], [0], [2], [7], [4, 6]], [[1], [3], [5], [0, 2], [7], [4, 6]], [[1, 3, 5], [0, 2], [7], [4, 6]], [[1], [3], [5], [0], [2, 7], [4, 6]], [[1, 3, 5], [0], [2, 7], [4, 6]], [[1], [3, 5], [0, 2, 7], [4, 6]], [[1, 3, 5], [0, 2, 7], [4, 6]]] := by decide +kernel

def out648 : List Schedule := []

theorem checked648 : fastSearch 1 11 [1, 3, 0, 5, 7, 4, 2, 6] = out648 := by decide +kernel

theorem next649 : fastNext 1 [1, 3, 0, 5, 2, 4, 7, 6] = [[[1], [3], [0, 5], [2, 4], [7], [6]], [[1], [3], [0, 5], [2], [4, 7], [6]], [[1], [3], [0], [5], [2, 4, 7], [6]], [[1, 3], [0], [5], [2, 4, 7], [6]]] := by decide +kernel

def out650 : List Schedule := []

theorem checked650 : fastSearch 1 11 [1, 3, 5, 2, 0, 7, 4, 6] = out650 := by decide +kernel

def out651 : List Schedule := []

theorem checked651 : fastSearch 1 11 [3, 1, 5, 2, 0, 7, 4, 6] = out651 := by decide +kernel

def out652 : List Schedule := []

theorem checked652 : fastSearch 1 11 [1, 3, 2, 0, 7, 5, 4, 6] = out652 := by decide +kernel

def out653 : List Schedule := []

theorem checked653 : fastSearch 1 11 [1, 3, 0, 7, 5, 2, 4, 6] = out653 := by decide +kernel

def out654 : List Schedule := []

theorem checked654 : fastSearch 1 11 [3, 1, 7, 5, 2, 0, 4, 6] = out654 := by decide +kernel

def out655 : List Schedule := []

theorem checked655 : fastSearch 1 11 [1, 3, 2, 0, 5, 7, 6, 4] = out655 := by decide +kernel

def out656 : List Schedule := []

theorem checked656 : fastSearch 1 11 [3, 1, 2, 0, 7, 5, 6, 4] = out656 := by decide +kernel

def out657 : List Schedule := []

theorem checked657 : fastSearch 1 11 [3, 1, 7, 5, 2, 0, 6, 4] = out657 := by decide +kernel

theorem next658 : fastNext 1 [1, 3, 0, 2, 5, 7, 4, 6] = [[[1], [3], [0, 2, 5], [7], [4], [6]], [[1, 3], [0, 2, 5], [7], [4], [6]], [[1], [3], [0, 2], [5, 7], [4], [6]], [[1], [3], [0], [2, 5, 7], [4], [6]], [[1, 3], [0], [2, 5, 7], [4], [6]], [[1, 3], [0, 2, 5, 7], [4], [6]], [[1], [3], [0, 2], [5], [7], [4, 6]], [[1], [3], [0], [2, 5], [7], [4, 6]], [[1], [3], [0], [2], [5, 7], [4, 6]], [[1, 3], [0, 2], [5, 7], [4, 6]], [[1, 3], [0, 2, 5, 7], [4, 6]]] := by decide +kernel

def out659 : List Schedule := []

theorem checked659 : fastSearch 1 11 [1, 5, 3, 0, 2, 7, 4, 6] = out659 := by decide +kernel

end MarkedDeterminantCoverage1
