/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction32
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction32.checked640
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out640 : List Schedule := []

theorem checked640 : fastSearch 6 10 [1, 5, 3, 0, 4, 7, 2, 6] = out640 := by decide +kernel

def out641 : List Schedule := []

theorem checked641 : fastSearch 6 10 [1, 3, 5, 4, 0, 7, 2, 6] = out641 := by decide +kernel

def out642 : List Schedule := []

theorem checked642 : fastSearch 6 10 [5, 3, 1, 4, 0, 7, 2, 6] = out642 := by decide +kernel

theorem next643 : fastNext 6 [1, 3, 5, 0, 4, 2, 7, 6] = [[[1, 3, 5], [0], [4], [2], [7], [6]], [[1, 3], [5], [0, 4], [2], [7], [6]], [[1], [3, 5], [0, 4], [2], [7], [6]], [[1, 3], [5], [0], [4], [2, 7], [6]], [[1], [3, 5], [0], [4], [2, 7], [6]], [[1], [3], [5], [0, 4], [2, 7], [6]], [[1, 3, 5], [0, 4], [2, 7], [6]]] := by decide +kernel

def out644 : List Schedule := []

theorem checked644 : fastSearch 6 10 [5, 3, 1, 0, 2, 7, 4, 6] = out644 := by decide +kernel

def out645 : List Schedule := []

theorem checked645 : fastSearch 6 10 [3, 1, 5, 0, 7, 2, 4, 6] = out645 := by decide +kernel

def out646 : List Schedule := []

theorem checked646 : fastSearch 6 10 [1, 3, 5, 7, 2, 0, 4, 6] = out646 := by decide +kernel

def out647 : List Schedule := []

theorem checked647 : fastSearch 6 10 [5, 3, 1, 7, 2, 0, 4, 6] = out647 := by decide +kernel

def out648 : List Schedule := []

theorem checked648 : fastSearch 6 10 [5, 3, 1, 0, 2, 7, 6, 4] = out648 := by decide +kernel

def out649 : List Schedule := []

theorem checked649 : fastSearch 6 10 [1, 3, 5, 7, 2, 0, 6, 4] = out649 := by decide +kernel

def out650 : List Schedule := []

theorem checked650 : fastSearch 6 10 [5, 3, 1, 7, 2, 0, 6, 4] = out650 := by decide +kernel

theorem next651 : fastNext 6 [1, 3, 5, 0, 2, 7, 4, 6] = [[[1, 3, 5], [0], [2], [7], [4], [6]], [[1, 3], [5], [0, 2], [7], [4], [6]], [[1], [3, 5], [0, 2], [7], [4], [6]], [[1, 3], [5], [0], [2, 7], [4], [6]], [[1], [3, 5], [0], [2, 7], [4], [6]], [[1], [3], [5], [0, 2, 7], [4], [6]], [[1, 3, 5], [0, 2, 7], [4], [6]], [[1, 3, 5], [0], [2], [7], [4, 6]], [[1], [3], [5], [0, 2, 7], [4, 6]], [[1, 3, 5], [0, 2, 7], [4, 6]]] := by decide +kernel

def out652 : List Schedule := []

theorem checked652 : fastSearch 6 11 [1, 3, 0, 5, 7, 4, 2, 6] = out652 := by decide +kernel

def out653 : List Schedule := []

theorem checked653 : fastSearch 6 11 [3, 1, 5, 0, 7, 4, 2, 6] = out653 := by decide +kernel

theorem next654 : fastNext 6 [1, 3, 0, 5, 2, 4, 7, 6] = [[[1, 3], [0, 5], [2], [4], [7], [6]], [[1, 3], [0], [5], [2, 4], [7], [6]], [[1], [3], [0, 5], [2, 4], [7], [6]], [[1, 3], [0], [5], [2], [4, 7], [6]], [[1], [3], [0, 5], [2], [4, 7], [6]], [[1], [3], [0], [5], [2, 4, 7], [6]], [[1, 3], [0, 5], [2, 4, 7], [6]]] := by decide +kernel

def out655 : List Schedule := []

theorem checked655 : fastSearch 6 11 [1, 3, 5, 2, 0, 7, 4, 6] = out655 := by decide +kernel

def out656 : List Schedule := []

theorem checked656 : fastSearch 6 11 [3, 1, 0, 2, 7, 5, 4, 6] = out656 := by decide +kernel

def out657 : List Schedule := []

theorem checked657 : fastSearch 6 11 [1, 3, 2, 0, 7, 5, 4, 6] = out657 := by decide +kernel

def out658 : List Schedule := []

theorem checked658 : fastSearch 6 11 [1, 3, 0, 7, 5, 2, 4, 6] = out658 := by decide +kernel

def out659 : List Schedule := []

theorem checked659 : fastSearch 6 11 [3, 1, 2, 0, 7, 5, 6, 4] = out659 := by decide +kernel

end MarkedDeterminantCoverage6
