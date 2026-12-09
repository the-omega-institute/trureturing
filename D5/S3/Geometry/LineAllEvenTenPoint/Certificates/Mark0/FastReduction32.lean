/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction32
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction32.checked640
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out640 : List Schedule := []

theorem checked640 : fastSearch 0 11 [0, 2, 5, 1, 4, 6, 7, 3] = out640 := by decide +kernel

def out641 : List Schedule := []

theorem checked641 : fastSearch 0 11 [0, 2, 1, 5, 6, 4, 7, 3] = out641 := by decide +kernel

def out642 : List Schedule := []

theorem checked642 : fastSearch 0 11 [2, 0, 5, 1, 6, 4, 7, 3] = out642 := by decide +kernel

theorem next643 : fastNext 0 [0, 2, 1, 5, 4, 6, 3, 7] = [[[0], [2], [1, 5], [4, 6], [3], [7]], [[0], [2], [1, 5], [4], [6], [3, 7]], [[0], [2], [1], [5], [4, 6], [3, 7]], [[0, 2], [1, 5], [4, 6], [3, 7]]] := by decide +kernel

def out644 : List Schedule := []

theorem checked644 : fastSearch 0 11 [0, 5, 1, 4, 2, 6, 3, 7] = out644 := by decide +kernel

def out645 : List Schedule := []

theorem checked645 : fastSearch 0 11 [0, 5, 1, 2, 6, 4, 3, 7] = out645 := by decide +kernel

def out646 : List Schedule := []

theorem checked646 : fastSearch 0 11 [0, 1, 5, 6, 4, 2, 3, 7] = out646 := by decide +kernel

def out647 : List Schedule := []

theorem checked647 : fastSearch 0 11 [1, 0, 5, 6, 4, 2, 3, 7] = out647 := by decide +kernel

def out648 : List Schedule := []

theorem checked648 : fastSearch 0 11 [5, 1, 0, 6, 4, 2, 3, 7] = out648 := by decide +kernel

def out649 : List Schedule := []

theorem checked649 : fastSearch 0 11 [0, 5, 1, 2, 4, 6, 7, 3] = out649 := by decide +kernel

def out650 : List Schedule := []

theorem checked650 : fastSearch 0 11 [0, 1, 5, 4, 2, 6, 7, 3] = out650 := by decide +kernel

def out651 : List Schedule := []

theorem checked651 : fastSearch 0 11 [5, 1, 0, 4, 2, 6, 7, 3] = out651 := by decide +kernel

def out652 : List Schedule := []

theorem checked652 : fastSearch 0 11 [0, 1, 5, 2, 6, 4, 7, 3] = out652 := by decide +kernel

def out653 : List Schedule := []

theorem checked653 : fastSearch 0 11 [5, 1, 0, 2, 6, 4, 7, 3] = out653 := by decide +kernel

def out654 : List Schedule := []

theorem checked654 : fastSearch 0 11 [0, 5, 1, 6, 4, 2, 7, 3] = out654 := by decide +kernel

def out655 : List Schedule := []

theorem checked655 : fastSearch 0 11 [5, 1, 0, 6, 4, 2, 7, 3] = out655 := by decide +kernel

theorem next656 : fastNext 0 [0, 1, 5, 2, 4, 6, 3, 7] = [[[0], [1, 5], [2, 4], [6], [3], [7]], [[0], [1, 5], [2], [4, 6], [3], [7]], [[0], [1], [5], [2, 4, 6], [3], [7]], [[0, 1], [5], [2, 4, 6], [3], [7]], [[0, 1, 5], [2, 4, 6], [3], [7]], [[0], [1, 5], [2], [4], [6], [3, 7]], [[0], [1], [5], [2, 4], [6], [3, 7]], [[0, 1, 5], [2, 4], [6], [3, 7]], [[0], [1], [5], [2], [4, 6], [3, 7]], [[0, 1, 5], [2], [4, 6], [3, 7]], [[0], [1, 5], [2, 4, 6], [3, 7]], [[0, 1, 5], [2, 4, 6], [3, 7]]] := by decide +kernel

def out657 : List Schedule := []

theorem checked657 : fastSearch 0 12 [5, 2, 1, 0, 4, 6, 3, 7] = out657 := by decide +kernel

def out658 : List Schedule := []

theorem checked658 : fastSearch 0 10 [0, 5, 2, 4, 1, 7, 3, 6] = out658 := by decide +kernel

def out659 : List Schedule := []

theorem checked659 : fastSearch 0 10 [0, 5, 2, 1, 7, 4, 3, 6] = out659 := by decide +kernel

end MarkedDeterminantCoverage0
