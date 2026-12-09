/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction5
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction5.checked100
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out100 : List Schedule := []

theorem checked100 : fastSearch 0 10 [0, 2, 4, 5, 7, 3, 1, 6] = out100 := by decide +kernel

def out101 : List Schedule := []

theorem checked101 : fastSearch 0 10 [2, 0, 4, 5, 7, 3, 1, 6] = out101 := by decide +kernel

def out102 : List Schedule := []

theorem checked102 : fastSearch 0 10 [4, 2, 0, 5, 7, 3, 1, 6] = out102 := by decide +kernel

def out103 : List Schedule := []

theorem checked103 : fastSearch 0 10 [0, 5, 4, 2, 7, 3, 1, 6] = out103 := by decide +kernel

def out104 : List Schedule := []

theorem checked104 : fastSearch 0 10 [5, 4, 2, 0, 7, 3, 1, 6] = out104 := by decide +kernel

theorem next105 : fastNext 0 [0, 2, 4, 5, 1, 3, 7, 6] = [[[0], [2, 4, 5], [1], [3], [7], [6]], [[0], [2, 4], [5], [1, 3], [7], [6]], [[0], [2], [4, 5], [1, 3], [7], [6]], [[0, 2, 4, 5], [1, 3], [7], [6]], [[0], [2, 4], [5], [1], [3, 7], [6]], [[0], [2], [4, 5], [1], [3, 7], [6]], [[0, 2, 4, 5], [1], [3, 7], [6]], [[0], [2], [4], [5], [1, 3, 7], [6]], [[0, 2], [4], [5], [1, 3, 7], [6]], [[0, 2, 4], [5], [1, 3, 7], [6]], [[0], [2, 4, 5], [1, 3, 7], [6]], [[0, 2, 4, 5], [1, 3, 7], [6]]] := by decide +kernel

def out106 : List Schedule := []

theorem checked106 : fastSearch 0 11 [4, 2, 0, 5, 1, 3, 7, 6] = out106 := by decide +kernel

def out107 : List Schedule := []

theorem checked107 : fastSearch 0 11 [0, 2, 4, 1, 5, 7, 6, 3] = out107 := by decide +kernel

def out108 : List Schedule := []

theorem checked108 : fastSearch 0 11 [2, 0, 4, 1, 5, 7, 6, 3] = out108 := by decide +kernel

def out109 : List Schedule := []

theorem checked109 : fastSearch 0 11 [4, 2, 0, 1, 5, 7, 6, 3] = out109 := by decide +kernel

def out110 : List Schedule := []

theorem checked110 : fastSearch 0 11 [0, 4, 2, 5, 1, 7, 6, 3] = out110 := by decide +kernel

def out111 : List Schedule := []

theorem checked111 : fastSearch 0 11 [4, 2, 0, 5, 1, 7, 6, 3] = out111 := by decide +kernel

theorem next112 : fastNext 0 [0, 2, 4, 1, 5, 3, 6, 7] = [[[0], [2, 4], [1, 5], [3], [6], [7]], [[0], [2, 4], [1], [5], [3, 6], [7]], [[0], [2], [4], [1, 5], [3, 6], [7]], [[0, 2, 4], [1, 5], [3, 6], [7]], [[0], [2, 4], [1], [5], [3], [6, 7]], [[0], [2], [4], [1, 5], [3], [6, 7]], [[0, 2, 4], [1, 5], [3], [6, 7]], [[0], [2], [4], [1], [5], [3, 6, 7]], [[0, 2], [4], [1], [5], [3, 6, 7]], [[0, 2, 4], [1], [5], [3, 6, 7]], [[0], [2, 4], [1, 5], [3, 6, 7]], [[0, 2, 4], [1, 5], [3, 6, 7]]] := by decide +kernel

def out113 : List Schedule := []

theorem checked113 : fastSearch 0 11 [0, 4, 2, 3, 1, 6, 5, 7] = out113 := by decide +kernel

def out114 : List Schedule := []

theorem checked114 : fastSearch 0 10 [0, 4, 2, 6, 1, 5, 3, 7] = out114 := by decide +kernel

def out115 : List Schedule := []

theorem checked115 : fastSearch 0 10 [0, 4, 2, 6, 1, 3, 7, 5] = out115 := by decide +kernel

def out116 : List Schedule := []

theorem checked116 : fastSearch 0 10 [0, 4, 2, 1, 6, 7, 5, 3] = out116 := by decide +kernel

def out117 : List Schedule := []

theorem checked117 : fastSearch 0 10 [4, 0, 2, 1, 6, 7, 5, 3] = out117 := by decide +kernel

theorem next118 : fastNext 0 [0, 4, 2, 1, 6, 3, 5, 7] = [[[0], [4], [2], [1, 6], [3, 5], [7]], [[0], [4], [2], [1, 6], [3], [5, 7]], [[0], [4], [2], [1], [6], [3, 5, 7]], [[0, 4], [2], [1], [6], [3, 5, 7]]] := by decide +kernel

def out119 : List Schedule := []

theorem checked119 : fastSearch 0 10 [0, 6, 4, 2, 3, 1, 5, 7] = out119 := by decide +kernel

end MarkedDeterminantCoverage0
