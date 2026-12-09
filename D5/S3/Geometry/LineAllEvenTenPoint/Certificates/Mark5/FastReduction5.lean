/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction5
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction5.next100
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next100 : fastNext 5 [1, 0, 3, 2, 4, 5, 6, 7] = [[[1], [0, 3], [2, 4], [5], [6], [7]], [[1], [0], [3], [2], [4, 5, 6], [7]], [[1], [0, 3], [2, 4, 5, 6], [7]], [[1], [0, 3], [2], [4], [5], [6, 7]], [[1], [0], [3], [2, 4], [5], [6, 7]], [[1], [0, 3], [2, 4, 5], [6, 7]], [[1], [0, 3], [2, 4], [5, 6, 7]], [[1], [0, 3], [2], [4, 5, 6, 7]], [[1], [0], [3], [2, 4, 5, 6, 7]], [[1], [0, 3], [2, 4, 5, 6, 7]]] := by decide +kernel

def out101 : List Schedule := []

theorem checked101 : fastSearch 5 11 [3, 4, 2, 0, 1, 5, 6, 7] = out101 := by decide +kernel

def out102 : List Schedule := []

theorem checked102 : fastSearch 5 11 [3, 4, 2, 0, 5, 1, 6, 7] = out102 := by decide +kernel

def out103 : List Schedule := []

theorem checked103 : fastSearch 5 11 [3, 4, 2, 0, 1, 6, 5, 7] = out103 := by decide +kernel

def out104 : List Schedule := []

theorem checked104 : fastSearch 5 11 [3, 0, 2, 4, 6, 5, 1, 7] = out104 := by decide +kernel

def out105 : List Schedule := []

theorem checked105 : fastSearch 5 11 [3, 4, 2, 0, 6, 5, 1, 7] = out105 := by decide +kernel

def out106 : List Schedule := []

theorem checked106 : fastSearch 5 11 [3, 2, 0, 4, 1, 5, 7, 6] = out106 := by decide +kernel

def out107 : List Schedule := []

theorem checked107 : fastSearch 5 11 [3, 0, 4, 2, 1, 5, 7, 6] = out107 := by decide +kernel

def out108 : List Schedule := []

theorem checked108 : fastSearch 5 11 [3, 4, 2, 0, 1, 7, 6, 5] = out108 := by decide +kernel

def out109 : List Schedule := []

theorem checked109 : fastSearch 5 11 [3, 2, 0, 4, 7, 6, 5, 1] = out109 := by decide +kernel

def out110 : List Schedule := []

theorem checked110 : fastSearch 5 11 [3, 0, 4, 2, 7, 6, 5, 1] = out110 := by decide +kernel

def out111 : List Schedule := []

theorem checked111 : fastSearch 5 11 [3, 4, 2, 0, 7, 6, 5, 1] = out111 := by decide +kernel

theorem next112 : fastNext 5 [3, 0, 2, 4, 1, 5, 6, 7] = [[[3], [0, 2, 4], [1], [5], [6], [7]], [[3], [0, 2, 4], [1, 5], [6], [7]], [[3], [0, 2, 4], [1], [5, 6], [7]], [[3], [0], [2], [4], [1, 5, 6], [7]], [[3], [0, 2, 4], [1, 5, 6], [7]], [[3], [0, 2], [4], [1], [5], [6, 7]], [[3], [0], [2, 4], [1], [5], [6, 7]], [[3], [0, 2, 4], [1], [5, 6, 7]], [[3], [0, 2], [4], [1, 5, 6, 7]], [[3], [0], [2, 4], [1, 5, 6, 7]], [[3], [0, 2, 4], [1, 5, 6, 7]]] := by decide +kernel

def out113 : List Schedule := []

theorem checked113 : fastSearch 5 12 [0, 3, 2, 1, 6, 5, 4, 7] = out113 := by decide +kernel

def out114 : List Schedule := []

theorem checked114 : fastSearch 5 12 [3, 0, 2, 6, 5, 4, 1, 7] = out114 := by decide +kernel

def out115 : List Schedule := []

theorem checked115 : fastSearch 5 12 [3, 0, 2, 1, 4, 5, 7, 6] = out115 := by decide +kernel

def out116 : List Schedule := []

theorem checked116 : fastSearch 5 10 [3, 0, 4, 2, 7, 5, 1, 6] = out116 := by decide +kernel

def out117 : List Schedule := []

theorem checked117 : fastSearch 5 10 [3, 0, 2, 7, 4, 5, 1, 6] = out117 := by decide +kernel

def out118 : List Schedule := []

theorem checked118 : fastSearch 5 10 [0, 3, 7, 4, 2, 5, 1, 6] = out118 := by decide +kernel

def out119 : List Schedule := []

theorem checked119 : fastSearch 5 10 [3, 0, 2, 4, 7, 5, 6, 1] = out119 := by decide +kernel

end MarkedDeterminantCoverage5
