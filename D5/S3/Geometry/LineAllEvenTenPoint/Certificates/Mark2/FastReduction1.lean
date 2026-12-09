/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction1
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction1.checked20
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out20 : List Schedule := []

theorem checked20 : fastSearch 2 12 [0, 3, 2, 5, 4, 1, 6, 7] = out20 := by decide +kernel

def out21 : List Schedule := []

theorem checked21 : fastSearch 2 11 [3, 0, 2, 6, 4, 1, 5, 7] = out21 := by decide +kernel

def out22 : List Schedule := []

theorem checked22 : fastSearch 2 11 [3, 2, 0, 6, 4, 1, 5, 7] = out22 := by decide +kernel

def out23 : List Schedule := []

theorem checked23 : fastSearch 2 11 [3, 0, 2, 4, 1, 6, 7, 5] = out23 := by decide +kernel

def out24 : List Schedule := []

theorem checked24 : fastSearch 2 11 [3, 0, 2, 1, 6, 4, 7, 5] = out24 := by decide +kernel

theorem next25 : fastNext 2 [3, 0, 2, 1, 4, 6, 5, 7] = [[[3], [0], [2], [1, 4, 6], [5], [7]], [[3], [0, 2], [1, 4, 6], [5], [7]], [[3], [0], [2], [1, 4], [6], [5, 7]], [[3], [0], [2], [1], [4, 6], [5, 7]]] := by decide +kernel

def out26 : List Schedule := []

theorem checked26 : fastSearch 2 11 [3, 0, 2, 4, 6, 1, 5, 7] = out26 := by decide +kernel

def out27 : List Schedule := []

theorem checked27 : fastSearch 2 11 [0, 3, 2, 4, 6, 1, 7, 5] = out27 := by decide +kernel

def out28 : List Schedule := []

theorem checked28 : fastSearch 2 11 [3, 0, 4, 2, 6, 1, 7, 5] = out28 := by decide +kernel

theorem next29 : fastNext 2 [0, 3, 2, 4, 1, 6, 5, 7] = [[[0, 3], [2], [4], [1, 6], [5], [7]], [[0, 3], [2], [4], [1], [6], [5, 7]], [[0], [3], [2], [4], [1, 6], [5, 7]], [[0, 3], [2, 4], [1, 6], [5, 7]]] := by decide +kernel

def out30 : List Schedule := []

theorem checked30 : fastSearch 2 12 [0, 3, 2, 1, 6, 5, 4, 7] = out30 := by decide +kernel

def out31 : List Schedule := []

theorem checked31 : fastSearch 2 12 [3, 0, 2, 1, 4, 5, 7, 6] = out31 := by decide +kernel

def out32 : List Schedule := []

theorem checked32 : fastSearch 2 11 [3, 0, 2, 4, 1, 7, 5, 6] = out32 := by decide +kernel

def out33 : List Schedule := []

theorem checked33 : fastSearch 2 11 [0, 3, 2, 4, 7, 5, 1, 6] = out33 := by decide +kernel

def out34 : List Schedule := [[[[0, 3, 4], [2, 7], [5], [1], [6]], [[4], [3], [0, 7], [2], [5], [1, 6]], [[4], [3, 7], [0, 2, 5, 6], [1]], [[4, 7], [3, 6], [5], [2], [0], [1]], [[7], [4, 6], [3, 5], [2], [0], [1]], [[7], [6], [4, 5], [3], [2], [0, 1]]]]

theorem checked34 : fastSearch 2 11 [0, 3, 4, 2, 7, 5, 1, 6] = out34 := by decide +kernel

theorem next35 : fastNext 2 [0, 3, 2, 4, 1, 5, 7, 6] = [[[0, 3], [2], [4], [1, 5], [7], [6]], [[0, 3], [2], [4], [1], [5, 7], [6]], [[0], [3], [2], [4], [1, 5, 7], [6]], [[0], [3], [2, 4], [1, 5, 7], [6]]] := by decide +kernel

def out36 : List Schedule := []

theorem checked36 : fastSearch 2 11 [3, 0, 2, 1, 5, 7, 4, 6] = out36 := by decide +kernel

def out37 : List Schedule := []

theorem checked37 : fastSearch 2 11 [0, 3, 2, 5, 1, 7, 4, 6] = out37 := by decide +kernel

theorem next38 : fastNext 2 [0, 3, 2, 1, 5, 4, 7, 6] = [[[0, 3], [2], [1, 5], [4], [7], [6]], [[0, 3], [2], [1], [5], [4, 7], [6]], [[0], [3], [2], [1, 5], [4, 7], [6]]] := by decide +kernel

def out39 : List Schedule := []

theorem checked39 : fastSearch 2 12 [3, 0, 2, 5, 4, 1, 7, 6] = out39 := by decide +kernel

end MarkedDeterminantCoverage2
