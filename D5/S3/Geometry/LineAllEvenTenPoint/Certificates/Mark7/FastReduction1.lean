/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction1
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction1.checked20
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out20 : List Schedule := []

theorem checked20 : fastSearch 7 10 [2, 3, 1, 5, 6, 0, 4, 7] = out20 := by decide +kernel

def out21 : List Schedule := []

theorem checked21 : fastSearch 7 10 [2, 1, 5, 3, 6, 0, 4, 7] = out21 := by decide +kernel

def out22 : List Schedule := []

theorem checked22 : fastSearch 7 10 [2, 5, 3, 1, 0, 6, 7, 4] = out22 := by decide +kernel

theorem next23 : fastNext 7 [2, 1, 3, 5, 0, 6, 4, 7] = [[[2], [1, 3, 5], [0], [6], [4], [7]], [[2], [1, 3], [5], [0, 6], [4], [7]], [[2], [1], [3, 5], [0, 6], [4], [7]], [[2], [1, 3, 5], [0], [6], [4, 7]]] := by decide +kernel

def out24 : List Schedule := []

theorem checked24 : fastSearch 7 11 [2, 3, 1, 5, 0, 7, 6, 4] = out24 := by decide +kernel

theorem next25 : fastNext 7 [2, 1, 3, 0, 5, 4, 6, 7] = [[[2], [1, 3], [0, 5], [4], [6], [7]], [[2], [1, 3], [0], [5], [4, 6], [7]], [[2], [1], [3], [0, 5], [4, 6], [7]], [[2], [1, 3], [0, 5], [4, 6, 7]]] := by decide +kernel

def out26 : List Schedule := []

theorem checked26 : fastSearch 7 12 [2, 1, 0, 5, 4, 3, 6, 7] = out26 := by decide +kernel

def out27 : List Schedule := []

theorem checked27 : fastSearch 7 11 [2, 3, 1, 4, 0, 6, 5, 7] = out27 := by decide +kernel

def out28 : List Schedule := []

theorem checked28 : fastSearch 7 11 [2, 3, 1, 0, 6, 4, 5, 7] = out28 := by decide +kernel

def out29 : List Schedule := []

theorem checked29 : fastSearch 7 11 [2, 1, 3, 6, 4, 0, 5, 7] = out29 := by decide +kernel

def out30 : List Schedule := []

theorem checked30 : fastSearch 7 11 [2, 1, 3, 6, 4, 0, 7, 5] = out30 := by decide +kernel

theorem next31 : fastNext 7 [2, 1, 3, 0, 4, 6, 5, 7] = [[[2], [1, 3], [0, 4], [6], [5], [7]], [[2], [1, 3], [0], [4, 6], [5], [7]], [[2], [1], [3], [0, 4, 6], [5], [7]], [[2], [1], [3], [0, 4, 6], [5, 7]]] := by decide +kernel

def out32 : List Schedule := []

theorem checked32 : fastSearch 7 10 [2, 4, 1, 6, 0, 3, 5, 7] = out32 := by decide +kernel

def out33 : List Schedule := []

theorem checked33 : fastSearch 7 10 [2, 4, 1, 0, 6, 5, 3, 7] = out33 := by decide +kernel

def out34 : List Schedule := []

theorem checked34 : fastSearch 7 10 [2, 1, 4, 6, 0, 5, 3, 7] = out34 := by decide +kernel

def out35 : List Schedule := []

theorem checked35 : fastSearch 7 10 [2, 4, 1, 6, 0, 7, 5, 3] = out35 := by decide +kernel

theorem next36 : fastNext 7 [2, 1, 4, 0, 6, 3, 5, 7] = [[[2], [1, 4], [0, 6], [3], [5], [7]], [[2], [1, 4], [0], [6], [3, 5], [7]], [[2], [1], [4], [0, 6], [3, 5], [7]], [[2], [1, 4], [0, 6], [3, 5, 7]]] := by decide +kernel

theorem next37 : fastNext 7 [2, 1, 0, 4, 3, 6, 5, 7] = [[[2], [1], [0, 4], [3, 6], [5], [7]]] := by decide +kernel

def out38 : List Schedule := []

theorem checked38 : fastSearch 7 12 [2, 1, 0, 3, 6, 5, 4, 7] = out38 := by decide +kernel

def out39 : List Schedule := []

theorem checked39 : fastSearch 7 12 [2, 1, 6, 5, 4, 3, 0, 7] = out39 := by decide +kernel

end MarkedDeterminantCoverage7
