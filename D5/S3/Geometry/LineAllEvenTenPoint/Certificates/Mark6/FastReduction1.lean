/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction1
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction1.checked20
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out20 : List Schedule := []

theorem checked20 : fastSearch 6 10 [3, 4, 1, 6, 5, 2, 0, 7] = out20 := by decide +kernel

def out21 : List Schedule := []

theorem checked21 : fastSearch 6 10 [3, 1, 4, 5, 2, 0, 7, 6] = out21 := by decide +kernel

def out22 : List Schedule := []

theorem checked22 : fastSearch 6 10 [3, 1, 4, 0, 2, 7, 6, 5] = out22 := by decide +kernel

def out23 : List Schedule := []

theorem checked23 : fastSearch 6 10 [3, 4, 1, 2, 0, 7, 6, 5] = out23 := by decide +kernel

def out24 : List Schedule := []

theorem checked24 : fastSearch 6 10 [3, 4, 1, 0, 7, 6, 5, 2] = out24 := by decide +kernel

def out25 : List Schedule := []

theorem checked25 : fastSearch 6 10 [3, 1, 4, 7, 6, 5, 2, 0] = out25 := by decide +kernel

def out26 : List Schedule := []

theorem checked26 : fastSearch 6 10 [3, 4, 1, 7, 6, 5, 2, 0] = out26 := by decide +kernel

theorem next27 : fastNext 6 [3, 1, 4, 0, 2, 5, 6, 7] = [[[3], [1, 4], [0, 2], [5], [6], [7]], [[3], [1, 4], [0], [2, 5], [6], [7]], [[3], [1], [4], [0, 2, 5], [6], [7]], [[3], [1, 4], [0, 2, 5, 6], [7]], [[3], [1], [4], [0, 2, 5], [6, 7]], [[3], [1], [4], [0], [2], [5, 6, 7]], [[3], [1, 4], [0, 2], [5, 6, 7]], [[3], [1, 4], [0], [2, 5, 6, 7]], [[3], [1], [4], [0, 2, 5, 6, 7]], [[3], [1, 4], [0, 2, 5, 6, 7]]] := by decide +kernel

def out28 : List Schedule := []

theorem checked28 : fastSearch 6 11 [3, 1, 0, 4, 5, 2, 6, 7] = out28 := by decide +kernel

def out29 : List Schedule := []

theorem checked29 : fastSearch 6 10 [4, 3, 1, 0, 5, 2, 6, 7] = out29 := by decide +kernel

def out30 : List Schedule := []

theorem checked30 : fastSearch 6 10 [3, 1, 4, 5, 0, 2, 6, 7] = out30 := by decide +kernel

def out31 : List Schedule := []

theorem checked31 : fastSearch 6 10 [1, 4, 3, 5, 0, 2, 6, 7] = out31 := by decide +kernel

def out32 : List Schedule := []

theorem checked32 : fastSearch 6 10 [4, 3, 1, 0, 5, 6, 2, 7] = out32 := by decide +kernel

def out33 : List Schedule := []

theorem checked33 : fastSearch 6 10 [4, 3, 1, 0, 5, 2, 7, 6] = out33 := by decide +kernel

def out34 : List Schedule := []

theorem checked34 : fastSearch 6 10 [1, 3, 4, 0, 5, 7, 6, 2] = out34 := by decide +kernel

def out35 : List Schedule := []

theorem checked35 : fastSearch 6 10 [4, 3, 1, 0, 5, 7, 6, 2] = out35 := by decide +kernel

def out36 : List Schedule := []

theorem checked36 : fastSearch 6 10 [3, 1, 4, 5, 0, 7, 6, 2] = out36 := by decide +kernel

def out37 : List Schedule := []

theorem checked37 : fastSearch 6 10 [1, 4, 3, 5, 0, 7, 6, 2] = out37 := by decide +kernel

def out38 : List Schedule := []

theorem checked38 : fastSearch 6 10 [4, 3, 1, 5, 0, 7, 6, 2] = out38 := by decide +kernel

theorem next39 : fastNext 6 [1, 3, 4, 0, 5, 2, 6, 7] = [[[1, 3, 4], [0], [5], [2], [6], [7]], [[1, 3], [4], [0, 5], [2], [6], [7]], [[1], [3, 4], [0, 5], [2], [6], [7]], [[1, 3, 4], [0], [5], [2, 6], [7]], [[1, 3, 4], [0], [5], [2], [6, 7]], [[1], [3], [4], [0], [5], [2, 6, 7]], [[1, 3, 4], [0], [5], [2, 6, 7]], [[1, 3], [4], [0, 5], [2, 6, 7]], [[1], [3, 4], [0, 5], [2, 6, 7]], [[1, 3, 4], [0, 5], [2, 6, 7]]] := by decide +kernel

end MarkedDeterminantCoverage6
