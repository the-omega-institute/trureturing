/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction1
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction1.checked20
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out20 : List Schedule := []

theorem checked20 : fastSearch 0 11 [0, 3, 2, 4, 6, 1, 7, 5] = out20 := by decide +kernel

def out21 : List Schedule := []

theorem checked21 : fastSearch 0 11 [3, 0, 4, 2, 6, 1, 7, 5] = out21 := by decide +kernel

theorem next22 : fastNext 0 [0, 3, 2, 4, 1, 6, 5, 7] = [[[0], [3], [2, 4], [1, 6], [5], [7]], [[0], [3], [2, 4], [1], [6], [5, 7]], [[0], [3], [2], [4], [1, 6], [5, 7]], [[0, 3], [2, 4], [1, 6], [5, 7]]] := by decide +kernel

def out23 : List Schedule := []

theorem checked23 : fastSearch 0 12 [0, 3, 2, 1, 6, 5, 4, 7] = out23 := by decide +kernel

def out24 : List Schedule := []

theorem checked24 : fastSearch 0 12 [3, 0, 2, 1, 6, 5, 4, 7] = out24 := by decide +kernel

def out25 : List Schedule := []

theorem checked25 : fastSearch 0 12 [3, 0, 2, 6, 5, 4, 1, 7] = out25 := by decide +kernel

def out26 : List Schedule := []

theorem checked26 : fastSearch 0 11 [0, 3, 4, 2, 5, 1, 7, 6] = out26 := by decide +kernel

def out27 : List Schedule := []

theorem checked27 : fastSearch 0 11 [0, 3, 4, 2, 1, 7, 5, 6] = out27 := by decide +kernel

def out28 : List Schedule := []

theorem checked28 : fastSearch 0 11 [0, 3, 2, 4, 7, 5, 1, 6] = out28 := by decide +kernel

def out29 : List Schedule := []

theorem checked29 : fastSearch 0 11 [3, 0, 2, 4, 7, 5, 1, 6] = out29 := by decide +kernel

theorem next30 : fastNext 0 [0, 3, 2, 4, 1, 5, 7, 6] = [[[0], [3], [2, 4], [1, 5], [7], [6]], [[0], [3], [2, 4], [1], [5, 7], [6]], [[0], [3], [2], [4], [1, 5, 7], [6]], [[0, 3], [2], [4], [1, 5, 7], [6]]] := by decide +kernel

def out31 : List Schedule := []

theorem checked31 : fastSearch 0 10 [0, 3, 5, 2, 7, 1, 4, 6] = out31 := by decide +kernel

def out32 : List Schedule := []

theorem checked32 : fastSearch 0 10 [0, 3, 5, 2, 1, 7, 6, 4] = out32 := by decide +kernel

def out33 : List Schedule := []

theorem checked33 : fastSearch 0 10 [0, 3, 2, 5, 7, 1, 6, 4] = out33 := by decide +kernel

def out34 : List Schedule := []

theorem checked34 : fastSearch 0 10 [3, 0, 5, 2, 7, 1, 6, 4] = out34 := by decide +kernel

theorem next35 : fastNext 0 [0, 3, 2, 5, 1, 7, 4, 6] = [[[0], [3], [2, 5], [1, 7], [4], [6]], [[0], [3], [2, 5], [1], [7], [4, 6]], [[0], [3], [2], [5], [1, 7], [4, 6]], [[0, 3], [2, 5], [1, 7], [4, 6]]] := by decide +kernel

theorem next36 : fastNext 0 [0, 3, 2, 1, 5, 4, 7, 6] = [[[0], [3], [2], [1, 5], [4, 7], [6]]] := by decide +kernel

def out37 : List Schedule := []

theorem checked37 : fastSearch 0 12 [0, 3, 2, 1, 4, 7, 6, 5] = out37 := by decide +kernel

def out38 : List Schedule := []

theorem checked38 : fastSearch 0 12 [3, 0, 2, 1, 4, 7, 6, 5] = out38 := by decide +kernel

def out39 : List Schedule := []

theorem checked39 : fastSearch 0 12 [3, 0, 2, 1, 7, 6, 5, 4] = out39 := by decide +kernel

end MarkedDeterminantCoverage0
