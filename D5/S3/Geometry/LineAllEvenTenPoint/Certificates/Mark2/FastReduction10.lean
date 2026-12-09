/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction10
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction10.checked200
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out200 : List Schedule := []

theorem checked200 : fastSearch 2 11 [1, 2, 0, 6, 4, 7, 5, 3] = out200 := by decide +kernel

def out201 : List Schedule := []

theorem checked201 : fastSearch 2 11 [1, 0, 6, 2, 4, 7, 5, 3] = out201 := by decide +kernel

def out202 : List Schedule := []

theorem checked202 : fastSearch 2 11 [1, 6, 2, 0, 4, 7, 5, 3] = out202 := by decide +kernel

theorem next203 : fastNext 2 [1, 0, 2, 6, 4, 3, 5, 7] = [[[1], [0, 2, 6], [4], [3], [5], [7]], [[1], [0], [2], [6], [4], [3, 5, 7]], [[1], [0, 2], [6], [4], [3, 5, 7]], [[1], [0], [2, 6], [4], [3, 5, 7]], [[1], [0, 2, 6], [4], [3, 5, 7]]] := by decide +kernel

def out204 : List Schedule := []

theorem checked204 : fastSearch 2 11 [1, 2, 6, 0, 4, 5, 3, 7] = out204 := by decide +kernel

def out205 : List Schedule := []

theorem checked205 : fastSearch 2 11 [1, 2, 6, 0, 4, 3, 7, 5] = out205 := by decide +kernel

def out206 : List Schedule := []

theorem checked206 : fastSearch 2 11 [2, 1, 0, 6, 4, 7, 5, 3] = out206 := by decide +kernel

theorem next207 : fastNext 2 [1, 2, 0, 6, 4, 3, 5, 7] = [[[1], [2], [0, 6], [4], [3, 5], [7]], [[1], [2], [0, 6], [4], [3], [5, 7]], [[1], [2], [0], [6], [4], [3, 5, 7]], [[1, 2], [0], [6], [4], [3, 5, 7]]] := by decide +kernel

def out208 : List Schedule := []

theorem checked208 : fastSearch 2 12 [1, 6, 4, 3, 2, 0, 5, 7] = out208 := by decide +kernel

def out209 : List Schedule := []

theorem checked209 : fastSearch 2 11 [1, 4, 2, 0, 3, 6, 7, 5] = out209 := by decide +kernel

def out210 : List Schedule := []

theorem checked210 : fastSearch 2 11 [1, 0, 2, 4, 7, 6, 3, 5] = out210 := by decide +kernel

def out211 : List Schedule := []

theorem checked211 : fastSearch 2 11 [1, 2, 0, 4, 7, 6, 3, 5] = out211 := by decide +kernel

def out212 : List Schedule := []

theorem checked212 : fastSearch 2 11 [1, 0, 4, 2, 7, 6, 3, 5] = out212 := by decide +kernel

def out213 : List Schedule := []

theorem checked213 : fastSearch 2 11 [1, 4, 2, 0, 7, 6, 3, 5] = out213 := by decide +kernel

theorem next214 : fastNext 2 [1, 0, 2, 4, 3, 6, 7, 5] = [[[1], [0, 2, 4], [3], [6], [7], [5]], [[1], [0], [2], [4], [3, 6, 7], [5]], [[1], [0, 2], [4], [3, 6, 7], [5]], [[1], [0], [2, 4], [3, 6, 7], [5]], [[1], [0, 2, 4], [3, 6, 7], [5]]] := by decide +kernel

def out215 : List Schedule := []

theorem checked215 : fastSearch 2 12 [1, 4, 3, 2, 0, 6, 7, 5] = out215 := by decide +kernel

def out216 : List Schedule := []

theorem checked216 : fastSearch 2 9 [6, 1, 2, 3, 0, 7, 4, 5] = out216 := by decide +kernel

def out217 : List Schedule := []

theorem checked217 : fastSearch 2 9 [6, 1, 2, 0, 7, 3, 4, 5] = out217 := by decide +kernel

def out218 : List Schedule := []

theorem checked218 : fastSearch 2 9 [1, 6, 2, 7, 3, 0, 4, 5] = out218 := by decide +kernel

def out219 : List Schedule := []

theorem checked219 : fastSearch 2 9 [6, 1, 2, 0, 3, 7, 5, 4] = out219 := by decide +kernel

end MarkedDeterminantCoverage2
