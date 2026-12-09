/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction10
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction10.checked200
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out200 : List Schedule := []

theorem checked200 : fastSearch 6 11 [2, 4, 1, 0, 5, 6, 3, 7] = out200 := by decide +kernel

def out201 : List Schedule := []

theorem checked201 : fastSearch 6 11 [2, 0, 5, 4, 1, 6, 3, 7] = out201 := by decide +kernel

def out202 : List Schedule := []

theorem checked202 : fastSearch 6 11 [2, 5, 4, 1, 0, 6, 3, 7] = out202 := by decide +kernel

def out203 : List Schedule := []

theorem checked203 : fastSearch 6 11 [2, 4, 1, 0, 5, 3, 7, 6] = out203 := by decide +kernel

def out204 : List Schedule := []

theorem checked204 : fastSearch 6 11 [2, 0, 5, 4, 1, 3, 7, 6] = out204 := by decide +kernel

def out205 : List Schedule := []

theorem checked205 : fastSearch 6 11 [2, 5, 4, 1, 0, 3, 7, 6] = out205 := by decide +kernel

def out206 : List Schedule := []

theorem checked206 : fastSearch 6 11 [2, 0, 1, 4, 5, 7, 6, 3] = out206 := by decide +kernel

def out207 : List Schedule := []

theorem checked207 : fastSearch 6 11 [2, 4, 1, 0, 5, 7, 6, 3] = out207 := by decide +kernel

def out208 : List Schedule := []

theorem checked208 : fastSearch 6 11 [2, 0, 5, 4, 1, 7, 6, 3] = out208 := by decide +kernel

def out209 : List Schedule := []

theorem checked209 : fastSearch 6 11 [2, 5, 4, 1, 0, 7, 6, 3] = out209 := by decide +kernel

theorem next210 : fastNext 6 [2, 0, 1, 4, 5, 3, 6, 7] = [[[2], [0, 1, 4], [5], [3], [6], [7]], [[2], [0, 1], [4, 5], [3], [6], [7]], [[2], [0], [1, 4, 5], [3], [6], [7]], [[2], [0, 1, 4], [5], [3, 6], [7]], [[2], [0], [1, 4, 5], [3, 6], [7]], [[2], [0, 1, 4, 5], [3, 6], [7]], [[2], [0, 1, 4], [5], [3], [6, 7]], [[2], [0], [1, 4, 5], [3], [6, 7]], [[2], [0, 1, 4, 5], [3], [6, 7]], [[2], [0], [1], [4], [5], [3, 6, 7]], [[2], [0, 1, 4], [5], [3, 6, 7]], [[2], [0, 1], [4, 5], [3, 6, 7]], [[2], [0], [1, 4, 5], [3, 6, 7]], [[2], [0, 1, 4, 5], [3, 6, 7]]] := by decide +kernel

def out211 : List Schedule := []

theorem checked211 : fastSearch 6 11 [4, 2, 0, 1, 5, 3, 6, 7] = out211 := by decide +kernel

def out212 : List Schedule := []

theorem checked212 : fastSearch 6 10 [2, 5, 4, 0, 1, 3, 6, 7] = out212 := by decide +kernel

def out213 : List Schedule := []

theorem checked213 : fastSearch 6 10 [2, 4, 0, 5, 3, 1, 6, 7] = out213 := by decide +kernel

def out214 : List Schedule := []

theorem checked214 : fastSearch 6 10 [2, 0, 5, 4, 3, 1, 6, 7] = out214 := by decide +kernel

def out215 : List Schedule := []

theorem checked215 : fastSearch 6 10 [2, 5, 4, 0, 1, 6, 3, 7] = out215 := by decide +kernel

def out216 : List Schedule := []

theorem checked216 : fastSearch 6 10 [2, 5, 4, 0, 6, 3, 1, 7] = out216 := by decide +kernel

def out217 : List Schedule := []

theorem checked217 : fastSearch 6 10 [2, 5, 4, 0, 1, 3, 7, 6] = out217 := by decide +kernel

def out218 : List Schedule := []

theorem checked218 : fastSearch 6 10 [2, 0, 4, 5, 1, 7, 6, 3] = out218 := by decide +kernel

def out219 : List Schedule := []

theorem checked219 : fastSearch 6 10 [2, 5, 4, 0, 1, 7, 6, 3] = out219 := by decide +kernel

end MarkedDeterminantCoverage6
