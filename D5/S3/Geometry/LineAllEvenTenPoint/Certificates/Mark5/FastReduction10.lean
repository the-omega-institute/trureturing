/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction10
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction10.checked200
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out200 : List Schedule := []

theorem checked200 : fastSearch 5 10 [2, 4, 0, 1, 6, 5, 7, 3] = out200 := by decide +kernel

def out201 : List Schedule := []

theorem checked201 : fastSearch 5 10 [2, 0, 4, 6, 1, 5, 7, 3] = out201 := by decide +kernel

theorem next202 : fastNext 5 [2, 0, 4, 1, 6, 5, 3, 7] = [[[2], [0, 4], [1, 6], [5], [3], [7]], [[2], [0, 4], [1], [6], [5], [3, 7]], [[2], [0], [4], [1, 6], [5], [3, 7]]] := by decide +kernel

def out203 : List Schedule := [[[[2], [4], [0, 6], [5], [3], [1, 7]], [[2, 4, 6], [0, 5], [3], [7], [1]], [[6], [4], [2, 5], [0, 3, 7], [1]], [[6], [4], [5], [2, 7], [3], [0, 1]], [[6], [4, 5, 7], [2], [3], [1], [0]], [[6, 7], [5], [4], [2, 3], [1], [0]]]]

theorem checked203 : fastSearch 5 11 [2, 4, 0, 6, 5, 3, 1, 7] = out203 := by decide +kernel

def out204 : List Schedule := []

theorem checked204 : fastSearch 5 11 [2, 4, 0, 1, 3, 5, 7, 6] = out204 := by decide +kernel

def out205 : List Schedule := []

theorem checked205 : fastSearch 5 11 [2, 0, 4, 3, 1, 5, 7, 6] = out205 := by decide +kernel

def out206 : List Schedule := []

theorem checked206 : fastSearch 5 11 [2, 4, 0, 5, 3, 1, 7, 6] = out206 := by decide +kernel

def out207 : List Schedule := []

theorem checked207 : fastSearch 5 11 [2, 4, 0, 3, 1, 7, 6, 5] = out207 := by decide +kernel

def out208 : List Schedule := []

theorem checked208 : fastSearch 5 11 [2, 4, 0, 1, 7, 6, 5, 3] = out208 := by decide +kernel

def out209 : List Schedule := []

theorem checked209 : fastSearch 5 11 [2, 0, 4, 7, 6, 5, 3, 1] = out209 := by decide +kernel

def out210 : List Schedule := []

theorem checked210 : fastSearch 5 11 [2, 4, 0, 7, 6, 5, 3, 1] = out210 := by decide +kernel

theorem next211 : fastNext 5 [2, 0, 4, 1, 3, 5, 6, 7] = [[[2], [0, 4], [1, 3], [5], [6], [7]], [[2], [0], [4], [1], [3, 5, 6], [7]], [[2], [0, 4], [1, 3, 5, 6], [7]], [[2], [0, 4], [1], [3], [5], [6, 7]], [[2], [0], [4], [1, 3], [5], [6, 7]], [[2], [0, 4], [1, 3, 5], [6, 7]], [[2], [0, 4], [1, 3], [5, 6, 7]], [[2], [0, 4], [1], [3, 5, 6, 7]], [[2], [0], [4], [1, 3, 5, 6, 7]], [[2], [0, 4], [1, 3, 5, 6, 7]]] := by decide +kernel

def out212 : List Schedule := []

theorem checked212 : fastSearch 5 11 [2, 0, 1, 6, 4, 5, 3, 7] = out212 := by decide +kernel

def out213 : List Schedule := []

theorem checked213 : fastSearch 5 11 [0, 2, 6, 4, 1, 5, 3, 7] = out213 := by decide +kernel

def out214 : List Schedule := []

theorem checked214 : fastSearch 5 11 [2, 0, 1, 4, 6, 5, 7, 3] = out214 := by decide +kernel

def out215 : List Schedule := []

theorem checked215 : fastSearch 5 11 [0, 2, 4, 1, 6, 5, 7, 3] = out215 := by decide +kernel

def out216 : List Schedule := []

theorem checked216 : fastSearch 5 11 [0, 2, 1, 6, 4, 5, 7, 3] = out216 := by decide +kernel

def out217 : List Schedule := []

theorem checked217 : fastSearch 5 11 [2, 0, 6, 4, 1, 5, 7, 3] = out217 := by decide +kernel

theorem next218 : fastNext 5 [0, 2, 1, 4, 6, 5, 3, 7] = [[[0, 2], [1, 4], [6], [5], [3], [7]], [[0, 2], [1], [4, 6], [5], [3], [7]], [[0], [2], [1, 4, 6], [5], [3], [7]], [[0, 2], [1], [4], [6], [5], [3, 7]], [[0], [2], [1, 4], [6], [5], [3, 7]], [[0], [2], [1], [4, 6], [5], [3, 7]], [[0, 2], [1, 4, 6], [5], [3, 7]]] := by decide +kernel

def out219 : List Schedule := []

theorem checked219 : fastSearch 5 11 [2, 4, 0, 6, 1, 5, 3, 7] = out219 := by decide +kernel

end MarkedDeterminantCoverage5
