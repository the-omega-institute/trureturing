/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction10
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction10.next200
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next200 : fastNext 7 [1, 3, 0, 4, 6, 2, 5, 7] = [[[1, 3], [0, 4], [6], [2], [5], [7]], [[1, 3], [0], [4, 6], [2], [5], [7]], [[1], [3], [0, 4, 6], [2], [5], [7]], [[1, 3], [0], [4], [6], [2, 5], [7]], [[1], [3], [0, 4], [6], [2, 5], [7]], [[1], [3], [0], [4, 6], [2, 5], [7]], [[1, 3], [0, 4, 6], [2, 5], [7]], [[1], [3], [0, 4, 6], [2], [5, 7]], [[1, 3], [0, 4], [6], [2, 5, 7]], [[1, 3], [0], [4, 6], [2, 5, 7]], [[1], [3], [0, 4, 6], [2, 5, 7]], [[1, 3], [0, 4, 6], [2, 5, 7]]] := by decide +kernel

def out201 : List Schedule := []

theorem checked201 : fastSearch 7 10 [1, 4, 0, 6, 3, 2, 5, 7] = out201 := by decide +kernel

def out202 : List Schedule := []

theorem checked202 : fastSearch 7 10 [1, 4, 0, 3, 6, 5, 2, 7] = out202 := by decide +kernel

def out203 : List Schedule := []

theorem checked203 : fastSearch 7 10 [1, 0, 4, 6, 3, 5, 2, 7] = out203 := by decide +kernel

def out204 : List Schedule := []

theorem checked204 : fastSearch 7 10 [1, 4, 0, 6, 3, 7, 5, 2] = out204 := by decide +kernel

theorem next205 : fastNext 7 [1, 0, 4, 3, 6, 2, 5, 7] = [[[1], [0, 4], [3, 6], [2], [5], [7]], [[1], [0, 4], [3], [6], [2, 5], [7]], [[1], [0], [4], [3, 6], [2, 5], [7]], [[1], [0, 4], [3, 6], [2, 5, 7]]] := by decide +kernel

def out206 : List Schedule := []

theorem checked206 : fastSearch 7 11 [1, 4, 3, 0, 2, 6, 7, 5] = out206 := by decide +kernel

theorem next207 : fastNext 7 [1, 0, 3, 4, 2, 6, 5, 7] = [[[1], [0, 3, 4], [2], [6], [5], [7]], [[1], [0, 3], [4], [2, 6], [5], [7]], [[1], [0], [3, 4], [2, 6], [5], [7]], [[1], [0, 3, 4], [2], [6], [5, 7]]] := by decide +kernel

def out208 : List Schedule := []

theorem checked208 : fastSearch 7 10 [3, 1, 6, 0, 2, 5, 4, 7] = out208 := by decide +kernel

def out209 : List Schedule := []

theorem checked209 : fastSearch 7 10 [3, 1, 0, 6, 5, 2, 4, 7] = out209 := by decide +kernel

def out210 : List Schedule := []

theorem checked210 : fastSearch 7 10 [1, 3, 6, 0, 5, 2, 4, 7] = out210 := by decide +kernel

def out211 : List Schedule := []

theorem checked211 : fastSearch 7 10 [3, 1, 6, 0, 5, 2, 7, 4] = out211 := by decide +kernel

theorem next212 : fastNext 7 [1, 3, 0, 6, 2, 5, 4, 7] = [[[1, 3], [0, 6], [2], [5], [4], [7]], [[1, 3], [0], [6], [2, 5], [4], [7]], [[1], [3], [0, 6], [2, 5], [4], [7]], [[1, 3], [0, 6], [2, 5], [4, 7]]] := by decide +kernel

theorem next213 : fastNext 7 [1, 0, 3, 2, 6, 5, 4, 7] = [[[1], [0, 3], [2, 6], [5], [4], [7]]] := by decide +kernel

def out214 : List Schedule := []

theorem checked214 : fastSearch 7 12 [1, 0, 3, 5, 4, 2, 7, 6] = out214 := by decide +kernel

def out215 : List Schedule := []

theorem checked215 : fastSearch 7 12 [1, 3, 0, 4, 2, 7, 6, 5] = out215 := by decide +kernel

def out216 : List Schedule := []

theorem checked216 : fastSearch 7 12 [1, 3, 0, 2, 7, 6, 5, 4] = out216 := by decide +kernel

def out217 : List Schedule := []

theorem checked217 : fastSearch 7 12 [1, 0, 3, 7, 6, 5, 4, 2] = out217 := by decide +kernel

def out218 : List Schedule := []

theorem checked218 : fastSearch 7 12 [1, 3, 0, 7, 6, 5, 4, 2] = out218 := by decide +kernel

theorem next219 : fastNext 7 [1, 0, 3, 2, 4, 5, 6, 7] = [[[1], [0, 3], [2, 4], [5], [6], [7]], [[1], [0, 3], [2], [4, 5], [6], [7]], [[1], [0], [3], [2, 4, 5], [6], [7]], [[1], [0, 3], [2], [4], [5, 6], [7]], [[1], [0], [3], [2, 4], [5, 6], [7]], [[1], [0], [3], [2], [4, 5, 6], [7]], [[1], [0], [3], [2, 4, 5], [6, 7]], [[1], [0, 3], [2, 4], [5, 6, 7]], [[1], [0, 3], [2], [4, 5, 6, 7]], [[1], [0], [3], [2, 4, 5, 6, 7]], [[1], [0, 3], [2, 4, 5, 6, 7]]] := by decide +kernel

end MarkedDeterminantCoverage7
