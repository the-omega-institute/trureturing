/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction10
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction10.checked200
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out200 : List Schedule := []

theorem checked200 : fastSearch 1 10 [1, 0, 5, 4, 7, 2, 6, 3] = out200 := by decide +kernel

theorem next201 : fastNext 1 [1, 0, 5, 4, 2, 7, 3, 6] = [[[1], [0, 5], [4], [2, 7], [3], [6]], [[1], [0, 5], [4], [2], [7], [3, 6]], [[1], [0], [5], [4], [2, 7], [3, 6]]] := by decide +kernel

theorem next202 : fastNext 1 [1, 0, 5, 2, 4, 3, 7, 6] = [[[1], [0, 5], [2, 4], [3], [7], [6]], [[1], [0, 5], [2], [4], [3, 7], [6]], [[1], [0], [5], [2, 4], [3, 7], [6]]] := by decide +kernel

def out203 : List Schedule := []

theorem checked203 : fastSearch 1 12 [1, 5, 2, 0, 4, 7, 6, 3] = out203 := by decide +kernel

theorem next204 : fastNext 1 [1, 0, 2, 5, 4, 3, 6, 7] = [[[1], [0, 2, 5], [4], [3], [6], [7]], [[1], [0, 2], [5], [4], [3, 6], [7]], [[1], [0], [2, 5], [4], [3, 6], [7]], [[1], [0, 2], [5], [4], [3], [6, 7]], [[1], [0], [2, 5], [4], [3], [6, 7]], [[1], [0], [2], [5], [4], [3, 6, 7]], [[1], [0, 2, 5], [4], [3, 6, 7]]] := by decide +kernel

def out205 : List Schedule := []

theorem checked205 : fastSearch 1 13 [0, 2, 1, 5, 4, 3, 6, 7] = out205 := by decide +kernel

def out206 : List Schedule := []

theorem checked206 : fastSearch 1 13 [2, 1, 0, 5, 4, 3, 6, 7] = out206 := by decide +kernel

def out207 : List Schedule := []

theorem checked207 : fastSearch 1 13 [1, 0, 5, 4, 3, 2, 6, 7] = out207 := by decide +kernel

def out208 : List Schedule := []

theorem checked208 : fastSearch 1 13 [0, 5, 4, 3, 2, 1, 6, 7] = out208 := by decide +kernel

def out209 : List Schedule := []

theorem checked209 : fastSearch 1 13 [5, 4, 3, 2, 1, 0, 6, 7] = out209 := by decide +kernel

def out210 : List Schedule := []

theorem checked210 : fastSearch 1 12 [3, 1, 0, 2, 4, 6, 5, 7] = out210 := by decide +kernel

def out211 : List Schedule := []

theorem checked211 : fastSearch 1 11 [3, 1, 0, 6, 4, 2, 5, 7] = out211 := by decide +kernel

def out212 : List Schedule := []

theorem checked212 : fastSearch 1 11 [0, 1, 6, 3, 4, 5, 2, 7] = out212 := by decide +kernel

def out213 : List Schedule := []

theorem checked213 : fastSearch 1 11 [6, 3, 1, 0, 4, 5, 2, 7] = out213 := by decide +kernel

def out214 : List Schedule := []

theorem checked214 : fastSearch 1 11 [0, 1, 6, 3, 4, 2, 7, 5] = out214 := by decide +kernel

def out215 : List Schedule := []

theorem checked215 : fastSearch 1 11 [6, 3, 1, 0, 4, 2, 7, 5] = out215 := by decide +kernel

def out216 : List Schedule := []

theorem checked216 : fastSearch 1 11 [0, 1, 3, 6, 4, 7, 5, 2] = out216 := by decide +kernel

def out217 : List Schedule := []

theorem checked217 : fastSearch 1 11 [1, 0, 3, 6, 4, 7, 5, 2] = out217 := by decide +kernel

def out218 : List Schedule := []

theorem checked218 : fastSearch 1 11 [0, 3, 1, 6, 4, 7, 5, 2] = out218 := by decide +kernel

def out219 : List Schedule := []

theorem checked219 : fastSearch 1 11 [3, 1, 0, 6, 4, 7, 5, 2] = out219 := by decide +kernel

end MarkedDeterminantCoverage1
