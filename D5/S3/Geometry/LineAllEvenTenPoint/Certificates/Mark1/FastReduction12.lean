/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction12
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction12.checked240
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out240 : List Schedule := []

theorem checked240 : fastSearch 1 11 [3, 1, 0, 4, 7, 6, 2, 5] = out240 := by decide +kernel

def out241 : List Schedule := []

theorem checked241 : fastSearch 1 11 [0, 4, 3, 1, 7, 6, 2, 5] = out241 := by decide +kernel

def out242 : List Schedule := []

theorem checked242 : fastSearch 1 11 [4, 3, 1, 0, 7, 6, 2, 5] = out242 := by decide +kernel

theorem next243 : fastNext 1 [0, 1, 3, 4, 2, 6, 7, 5] = [[[0, 1, 3], [4], [2], [6], [7], [5]], [[0], [1], [3, 4], [2, 6], [7], [5]], [[0, 1, 3, 4], [2, 6], [7], [5]], [[0], [1], [3, 4], [2], [6, 7], [5]], [[0, 1, 3, 4], [2], [6, 7], [5]], [[0], [1], [3], [4], [2, 6, 7], [5]], [[0, 1], [3], [4], [2, 6, 7], [5]], [[0], [1, 3], [4], [2, 6, 7], [5]], [[0, 1, 3], [4], [2, 6, 7], [5]], [[0], [1, 3, 4], [2, 6, 7], [5]], [[0, 1, 3, 4], [2, 6, 7], [5]]] := by decide +kernel

def out244 : List Schedule := []

theorem checked244 : fastSearch 1 12 [3, 1, 0, 4, 2, 6, 7, 5] = out244 := by decide +kernel

def out245 : List Schedule := []

theorem checked245 : fastSearch 1 11 [3, 1, 0, 2, 6, 4, 7, 5] = out245 := by decide +kernel

def out246 : List Schedule := []

theorem checked246 : fastSearch 1 10 [3, 1, 0, 6, 2, 7, 4, 5] = out246 := by decide +kernel

def out247 : List Schedule := []

theorem checked247 : fastSearch 1 10 [0, 1, 6, 3, 7, 2, 4, 5] = out247 := by decide +kernel

def out248 : List Schedule := []

theorem checked248 : fastSearch 1 10 [6, 3, 1, 0, 7, 2, 4, 5] = out248 := by decide +kernel

def out249 : List Schedule := []

theorem checked249 : fastSearch 1 10 [0, 1, 6, 3, 2, 7, 5, 4] = out249 := by decide +kernel

def out250 : List Schedule := []

theorem checked250 : fastSearch 1 10 [6, 3, 1, 0, 2, 7, 5, 4] = out250 := by decide +kernel

def out251 : List Schedule := []

theorem checked251 : fastSearch 1 10 [0, 1, 3, 6, 7, 2, 5, 4] = out251 := by decide +kernel

def out252 : List Schedule := []

theorem checked252 : fastSearch 1 10 [3, 1, 0, 6, 7, 2, 5, 4] = out252 := by decide +kernel

def out253 : List Schedule := []

theorem checked253 : fastSearch 1 10 [1, 0, 6, 3, 7, 2, 5, 4] = out253 := by decide +kernel

def out254 : List Schedule := []

theorem checked254 : fastSearch 1 10 [0, 6, 3, 1, 7, 2, 5, 4] = out254 := by decide +kernel

def out255 : List Schedule := []

theorem checked255 : fastSearch 1 10 [6, 3, 1, 0, 7, 2, 5, 4] = out255 := by decide +kernel

theorem next256 : fastNext 1 [0, 1, 3, 6, 2, 7, 4, 5] = [[[0, 1, 3], [6], [2], [7], [4], [5]], [[0], [1], [3, 6], [2, 7], [4], [5]], [[0, 1, 3, 6], [2, 7], [4], [5]], [[0], [1], [3, 6], [2], [7], [4, 5]], [[0, 1, 3, 6], [2], [7], [4, 5]], [[0], [1], [3], [6], [2, 7], [4, 5]], [[0, 1, 3], [6], [2, 7], [4, 5]], [[0, 1], [3, 6], [2, 7], [4, 5]], [[0], [1, 3, 6], [2, 7], [4, 5]], [[0, 1, 3, 6], [2, 7], [4, 5]]] := by decide +kernel

def out257 : List Schedule := []

theorem checked257 : fastSearch 1 11 [3, 1, 0, 6, 2, 7, 4, 5] = out257 := by decide +kernel

theorem next258 : fastNext 1 [0, 1, 3, 2, 6, 4, 7, 5] = [[[0, 1, 3], [2], [6], [4], [7], [5]], [[0], [1], [3], [2, 6], [4, 7], [5]], [[0, 1, 3], [2, 6], [4, 7], [5]]] := by decide +kernel

def out259 : List Schedule := []

theorem checked259 : fastSearch 1 12 [3, 1, 0, 2, 6, 4, 7, 5] = out259 := by decide +kernel

end MarkedDeterminantCoverage1
