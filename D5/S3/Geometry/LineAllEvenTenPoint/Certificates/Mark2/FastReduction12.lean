/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction12
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction12.checked240
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out240 : List Schedule := []

theorem checked240 : fastSearch 2 10 [4, 0, 2, 1, 6, 7, 3, 5] = out240 := by decide +kernel

def out241 : List Schedule := []

theorem checked241 : fastSearch 2 10 [0, 4, 2, 6, 1, 7, 3, 5] = out241 := by decide +kernel

theorem next242 : fastNext 2 [0, 4, 2, 1, 6, 3, 7, 5] = [[[0, 4], [2], [1, 6], [3], [7], [5]], [[0, 4], [2], [1], [6], [3, 7], [5]], [[0], [4], [2], [1, 6], [3, 7], [5]]] := by decide +kernel

def out243 : List Schedule := []

theorem checked243 : fastSearch 2 11 [4, 0, 2, 6, 3, 1, 7, 5] = out243 := by decide +kernel

theorem next244 : fastNext 2 [0, 4, 2, 1, 3, 6, 5, 7] = [[[0, 4], [2], [1, 3], [6], [5], [7]], [[0, 4], [2], [1], [3, 6], [5], [7]], [[0], [4], [2], [1, 3, 6], [5], [7]], [[0, 4], [2], [1], [3], [6], [5, 7]], [[0], [4], [2], [1, 3], [6], [5, 7]], [[0], [4], [2], [1], [3, 6], [5, 7]], [[0, 4], [2], [1, 3, 6], [5, 7]]] := by decide +kernel

def out245 : List Schedule := []

theorem checked245 : fastSearch 2 10 [4, 1, 2, 6, 0, 3, 5, 7] = out245 := by decide +kernel

def out246 : List Schedule := []

theorem checked246 : fastSearch 2 10 [4, 1, 2, 0, 6, 5, 3, 7] = out246 := by decide +kernel

def out247 : List Schedule := []

theorem checked247 : fastSearch 2 10 [1, 4, 2, 6, 0, 5, 3, 7] = out247 := by decide +kernel

def out248 : List Schedule := []

theorem checked248 : fastSearch 2 10 [4, 1, 2, 0, 6, 3, 7, 5] = out248 := by decide +kernel

def out249 : List Schedule := [[[[1], [4], [2, 6], [0, 3, 7], [5]], [[1, 4, 6], [2, 7], [3], [0], [5]], [[6], [4], [1, 7], [2], [3], [0, 5]], [[6], [4, 7], [1, 2, 3, 5], [0]], [[6, 7], [4, 5], [3], [2], [1], [0]]]]

theorem checked249 : fastSearch 2 10 [1, 4, 2, 6, 0, 3, 7, 5] = out249 := by decide +kernel

def out250 : List Schedule := []

theorem checked250 : fastSearch 2 10 [1, 4, 2, 0, 6, 7, 5, 3] = out250 := by decide +kernel

def out251 : List Schedule := []

theorem checked251 : fastSearch 2 10 [4, 1, 2, 6, 0, 7, 5, 3] = out251 := by decide +kernel

theorem next252 : fastNext 2 [1, 4, 2, 0, 6, 3, 5, 7] = [[[1, 4], [2], [0, 6], [3], [5], [7]], [[1, 4], [2], [0], [6], [3, 5], [7]], [[1], [4], [2], [0, 6], [3, 5], [7]], [[1, 4], [2], [0], [6], [3], [5, 7]], [[1], [4], [2], [0, 6], [3], [5, 7]], [[1], [4], [2], [0], [6], [3, 5, 7]], [[1, 4], [2], [0, 6], [3, 5, 7]]] := by decide +kernel

def out253 : List Schedule := []

theorem checked253 : fastSearch 2 11 [1, 0, 2, 6, 4, 5, 3, 7] = out253 := by decide +kernel

def out254 : List Schedule := []

theorem checked254 : fastSearch 2 11 [1, 6, 4, 2, 0, 5, 3, 7] = out254 := by decide +kernel

def out255 : List Schedule := []

theorem checked255 : fastSearch 2 11 [1, 0, 2, 6, 4, 3, 7, 5] = out255 := by decide +kernel

def out256 : List Schedule := []

theorem checked256 : fastSearch 2 11 [1, 6, 4, 2, 0, 3, 7, 5] = out256 := by decide +kernel

def out257 : List Schedule := []

theorem checked257 : fastSearch 2 11 [1, 0, 2, 4, 6, 7, 5, 3] = out257 := by decide +kernel

def out258 : List Schedule := []

theorem checked258 : fastSearch 2 11 [1, 2, 0, 4, 6, 7, 5, 3] = out258 := by decide +kernel

def out259 : List Schedule := []

theorem checked259 : fastSearch 2 11 [1, 0, 4, 2, 6, 7, 5, 3] = out259 := by decide +kernel

end MarkedDeterminantCoverage2
