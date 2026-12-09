/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction12
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction12.checked240
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out240 : List Schedule := []

theorem checked240 : fastSearch 6 11 [0, 4, 2, 5, 1, 7, 6, 3] = out240 := by decide +kernel

def out241 : List Schedule := []

theorem checked241 : fastSearch 6 11 [4, 2, 0, 5, 1, 7, 6, 3] = out241 := by decide +kernel

theorem next242 : fastNext 6 [0, 2, 4, 1, 5, 3, 6, 7] = [[[0, 2, 4], [1], [5], [3], [6], [7]], [[0, 2], [4], [1, 5], [3], [6], [7]], [[0], [2, 4], [1, 5], [3], [6], [7]], [[0, 2, 4], [1], [5], [3, 6], [7]], [[0, 2, 4], [1], [5], [3], [6, 7]], [[0], [2], [4], [1], [5], [3, 6, 7]], [[0, 2, 4], [1], [5], [3, 6, 7]], [[0, 2], [4], [1, 5], [3, 6, 7]], [[0], [2, 4], [1, 5], [3, 6, 7]], [[0, 2, 4], [1, 5], [3, 6, 7]]] := by decide +kernel

def out243 : List Schedule := []

theorem checked243 : fastSearch 6 12 [2, 0, 4, 1, 6, 5, 3, 7] = out243 := by decide +kernel

def out244 : List Schedule := []

theorem checked244 : fastSearch 6 10 [4, 2, 5, 0, 1, 3, 7, 6] = out244 := by decide +kernel

def out245 : List Schedule := []

theorem checked245 : fastSearch 6 10 [4, 2, 0, 5, 3, 1, 7, 6] = out245 := by decide +kernel

def out246 : List Schedule := []

theorem checked246 : fastSearch 6 10 [2, 4, 5, 0, 3, 1, 7, 6] = out246 := by decide +kernel

def out247 : List Schedule := []

theorem checked247 : fastSearch 6 10 [4, 2, 0, 5, 1, 7, 3, 6] = out247 := by decide +kernel

def out248 : List Schedule := []

theorem checked248 : fastSearch 6 9 [5, 4, 2, 0, 1, 7, 3, 6] = out248 := by decide +kernel

def out249 : List Schedule := []

theorem checked249 : fastSearch 6 9 [4, 2, 5, 1, 0, 7, 3, 6] = out249 := by decide +kernel

def out250 : List Schedule := []

theorem checked250 : fastSearch 6 9 [2, 5, 4, 1, 0, 7, 3, 6] = out250 := by decide +kernel

def out251 : List Schedule := []

theorem checked251 : fastSearch 6 9 [4, 2, 5, 0, 7, 1, 3, 6] = out251 := by decide +kernel

def out252 : List Schedule := []

theorem checked252 : fastSearch 6 9 [2, 5, 4, 0, 7, 1, 3, 6] = out252 := by decide +kernel

def out253 : List Schedule := []

theorem checked253 : fastSearch 6 9 [2, 4, 5, 7, 1, 0, 3, 6] = out253 := by decide +kernel

def out254 : List Schedule := []

theorem checked254 : fastSearch 6 9 [5, 4, 2, 7, 1, 0, 3, 6] = out254 := by decide +kernel

def out255 : List Schedule := []

theorem checked255 : fastSearch 6 9 [5, 4, 2, 0, 1, 7, 6, 3] = out255 := by decide +kernel

def out256 : List Schedule := []

theorem checked256 : fastSearch 6 9 [2, 4, 5, 7, 1, 0, 6, 3] = out256 := by decide +kernel

def out257 : List Schedule := []

theorem checked257 : fastSearch 6 9 [5, 4, 2, 7, 1, 0, 6, 3] = out257 := by decide +kernel

theorem next258 : fastNext 6 [2, 4, 5, 0, 1, 7, 3, 6] = [[[2, 4, 5], [0], [1], [7], [3], [6]], [[2, 4], [5], [0, 1], [7], [3], [6]], [[2], [4, 5], [0, 1], [7], [3], [6]], [[2, 4], [5], [0], [1, 7], [3], [6]], [[2], [4, 5], [0], [1, 7], [3], [6]], [[2], [4], [5], [0, 1, 7], [3], [6]], [[2, 4, 5], [0, 1, 7], [3], [6]], [[2, 4, 5], [0], [1], [7], [3, 6]], [[2], [4], [5], [0, 1, 7], [3, 6]], [[2, 4, 5], [0, 1, 7], [3, 6]]] := by decide +kernel

def out259 : List Schedule := []

theorem checked259 : fastSearch 6 10 [2, 4, 0, 5, 7, 3, 1, 6] = out259 := by decide +kernel

end MarkedDeterminantCoverage6
