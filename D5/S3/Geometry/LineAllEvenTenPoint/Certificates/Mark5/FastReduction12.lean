/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction12
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction12.checked240
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out240 : List Schedule := []

theorem checked240 : fastSearch 5 10 [4, 2, 0, 7, 1, 5, 6, 3] = out240 := by decide +kernel

theorem next241 : fastNext 5 [0, 2, 4, 1, 7, 5, 3, 6] = [[[0, 2, 4], [1], [7], [5], [3], [6]], [[0, 2], [4], [1, 7], [5], [3], [6]], [[0], [2, 4], [1, 7], [5], [3], [6]], [[0, 2], [4], [1], [7], [5], [3, 6]], [[0], [2, 4], [1], [7], [5], [3, 6]], [[0], [2], [4], [1, 7], [5], [3, 6]], [[0, 2, 4], [1, 7], [5], [3, 6]]] := by decide +kernel

def out242 : List Schedule := []

theorem checked242 : fastSearch 5 11 [4, 2, 0, 1, 7, 5, 3, 6] = out242 := by decide +kernel

def out243 : List Schedule := []

theorem checked243 : fastSearch 5 11 [2, 0, 4, 7, 5, 3, 1, 6] = out243 := by decide +kernel

def out244 : List Schedule := []

theorem checked244 : fastSearch 5 11 [0, 4, 2, 7, 5, 3, 1, 6] = out244 := by decide +kernel

def out245 : List Schedule := []

theorem checked245 : fastSearch 5 11 [4, 2, 0, 7, 5, 3, 1, 6] = out245 := by decide +kernel

theorem next246 : fastNext 5 [0, 2, 4, 1, 3, 5, 7, 6] = [[[0, 2, 4], [1], [3], [5], [7], [6]], [[0, 2], [4], [1, 3], [5], [7], [6]], [[0], [2, 4], [1, 3], [5], [7], [6]], [[0, 2, 4], [1], [3, 5], [7], [6]], [[0, 2, 4], [1, 3, 5], [7], [6]], [[0, 2, 4], [1], [3], [5, 7], [6]], [[0], [2], [4], [1], [3, 5, 7], [6]], [[0, 2, 4], [1], [3, 5, 7], [6]], [[0, 2], [4], [1, 3, 5, 7], [6]], [[0], [2, 4], [1, 3, 5, 7], [6]], [[0, 2, 4], [1, 3, 5, 7], [6]]] := by decide +kernel

def out247 : List Schedule := []

theorem checked247 : fastSearch 5 10 [4, 2, 1, 0, 5, 7, 3, 6] = out247 := by decide +kernel

def out248 : List Schedule := []

theorem checked248 : fastSearch 5 10 [2, 4, 0, 7, 5, 1, 3, 6] = out248 := by decide +kernel

def out249 : List Schedule := []

theorem checked249 : fastSearch 5 10 [4, 2, 7, 5, 1, 0, 3, 6] = out249 := by decide +kernel

def out250 : List Schedule := []

theorem checked250 : fastSearch 5 10 [4, 2, 0, 1, 5, 7, 6, 3] = out250 := by decide +kernel

def out251 : List Schedule := []

theorem checked251 : fastSearch 5 10 [2, 4, 1, 0, 5, 7, 6, 3] = out251 := by decide +kernel

def out252 : List Schedule := []

theorem checked252 : fastSearch 5 10 [4, 2, 5, 1, 0, 7, 6, 3] = out252 := by decide +kernel

def out253 : List Schedule := []

theorem checked253 : fastSearch 5 10 [4, 2, 1, 0, 7, 5, 6, 3] = out253 := by decide +kernel

def out254 : List Schedule := []

theorem checked254 : fastSearch 5 10 [4, 2, 0, 7, 5, 1, 6, 3] = out254 := by decide +kernel

def out255 : List Schedule := []

theorem checked255 : fastSearch 5 10 [2, 4, 7, 5, 1, 0, 6, 3] = out255 := by decide +kernel

def out256 : List Schedule := []

theorem checked256 : fastSearch 5 10 [4, 2, 7, 5, 1, 0, 6, 3] = out256 := by decide +kernel

theorem next257 : fastNext 5 [2, 4, 0, 1, 5, 7, 3, 6] = [[[2, 4], [0, 1], [5], [7], [3], [6]], [[2], [4], [0], [1, 5, 7], [3], [6]], [[2, 4], [0, 1, 5, 7], [3], [6]], [[2, 4], [0], [1], [5], [7], [3, 6]], [[2], [4], [0, 1], [5], [7], [3, 6]], [[2, 4], [0, 1, 5], [7], [3, 6]], [[2, 4], [0, 1], [5, 7], [3, 6]], [[2, 4], [0], [1, 5, 7], [3, 6]], [[2], [4], [0, 1, 5, 7], [3, 6]], [[2, 4], [0, 1, 5, 7], [3, 6]]] := by decide +kernel

theorem next258 : fastNext 5 [2, 0, 4, 1, 5, 3, 7, 6] = [[[2], [0, 4], [1], [5], [3, 7], [6]]] := by decide +kernel

def out259 : List Schedule := []

theorem checked259 : fastSearch 5 10 [4, 2, 1, 0, 7, 3, 6, 5] = out259 := by decide +kernel

end MarkedDeterminantCoverage5
