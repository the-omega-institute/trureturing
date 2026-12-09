/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction12
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction12.checked240
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out240 : List Schedule := []

theorem checked240 : fastSearch 0 12 [1, 0, 4, 3, 6, 5, 2, 7] = out240 := by decide +kernel

def out241 : List Schedule := []

theorem checked241 : fastSearch 0 12 [4, 1, 0, 3, 6, 5, 2, 7] = out241 := by decide +kernel

def out242 : List Schedule := []

theorem checked242 : fastSearch 0 11 [0, 4, 3, 1, 2, 7, 5, 6] = out242 := by decide +kernel

def out243 : List Schedule := []

theorem checked243 : fastSearch 0 11 [0, 4, 1, 3, 7, 5, 2, 6] = out243 := by decide +kernel

def out244 : List Schedule := []

theorem checked244 : fastSearch 0 11 [4, 0, 1, 3, 7, 5, 2, 6] = out244 := by decide +kernel

theorem next245 : fastNext 0 [0, 4, 1, 3, 2, 5, 7, 6] = [[[0], [4], [1, 3], [2, 5], [7], [6]], [[0], [4], [1, 3], [2], [5, 7], [6]], [[0], [4], [1], [3], [2, 5, 7], [6]], [[0, 4], [1], [3], [2, 5, 7], [6]]] := by decide +kernel

def out246 : List Schedule := []

theorem checked246 : fastSearch 0 11 [0, 4, 1, 3, 5, 7, 2, 6] = out246 := by decide +kernel

def out247 : List Schedule := []

theorem checked247 : fastSearch 0 10 [0, 5, 4, 1, 3, 7, 2, 6] = out247 := by decide +kernel

def out248 : List Schedule := []

theorem checked248 : fastSearch 0 10 [0, 4, 1, 5, 7, 3, 2, 6] = out248 := by decide +kernel

def out249 : List Schedule := []

theorem checked249 : fastSearch 0 10 [0, 1, 5, 4, 7, 3, 2, 6] = out249 := by decide +kernel

def out250 : List Schedule := []

theorem checked250 : fastSearch 0 10 [5, 4, 1, 0, 7, 3, 2, 6] = out250 := by decide +kernel

def out251 : List Schedule := []

theorem checked251 : fastSearch 0 10 [0, 4, 1, 5, 3, 7, 6, 2] = out251 := by decide +kernel

def out252 : List Schedule := []

theorem checked252 : fastSearch 0 10 [0, 1, 5, 4, 3, 7, 6, 2] = out252 := by decide +kernel

def out253 : List Schedule := []

theorem checked253 : fastSearch 0 10 [5, 4, 1, 0, 3, 7, 6, 2] = out253 := by decide +kernel

def out254 : List Schedule := []

theorem checked254 : fastSearch 0 10 [0, 1, 4, 5, 7, 3, 6, 2] = out254 := by decide +kernel

def out255 : List Schedule := []

theorem checked255 : fastSearch 0 10 [4, 1, 0, 5, 7, 3, 6, 2] = out255 := by decide +kernel

def out256 : List Schedule := []

theorem checked256 : fastSearch 0 10 [1, 0, 5, 4, 7, 3, 6, 2] = out256 := by decide +kernel

def out257 : List Schedule := []

theorem checked257 : fastSearch 0 10 [0, 5, 4, 1, 7, 3, 6, 2] = out257 := by decide +kernel

def out258 : List Schedule := []

theorem checked258 : fastSearch 0 10 [5, 4, 1, 0, 7, 3, 6, 2] = out258 := by decide +kernel

theorem next259 : fastNext 0 [0, 1, 4, 5, 3, 7, 2, 6] = [[[0], [1, 4, 5], [3], [7], [2], [6]], [[0], [1, 4], [5], [3, 7], [2], [6]], [[0], [1], [4, 5], [3, 7], [2], [6]], [[0, 1, 4, 5], [3, 7], [2], [6]], [[0], [1, 4], [5], [3], [7], [2, 6]], [[0], [1], [4, 5], [3], [7], [2, 6]], [[0, 1, 4, 5], [3], [7], [2, 6]], [[0], [1], [4], [5], [3, 7], [2, 6]], [[0, 1, 4], [5], [3, 7], [2, 6]], [[0, 1], [4, 5], [3, 7], [2, 6]], [[0], [1, 4, 5], [3, 7], [2, 6]], [[0, 1, 4, 5], [3, 7], [2, 6]]] := by decide +kernel

end MarkedDeterminantCoverage0
