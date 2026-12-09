/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction12
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction12.checked240
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out240 : List Schedule := []

theorem checked240 : fastSearch 7 11 [3, 2, 0, 5, 1, 7, 6, 4] = out240 := by decide +kernel

theorem next241 : fastNext 7 [3, 0, 2, 1, 5, 4, 6, 7] = [[[3], [0, 2], [1, 5], [4], [6], [7]], [[3], [0, 2], [1], [5], [4, 6], [7]], [[3], [0], [2], [1, 5], [4, 6], [7]], [[3], [0, 2], [1, 5], [4, 6, 7]]] := by decide +kernel

def out242 : List Schedule := []

theorem checked242 : fastSearch 7 11 [3, 0, 5, 2, 4, 1, 6, 7] = out242 := by decide +kernel

def out243 : List Schedule := []

theorem checked243 : fastSearch 7 11 [3, 0, 2, 5, 4, 6, 1, 7] = out243 := by decide +kernel

def out244 : List Schedule := []

theorem checked244 : fastSearch 7 11 [0, 3, 5, 2, 4, 6, 1, 7] = out244 := by decide +kernel

def out245 : List Schedule := []

theorem checked245 : fastSearch 7 11 [3, 0, 5, 2, 4, 7, 6, 1] = out245 := by decide +kernel

theorem next246 : fastNext 7 [0, 3, 2, 5, 4, 1, 6, 7] = [[[0, 3], [2, 5], [4], [1], [6], [7]], [[0, 3], [2], [5], [4], [1, 6], [7]], [[0], [3], [2, 5], [4], [1, 6], [7]], [[0, 3], [2, 5], [4], [1, 6, 7]]] := by decide +kernel

def out247 : List Schedule := []

theorem checked247 : fastSearch 7 11 [3, 2, 0, 1, 6, 4, 5, 7] = out247 := by decide +kernel

def out248 : List Schedule := []

theorem checked248 : fastSearch 7 11 [3, 0, 2, 6, 4, 1, 5, 7] = out248 := by decide +kernel

def out249 : List Schedule := []

theorem checked249 : fastSearch 7 11 [3, 0, 2, 6, 4, 1, 7, 5] = out249 := by decide +kernel

theorem next250 : fastNext 7 [3, 0, 2, 1, 4, 6, 5, 7] = [[[3], [0, 2], [1, 4], [6], [5], [7]], [[3], [0, 2], [1], [4, 6], [5], [7]], [[3], [0], [2], [1, 4, 6], [5], [7]], [[3], [0], [2], [1, 4, 6], [5, 7]]] := by decide +kernel

def out251 : List Schedule := []

theorem checked251 : fastSearch 7 11 [3, 0, 2, 4, 6, 1, 5, 7] = out251 := by decide +kernel

def out252 : List Schedule := []

theorem checked252 : fastSearch 7 10 [4, 3, 0, 2, 6, 1, 5, 7] = out252 := by decide +kernel

def out253 : List Schedule := []

theorem checked253 : fastSearch 7 10 [3, 0, 4, 6, 2, 1, 5, 7] = out253 := by decide +kernel

def out254 : List Schedule := []

theorem checked254 : fastSearch 7 10 [0, 4, 3, 6, 2, 1, 5, 7] = out254 := by decide +kernel

def out255 : List Schedule := []

theorem checked255 : fastSearch 7 10 [3, 0, 4, 2, 6, 5, 1, 7] = out255 := by decide +kernel

def out256 : List Schedule := []

theorem checked256 : fastSearch 7 10 [0, 4, 3, 2, 6, 5, 1, 7] = out256 := by decide +kernel

def out257 : List Schedule := []

theorem checked257 : fastSearch 7 10 [0, 3, 4, 6, 2, 5, 1, 7] = out257 := by decide +kernel

def out258 : List Schedule := []

theorem checked258 : fastSearch 7 10 [4, 3, 0, 6, 2, 5, 1, 7] = out258 := by decide +kernel

def out259 : List Schedule := []

theorem checked259 : fastSearch 7 10 [4, 3, 0, 2, 6, 1, 7, 5] = out259 := by decide +kernel

end MarkedDeterminantCoverage7
