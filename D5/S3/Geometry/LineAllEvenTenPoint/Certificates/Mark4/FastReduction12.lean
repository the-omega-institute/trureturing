/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction12
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction12.checked240
   digest: Kernel-checked exact fast sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out240 : List Schedule := []

theorem checked240 : fastSearch 4 11 [3, 2, 0, 5, 1, 4, 7, 6] = out240 := by decide +kernel

def out241 : List Schedule := []

theorem checked241 : fastSearch 4 11 [3, 0, 5, 2, 1, 4, 7, 6] = out241 := by decide +kernel

def out242 : List Schedule := []

theorem checked242 : fastSearch 4 11 [3, 5, 2, 0, 1, 7, 6, 4] = out242 := by decide +kernel

def out243 : List Schedule := []

theorem checked243 : fastSearch 4 11 [3, 2, 0, 5, 7, 6, 4, 1] = out243 := by decide +kernel

def out244 : List Schedule := []

theorem checked244 : fastSearch 4 11 [3, 0, 5, 2, 7, 6, 4, 1] = out244 := by decide +kernel

def out245 : List Schedule := []

theorem checked245 : fastSearch 4 11 [3, 5, 2, 0, 7, 6, 4, 1] = out245 := by decide +kernel

theorem next246 : fastNext 4 [3, 0, 2, 5, 1, 4, 6, 7] = [[[3], [0, 2, 5], [1], [4], [6], [7]], [[3], [0, 2, 5], [1, 4], [6], [7]], [[3], [0, 2, 5], [1], [4, 6], [7]], [[3], [0], [2], [5], [1, 4, 6], [7]], [[3], [0, 2, 5], [1, 4, 6], [7]], [[3], [0, 2], [5], [1], [4], [6, 7]], [[3], [0], [2, 5], [1], [4], [6, 7]], [[3], [0, 2, 5], [1], [4, 6, 7]], [[3], [0, 2], [5], [1, 4, 6, 7]], [[3], [0], [2, 5], [1, 4, 6, 7]], [[3], [0, 2, 5], [1, 4, 6, 7]]] := by decide +kernel

def out247 : List Schedule := []

theorem checked247 : fastSearch 4 12 [3, 0, 2, 1, 5, 4, 7, 6] = out247 := by decide +kernel

def out248 : List Schedule := []

theorem checked248 : fastSearch 4 10 [3, 0, 5, 2, 7, 4, 1, 6] = out248 := by decide +kernel

def out249 : List Schedule := []

theorem checked249 : fastSearch 4 10 [3, 0, 2, 7, 5, 4, 1, 6] = out249 := by decide +kernel

def out250 : List Schedule := []

theorem checked250 : fastSearch 4 10 [0, 3, 7, 5, 2, 4, 1, 6] = out250 := by decide +kernel

def out251 : List Schedule := []

theorem checked251 : fastSearch 4 10 [3, 0, 2, 5, 7, 4, 6, 1] = out251 := by decide +kernel

def out252 : List Schedule := []

theorem checked252 : fastSearch 4 10 [0, 3, 5, 2, 7, 4, 6, 1] = out252 := by decide +kernel

def out253 : List Schedule := []

theorem checked253 : fastSearch 4 10 [0, 3, 2, 7, 5, 4, 6, 1] = out253 := by decide +kernel

def out254 : List Schedule := []

theorem checked254 : fastSearch 4 10 [3, 0, 7, 5, 2, 4, 6, 1] = out254 := by decide +kernel

theorem next255 : fastNext 4 [0, 3, 2, 5, 7, 4, 1, 6] = [[[0, 3], [2, 5], [7], [4], [1], [6]], [[0, 3], [2], [5, 7], [4], [1], [6]], [[0], [3], [2, 5, 7], [4], [1], [6]], [[0, 3], [2], [5], [7], [4], [1, 6]], [[0], [3], [2, 5], [7], [4], [1, 6]], [[0], [3], [2], [5, 7], [4], [1, 6]], [[0, 3], [2, 5, 7], [4], [1, 6]]] := by decide +kernel

def out256 : List Schedule := []

theorem checked256 : fastSearch 4 11 [3, 0, 5, 2, 7, 4, 1, 6] = out256 := by decide +kernel

theorem next257 : fastNext 4 [0, 3, 2, 5, 1, 4, 7, 6] = [[[0, 3], [2, 5], [1], [4], [7], [6]], [[0], [3], [2], [5], [1, 4, 7], [6]], [[0, 3], [2, 5], [1, 4, 7], [6]]] := by decide +kernel

def out258 : List Schedule := []

theorem checked258 : fastSearch 4 11 [3, 2, 0, 5, 7, 1, 6, 4] = out258 := by decide +kernel

def out259 : List Schedule := []

theorem checked259 : fastSearch 4 11 [3, 0, 5, 2, 7, 1, 6, 4] = out259 := by decide +kernel

end MarkedDeterminantCoverage4
