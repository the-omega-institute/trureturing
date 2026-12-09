/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction49
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction49.checked980
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out980 : List Schedule := []

theorem checked980 : fastSearch 3 10 [2, 1, 7, 3, 0, 5, 6, 4] = out980 := by decide +kernel

theorem next981 : fastNext 3 [1, 2, 0, 3, 7, 5, 4, 6] = [[[1], [2], [0, 3, 7], [5], [4], [6]], [[1, 2], [0], [3], [7], [5], [4, 6]], [[1, 2], [0, 3, 7], [5], [4, 6]]] := by decide +kernel

def out982 : List Schedule := []

theorem checked982 : fastSearch 3 11 [1, 7, 5, 3, 2, 0, 4, 6] = out982 := by decide +kernel

def out983 : List Schedule := [[[[1, 2], [0, 3, 5, 7], [6], [4]], [[2], [1, 7], [5], [3], [0, 6], [4]], [[2], [7], [1, 5], [3], [6], [0, 4]], [[2], [7], [5], [1, 3, 6], [4], [0]], [[2, 7], [5], [6], [3], [1, 4], [0]], [[7], [2, 5, 6], [3], [4], [1], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]]]

theorem checked983 : fastSearch 3 11 [1, 2, 0, 3, 5, 7, 6, 4] = out983 := by decide +kernel

def out984 : List Schedule := []

theorem checked984 : fastSearch 3 11 [1, 5, 3, 2, 0, 7, 6, 4] = out984 := by decide +kernel

def out985 : List Schedule := []

theorem checked985 : fastSearch 3 11 [1, 0, 2, 3, 7, 5, 6, 4] = out985 := by decide +kernel

def out986 : List Schedule := []

theorem checked986 : fastSearch 3 11 [1, 3, 2, 0, 7, 5, 6, 4] = out986 := by decide +kernel

def out987 : List Schedule := []

theorem checked987 : fastSearch 3 11 [1, 2, 0, 7, 5, 3, 6, 4] = out987 := by decide +kernel

def out988 : List Schedule := []

theorem checked988 : fastSearch 3 11 [1, 0, 7, 5, 3, 2, 6, 4] = out988 := by decide +kernel

theorem next989 : fastNext 3 [1, 0, 2, 3, 5, 7, 4, 6] = [[[1], [0], [2, 3, 5], [7], [4], [6]], [[1], [0, 2], [3], [5, 7], [4], [6]], [[1], [0, 2, 3, 5, 7], [4], [6]], [[1], [0, 2], [3], [5], [7], [4, 6]], [[1], [0, 2, 3, 5], [7], [4, 6]], [[1], [0], [2], [3], [5, 7], [4, 6]], [[1], [0, 2, 3], [5, 7], [4, 6]], [[1], [0, 2], [3, 5, 7], [4, 6]], [[1], [0], [2, 3, 5, 7], [4, 6]], [[1], [0, 2, 3, 5, 7], [4, 6]]] := by decide +kernel

def out990 : List Schedule := []

theorem checked990 : fastSearch 3 10 [5, 2, 0, 3, 1, 7, 4, 6] = out990 := by decide +kernel

def out991 : List Schedule := []

theorem checked991 : fastSearch 3 9 [2, 5, 0, 3, 7, 4, 1, 6] = out991 := by decide +kernel

def out992 : List Schedule := []

theorem checked992 : fastSearch 3 9 [2, 0, 5, 3, 7, 6, 4, 1] = out992 := by decide +kernel

def out993 : List Schedule := [[[[2], [0, 5, 7], [3], [6], [4], [1]], [[2], [7], [5], [0, 3, 6], [4], [1]], [[2, 7], [5, 6], [3], [0], [4], [1]], [[7], [2, 6], [5], [3], [0, 4], [1]], [[7], [6], [2, 5], [3], [4], [0, 1]], [[7], [6], [5], [2, 3, 4], [1], [0]]]]

theorem checked993 : fastSearch 3 9 [2, 0, 5, 7, 3, 6, 4, 1] = out993 := by decide +kernel

theorem next994 : fastNext 3 [2, 0, 5, 3, 7, 1, 4, 6] = [[[2], [0, 5], [3], [7], [1, 4], [6]], [[2], [0, 5], [3], [7], [1], [4, 6]], [[2], [0], [5], [3], [7], [1, 4, 6]], [[2], [0], [5], [3, 7], [1, 4, 6]]] := by decide +kernel

def out995 : List Schedule := []

theorem checked995 : fastSearch 3 9 [0, 5, 7, 3, 2, 1, 4, 6] = out995 := by decide +kernel

def out996 : List Schedule := []

theorem checked996 : fastSearch 3 9 [5, 0, 2, 3, 7, 4, 1, 6] = out996 := by decide +kernel

def out997 : List Schedule := []

theorem checked997 : fastSearch 3 9 [5, 0, 7, 3, 2, 4, 1, 6] = out997 := by decide +kernel

def out998 : List Schedule := []

theorem checked998 : fastSearch 3 9 [5, 0, 2, 3, 7, 1, 6, 4] = out998 := by decide +kernel

def out999 : List Schedule := []

theorem checked999 : fastSearch 3 9 [5, 0, 7, 3, 2, 1, 6, 4] = out999 := by decide +kernel

end MarkedDeterminantCoverage3
