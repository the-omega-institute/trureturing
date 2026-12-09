/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction49
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction49.checked980
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out980 : List Schedule := []

theorem checked980 : fastSearch 7 10 [0, 3, 5, 2, 6, 1, 4, 7] = out980 := by decide +kernel

def out981 : List Schedule := []

theorem checked981 : fastSearch 7 10 [3, 0, 5, 2, 6, 1, 7, 4] = out981 := by decide +kernel

theorem next982 : fastNext 7 [0, 3, 2, 5, 1, 6, 4, 7] = [[[0, 3], [2, 5], [1], [6], [4], [7]], [[0, 3], [2], [5], [1, 6], [4], [7]], [[0], [3], [2, 5], [1, 6], [4], [7]], [[0, 3], [2, 5], [1, 6], [4, 7]]] := by decide +kernel

def out983 : List Schedule := []

theorem checked983 : fastSearch 7 11 [0, 3, 2, 1, 6, 5, 4, 7] = out983 := by decide +kernel

def out984 : List Schedule := []

theorem checked984 : fastSearch 7 11 [0, 2, 3, 6, 5, 1, 4, 7] = out984 := by decide +kernel

def out985 : List Schedule := []

theorem checked985 : fastSearch 7 11 [3, 2, 0, 6, 5, 1, 4, 7] = out985 := by decide +kernel

def out986 : List Schedule := []

theorem checked986 : fastSearch 7 11 [3, 2, 0, 1, 5, 6, 7, 4] = out986 := by decide +kernel

def out987 : List Schedule := []

theorem checked987 : fastSearch 7 11 [0, 2, 3, 6, 5, 1, 7, 4] = out987 := by decide +kernel

def out988 : List Schedule := []

theorem checked988 : fastSearch 7 11 [3, 2, 0, 6, 5, 1, 7, 4] = out988 := by decide +kernel

theorem next989 : fastNext 7 [0, 2, 3, 1, 5, 6, 4, 7] = [[[0, 2, 3], [1], [5], [6], [4], [7]], [[0, 2], [3], [1, 5], [6], [4], [7]], [[0], [2, 3], [1, 5], [6], [4], [7]], [[0, 2], [3], [1], [5, 6], [4], [7]], [[0], [2, 3], [1], [5, 6], [4], [7]], [[0], [2], [3], [1, 5, 6], [4], [7]], [[0, 2, 3], [1, 5, 6], [4], [7]], [[0, 2, 3], [1], [5], [6], [4, 7]], [[0], [2], [3], [1, 5, 6], [4, 7]], [[0, 2, 3], [1, 5, 6], [4, 7]]] := by decide +kernel

def out990 : List Schedule := []

theorem checked990 : fastSearch 7 10 [2, 5, 1, 0, 6, 3, 4, 7] = out990 := by decide +kernel

def out991 : List Schedule := []

theorem checked991 : fastSearch 7 10 [2, 0, 6, 5, 1, 3, 4, 7] = out991 := by decide +kernel

def out992 : List Schedule := []

theorem checked992 : fastSearch 7 10 [2, 0, 5, 1, 6, 4, 3, 7] = out992 := by decide +kernel

def out993 : List Schedule := []

theorem checked993 : fastSearch 7 10 [2, 0, 1, 6, 5, 4, 3, 7] = out993 := by decide +kernel

def out994 : List Schedule := []

theorem checked994 : fastSearch 7 10 [2, 5, 1, 0, 6, 3, 7, 4] = out994 := by decide +kernel

def out995 : List Schedule := []

theorem checked995 : fastSearch 7 10 [2, 0, 6, 5, 1, 3, 7, 4] = out995 := by decide +kernel

def out996 : List Schedule := []

theorem checked996 : fastSearch 7 10 [2, 6, 5, 1, 0, 3, 7, 4] = out996 := by decide +kernel

def out997 : List Schedule := []

theorem checked997 : fastSearch 7 10 [2, 5, 1, 0, 6, 7, 4, 3] = out997 := by decide +kernel

def out998 : List Schedule := []

theorem checked998 : fastSearch 7 10 [2, 0, 6, 5, 1, 7, 4, 3] = out998 := by decide +kernel

def out999 : List Schedule := []

theorem checked999 : fastSearch 7 10 [2, 6, 5, 1, 0, 7, 4, 3] = out999 := by decide +kernel

end MarkedDeterminantCoverage7
