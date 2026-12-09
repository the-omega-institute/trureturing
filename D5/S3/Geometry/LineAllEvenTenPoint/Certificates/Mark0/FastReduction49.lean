/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction49
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction49.checked980
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out980 : List Schedule := []

theorem checked980 : fastSearch 0 9 [0, 3, 6, 1, 7, 4, 2, 5] = out980 := by decide +kernel

def out981 : List Schedule := []

theorem checked981 : fastSearch 0 9 [0, 3, 1, 7, 6, 4, 2, 5] = out981 := by decide +kernel

def out982 : List Schedule := []

theorem checked982 : fastSearch 0 9 [0, 3, 1, 7, 6, 2, 5, 4] = out982 := by decide +kernel

def out983 : List Schedule := []

theorem checked983 : fastSearch 0 9 [0, 3, 1, 6, 7, 5, 4, 2] = out983 := by decide +kernel

def out984 : List Schedule := []

theorem checked984 : fastSearch 0 9 [3, 0, 1, 6, 7, 5, 4, 2] = out984 := by decide +kernel

def out985 : List Schedule := []

theorem checked985 : fastSearch 0 9 [0, 3, 7, 6, 1, 5, 4, 2] = out985 := by decide +kernel

def out986 : List Schedule := []

theorem checked986 : fastSearch 0 9 [3, 0, 7, 6, 1, 5, 4, 2] = out986 := by decide +kernel

theorem next987 : fastNext 0 [0, 3, 1, 6, 7, 2, 4, 5] = [[[0], [3], [1, 6, 7], [2], [4], [5]], [[0, 3], [1, 6, 7], [2], [4], [5]], [[0], [3], [1, 6], [7], [2, 4], [5]], [[0], [3], [1], [6, 7], [2, 4], [5]], [[0], [3], [1, 6], [7], [2], [4, 5]], [[0], [3], [1], [6, 7], [2], [4, 5]], [[0], [3], [1], [6], [7], [2, 4, 5]], [[0, 3], [1], [6], [7], [2, 4, 5]], [[0], [3], [1, 6, 7], [2, 4, 5]], [[0, 3], [1, 6, 7], [2, 4, 5]]] := by decide +kernel

def out988 : List Schedule := []

theorem checked988 : fastSearch 0 9 [0, 6, 1, 7, 3, 2, 4, 5] = out988 := by decide +kernel

def out989 : List Schedule := []

theorem checked989 : fastSearch 0 9 [0, 6, 1, 3, 7, 4, 2, 5] = out989 := by decide +kernel

def out990 : List Schedule := []

theorem checked990 : fastSearch 0 9 [0, 1, 6, 7, 3, 4, 2, 5] = out990 := by decide +kernel

def out991 : List Schedule := []

theorem checked991 : fastSearch 0 9 [6, 1, 0, 7, 3, 4, 2, 5] = out991 := by decide +kernel

def out992 : List Schedule := []

theorem checked992 : fastSearch 0 9 [0, 6, 1, 3, 7, 2, 5, 4] = out992 := by decide +kernel

def out993 : List Schedule := []

theorem checked993 : fastSearch 0 9 [0, 1, 6, 7, 3, 2, 5, 4] = out993 := by decide +kernel

def out994 : List Schedule := []

theorem checked994 : fastSearch 0 9 [6, 1, 0, 7, 3, 2, 5, 4] = out994 := by decide +kernel

def out995 : List Schedule := []

theorem checked995 : fastSearch 0 9 [0, 1, 6, 3, 7, 5, 4, 2] = out995 := by decide +kernel

def out996 : List Schedule := []

theorem checked996 : fastSearch 0 9 [1, 0, 6, 3, 7, 5, 4, 2] = out996 := by decide +kernel

def out997 : List Schedule := []

theorem checked997 : fastSearch 0 9 [6, 1, 0, 3, 7, 5, 4, 2] = out997 := by decide +kernel

def out998 : List Schedule := []

theorem checked998 : fastSearch 0 9 [0, 6, 1, 7, 3, 5, 4, 2] = out998 := by decide +kernel

def out999 : List Schedule := []

theorem checked999 : fastSearch 0 9 [6, 1, 0, 7, 3, 5, 4, 2] = out999 := by decide +kernel

end MarkedDeterminantCoverage0
