/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction48
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction48.checked960
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out960 : List Schedule := []

theorem checked960 : fastSearch 7 11 [0, 2, 5, 3, 6, 4, 1, 7] = out960 := by decide +kernel

def out961 : List Schedule := []

theorem checked961 : fastSearch 7 11 [5, 2, 0, 3, 6, 4, 1, 7] = out961 := by decide +kernel

def out962 : List Schedule := []

theorem checked962 : fastSearch 7 11 [5, 2, 0, 3, 1, 4, 7, 6] = out962 := by decide +kernel

def out963 : List Schedule := []

theorem checked963 : fastSearch 7 11 [5, 2, 0, 3, 1, 7, 6, 4] = out963 := by decide +kernel

def out964 : List Schedule := []

theorem checked964 : fastSearch 7 11 [2, 0, 5, 3, 7, 6, 4, 1] = out964 := by decide +kernel

def out965 : List Schedule := []

theorem checked965 : fastSearch 7 11 [0, 5, 2, 3, 7, 6, 4, 1] = out965 := by decide +kernel

def out966 : List Schedule := []

theorem checked966 : fastSearch 7 11 [5, 2, 0, 3, 7, 6, 4, 1] = out966 := by decide +kernel

theorem next967 : fastNext 7 [0, 2, 5, 3, 1, 4, 6, 7] = [[[0, 2, 5], [3], [1], [4], [6], [7]], [[0, 2], [5], [3], [1, 4], [6], [7]], [[0], [2, 5], [3], [1, 4], [6], [7]], [[0, 2], [5], [3], [1], [4, 6], [7]], [[0], [2, 5], [3], [1], [4, 6], [7]], [[0], [2], [5], [3], [1, 4, 6], [7]], [[0, 2, 5], [3], [1, 4, 6], [7]], [[0, 2, 5], [3], [1], [4], [6, 7]], [[0, 2, 5], [3], [1], [4, 6, 7]], [[0, 2], [5], [3], [1, 4, 6, 7]], [[0], [2, 5], [3], [1, 4, 6, 7]], [[0, 2, 5], [3], [1, 4, 6, 7]]] := by decide +kernel

def out968 : List Schedule := []

theorem checked968 : fastSearch 7 11 [2, 0, 3, 1, 6, 5, 4, 7] = out968 := by decide +kernel

def out969 : List Schedule := []

theorem checked969 : fastSearch 7 11 [2, 0, 1, 6, 5, 3, 4, 7] = out969 := by decide +kernel

def out970 : List Schedule := []

theorem checked970 : fastSearch 7 11 [2, 6, 5, 3, 1, 0, 4, 7] = out970 := by decide +kernel

def out971 : List Schedule := []

theorem checked971 : fastSearch 7 11 [2, 3, 1, 0, 5, 6, 7, 4] = out971 := by decide +kernel

def out972 : List Schedule := []

theorem checked972 : fastSearch 7 11 [2, 0, 5, 3, 1, 6, 7, 4] = out972 := by decide +kernel

def out973 : List Schedule := []

theorem checked973 : fastSearch 7 11 [2, 5, 3, 1, 0, 6, 7, 4] = out973 := by decide +kernel

def out974 : List Schedule := []

theorem checked974 : fastSearch 7 11 [2, 0, 1, 6, 5, 3, 7, 4] = out974 := by decide +kernel

def out975 : List Schedule := []

theorem checked975 : fastSearch 7 11 [2, 0, 6, 5, 3, 1, 7, 4] = out975 := by decide +kernel

def out976 : List Schedule := []

theorem checked976 : fastSearch 7 11 [2, 6, 5, 3, 1, 0, 7, 4] = out976 := by decide +kernel

theorem next977 : fastNext 7 [2, 0, 1, 3, 5, 6, 4, 7] = [[[2], [0, 1, 3], [5], [6], [4], [7]], [[2], [0, 1], [3, 5], [6], [4], [7]], [[2], [0], [1, 3, 5], [6], [4], [7]], [[2], [0, 1], [3], [5, 6], [4], [7]], [[2], [0], [1, 3], [5, 6], [4], [7]], [[2], [0], [1], [3, 5, 6], [4], [7]], [[2], [0, 1, 3, 5, 6], [4], [7]], [[2], [0, 1, 3], [5], [6], [4, 7]], [[2], [0], [1, 3, 5], [6], [4, 7]], [[2], [0, 1, 3, 5], [6], [4, 7]], [[2], [0], [1], [3, 5, 6], [4, 7]], [[2], [0], [1, 3, 5, 6], [4, 7]], [[2], [0, 1, 3, 5, 6], [4, 7]]] := by decide +kernel

def out978 : List Schedule := []

theorem checked978 : fastSearch 7 10 [3, 0, 5, 2, 1, 6, 4, 7] = out978 := by decide +kernel

def out979 : List Schedule := []

theorem checked979 : fastSearch 7 10 [3, 0, 2, 5, 6, 1, 4, 7] = out979 := by decide +kernel

end MarkedDeterminantCoverage7
