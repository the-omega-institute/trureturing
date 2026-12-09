/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction48
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction48.checked960
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out960 : List Schedule := []

theorem checked960 : fastSearch 0 11 [0, 1, 3, 4, 7, 6, 2, 5] = out960 := by decide +kernel

def out961 : List Schedule := []

theorem checked961 : fastSearch 0 11 [1, 0, 3, 4, 7, 6, 2, 5] = out961 := by decide +kernel

def out962 : List Schedule := []

theorem checked962 : fastSearch 0 11 [3, 1, 0, 4, 7, 6, 2, 5] = out962 := by decide +kernel

def out963 : List Schedule := []

theorem checked963 : fastSearch 0 11 [0, 4, 3, 1, 7, 6, 2, 5] = out963 := by decide +kernel

def out964 : List Schedule := []

theorem checked964 : fastSearch 0 11 [4, 3, 1, 0, 7, 6, 2, 5] = out964 := by decide +kernel

theorem next965 : fastNext 0 [0, 1, 3, 4, 2, 6, 7, 5] = [[[0], [1, 3, 4], [2], [6], [7], [5]], [[0], [1, 3], [4], [2, 6], [7], [5]], [[0], [1], [3, 4], [2, 6], [7], [5]], [[0, 1, 3, 4], [2, 6], [7], [5]], [[0], [1, 3], [4], [2], [6, 7], [5]], [[0], [1], [3, 4], [2], [6, 7], [5]], [[0, 1, 3, 4], [2], [6, 7], [5]], [[0], [1], [3], [4], [2, 6, 7], [5]], [[0, 1], [3], [4], [2, 6, 7], [5]], [[0, 1, 3], [4], [2, 6, 7], [5]], [[0], [1, 3, 4], [2, 6, 7], [5]], [[0, 1, 3, 4], [2, 6, 7], [5]]] := by decide +kernel

def out966 : List Schedule := []

theorem checked966 : fastSearch 0 12 [3, 1, 0, 4, 2, 6, 7, 5] = out966 := by decide +kernel

def out967 : List Schedule := []

theorem checked967 : fastSearch 0 10 [0, 3, 6, 2, 1, 7, 4, 5] = out967 := by decide +kernel

def out968 : List Schedule := []

theorem checked968 : fastSearch 0 10 [3, 0, 6, 2, 1, 7, 4, 5] = out968 := by decide +kernel

def out969 : List Schedule := []

theorem checked969 : fastSearch 0 10 [0, 3, 1, 7, 6, 2, 4, 5] = out969 := by decide +kernel

def out970 : List Schedule := []

theorem checked970 : fastSearch 0 10 [3, 0, 1, 7, 6, 2, 4, 5] = out970 := by decide +kernel

def out971 : List Schedule := []

theorem checked971 : fastSearch 0 10 [3, 0, 7, 6, 2, 1, 4, 5] = out971 := by decide +kernel

def out972 : List Schedule := []

theorem checked972 : fastSearch 0 10 [0, 3, 1, 6, 2, 7, 5, 4] = out972 := by decide +kernel

def out973 : List Schedule := []

theorem checked973 : fastSearch 0 10 [0, 3, 1, 2, 7, 6, 5, 4] = out973 := by decide +kernel

def out974 : List Schedule := []

theorem checked974 : fastSearch 0 10 [3, 0, 2, 1, 7, 6, 5, 4] = out974 := by decide +kernel

def out975 : List Schedule := []

theorem checked975 : fastSearch 0 10 [3, 0, 7, 6, 2, 1, 5, 4] = out975 := by decide +kernel

theorem next976 : fastNext 0 [0, 3, 1, 2, 6, 7, 4, 5] = [[[0], [3], [1, 2, 6], [7], [4], [5]], [[0, 3], [1, 2, 6], [7], [4], [5]], [[0], [3], [1, 2], [6, 7], [4], [5]], [[0], [3], [1], [2, 6, 7], [4], [5]], [[0, 3], [1], [2, 6, 7], [4], [5]], [[0, 3], [1, 2, 6, 7], [4], [5]], [[0], [3], [1, 2], [6], [7], [4, 5]], [[0], [3], [1], [2, 6], [7], [4, 5]], [[0], [3], [1], [2], [6, 7], [4, 5]], [[0, 3], [1, 2], [6, 7], [4, 5]], [[0, 3], [1, 2, 6, 7], [4, 5]]] := by decide +kernel

def out977 : List Schedule := []

theorem checked977 : fastSearch 0 10 [0, 6, 3, 1, 2, 7, 4, 5] = out977 := by decide +kernel

def out978 : List Schedule := []

theorem checked978 : fastSearch 0 9 [0, 3, 7, 6, 1, 2, 4, 5] = out978 := by decide +kernel

def out979 : List Schedule := []

theorem checked979 : fastSearch 0 9 [3, 0, 7, 6, 1, 2, 4, 5] = out979 := by decide +kernel

end MarkedDeterminantCoverage0
