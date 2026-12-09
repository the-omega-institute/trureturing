/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction47
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction47.checked940
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out940 : List Schedule := []

theorem checked940 : fastSearch 0 12 [1, 0, 3, 6, 4, 2, 5, 7] = out940 := by decide +kernel

def out941 : List Schedule := []

theorem checked941 : fastSearch 0 12 [3, 1, 0, 6, 4, 2, 5, 7] = out941 := by decide +kernel

def out942 : List Schedule := []

theorem checked942 : fastSearch 0 11 [3, 0, 4, 2, 1, 6, 7, 5] = out942 := by decide +kernel

def out943 : List Schedule := []

theorem checked943 : fastSearch 0 11 [3, 0, 1, 6, 4, 2, 7, 5] = out943 := by decide +kernel

def out944 : List Schedule := []

theorem checked944 : fastSearch 0 11 [3, 0, 6, 4, 2, 1, 7, 5] = out944 := by decide +kernel

def out945 : List Schedule := []

theorem checked945 : fastSearch 0 11 [0, 3, 1, 4, 2, 7, 6, 5] = out945 := by decide +kernel

def out946 : List Schedule := []

theorem checked946 : fastSearch 0 11 [0, 3, 1, 2, 7, 6, 4, 5] = out946 := by decide +kernel

def out947 : List Schedule := []

theorem checked947 : fastSearch 0 11 [3, 0, 1, 2, 7, 6, 4, 5] = out947 := by decide +kernel

def out948 : List Schedule := []

theorem checked948 : fastSearch 0 11 [3, 0, 1, 7, 6, 4, 2, 5] = out948 := by decide +kernel

def out949 : List Schedule := []

theorem checked949 : fastSearch 0 11 [0, 3, 7, 6, 4, 2, 1, 5] = out949 := by decide +kernel

def out950 : List Schedule := []

theorem checked950 : fastSearch 0 11 [3, 0, 7, 6, 4, 2, 1, 5] = out950 := by decide +kernel

theorem next951 : fastNext 0 [0, 3, 1, 2, 4, 6, 7, 5] = [[[0], [3], [1, 2, 4], [6], [7], [5]], [[0, 3], [1, 2, 4], [6], [7], [5]], [[0], [3], [1, 2], [4, 6], [7], [5]], [[0], [3], [1], [2, 4, 6], [7], [5]], [[0, 3], [1], [2, 4, 6], [7], [5]], [[0, 3], [1, 2, 4, 6], [7], [5]], [[0], [3], [1, 2], [4], [6, 7], [5]], [[0], [3], [1], [2, 4], [6, 7], [5]], [[0], [3], [1], [2], [4, 6, 7], [5]], [[0, 3], [1], [2], [4, 6, 7], [5]], [[0, 3], [1], [2, 4, 6, 7], [5]], [[0], [3], [1, 2, 4, 6, 7], [5]], [[0, 3], [1, 2, 4, 6, 7], [5]]] := by decide +kernel

def out952 : List Schedule := []

theorem checked952 : fastSearch 0 10 [0, 4, 1, 6, 3, 2, 7, 5] = out952 := by decide +kernel

def out953 : List Schedule := []

theorem checked953 : fastSearch 0 10 [0, 4, 1, 3, 6, 7, 2, 5] = out953 := by decide +kernel

def out954 : List Schedule := []

theorem checked954 : fastSearch 0 10 [0, 1, 4, 6, 3, 7, 2, 5] = out954 := by decide +kernel

def out955 : List Schedule := []

theorem checked955 : fastSearch 0 10 [4, 1, 0, 6, 3, 7, 2, 5] = out955 := by decide +kernel

theorem next956 : fastNext 0 [0, 1, 4, 3, 6, 2, 7, 5] = [[[0], [1, 4], [3, 6], [2], [7], [5]], [[0], [1, 4], [3], [6], [2, 7], [5]], [[0], [1], [4], [3, 6], [2, 7], [5]], [[0, 1, 4], [3, 6], [2, 7], [5]]] := by decide +kernel

def out957 : List Schedule := []

theorem checked957 : fastSearch 0 11 [4, 3, 1, 0, 6, 2, 7, 5] = out957 := by decide +kernel

def out958 : List Schedule := []

theorem checked958 : fastSearch 0 11 [0, 1, 4, 3, 2, 7, 6, 5] = out958 := by decide +kernel

def out959 : List Schedule := []

theorem checked959 : fastSearch 0 11 [4, 3, 1, 0, 2, 7, 6, 5] = out959 := by decide +kernel

end MarkedDeterminantCoverage0
