/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction47
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction47.checked940
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out940 : List Schedule := []

theorem checked940 : fastSearch 7 9 [5, 2, 1, 0, 6, 7, 4, 3] = out940 := by decide +kernel

def out941 : List Schedule := []

theorem checked941 : fastSearch 7 9 [5, 2, 0, 6, 1, 7, 4, 3] = out941 := by decide +kernel

def out942 : List Schedule := []

theorem checked942 : fastSearch 7 9 [2, 5, 6, 1, 0, 7, 4, 3] = out942 := by decide +kernel

def out943 : List Schedule := []

theorem checked943 : fastSearch 7 9 [5, 2, 6, 1, 0, 7, 4, 3] = out943 := by decide +kernel

theorem next944 : fastNext 7 [2, 5, 0, 1, 6, 3, 4, 7] = [[[2, 5], [0, 1], [6], [3], [4], [7]], [[2, 5], [0], [1, 6], [3], [4], [7]], [[2], [5], [0, 1, 6], [3], [4], [7]], [[2, 5], [0], [1], [6], [3, 4], [7]], [[2], [5], [0, 1], [6], [3, 4], [7]], [[2], [5], [0], [1, 6], [3, 4], [7]], [[2, 5], [0, 1, 6], [3, 4], [7]], [[2], [5], [0, 1, 6], [3], [4, 7]], [[2, 5], [0, 1], [6], [3, 4, 7]], [[2, 5], [0], [1, 6], [3, 4, 7]], [[2], [5], [0, 1, 6], [3, 4, 7]], [[2, 5], [0, 1, 6], [3, 4, 7]]] := by decide +kernel

def out945 : List Schedule := []

theorem checked945 : fastSearch 7 10 [2, 0, 5, 6, 3, 1, 4, 7] = out945 := by decide +kernel

def out946 : List Schedule := []

theorem checked946 : fastSearch 7 10 [2, 0, 5, 6, 3, 1, 7, 4] = out946 := by decide +kernel

theorem next947 : fastNext 7 [2, 0, 5, 1, 3, 6, 4, 7] = [[[2], [0, 5], [1, 3], [6], [4], [7]], [[2], [0, 5], [1], [3, 6], [4], [7]], [[2], [0], [5], [1, 3, 6], [4], [7]], [[2], [0], [5], [1, 3, 6], [4, 7]]] := by decide +kernel

def out948 : List Schedule := []

theorem checked948 : fastSearch 7 11 [2, 0, 1, 5, 6, 4, 3, 7] = out948 := by decide +kernel

def out949 : List Schedule := []

theorem checked949 : fastSearch 7 11 [2, 5, 1, 0, 6, 4, 3, 7] = out949 := by decide +kernel

def out950 : List Schedule := []

theorem checked950 : fastSearch 7 11 [2, 5, 1, 0, 3, 4, 7, 6] = out950 := by decide +kernel

def out951 : List Schedule := []

theorem checked951 : fastSearch 7 11 [2, 5, 1, 0, 3, 7, 6, 4] = out951 := by decide +kernel

def out952 : List Schedule := []

theorem checked952 : fastSearch 7 11 [2, 0, 5, 1, 7, 6, 4, 3] = out952 := by decide +kernel

def out953 : List Schedule := []

theorem checked953 : fastSearch 7 11 [2, 5, 1, 0, 7, 6, 4, 3] = out953 := by decide +kernel

theorem next954 : fastNext 7 [2, 0, 1, 5, 3, 4, 6, 7] = [[[2], [0, 1, 5], [3], [4], [6], [7]], [[2], [0, 1], [5], [3, 4], [6], [7]], [[2], [0], [1, 5], [3, 4], [6], [7]], [[2], [0, 1], [5], [3], [4, 6], [7]], [[2], [0], [1, 5], [3], [4, 6], [7]], [[2], [0], [1], [5], [3, 4, 6], [7]], [[2], [0, 1, 5], [3, 4, 6], [7]], [[2], [0, 1, 5], [3], [4], [6, 7]], [[2], [0, 1, 5], [3], [4, 6, 7]], [[2], [0, 1], [5], [3, 4, 6, 7]], [[2], [0], [1, 5], [3, 4, 6, 7]], [[2], [0, 1, 5], [3, 4, 6, 7]]] := by decide +kernel

def out955 : List Schedule := []

theorem checked955 : fastSearch 7 11 [5, 2, 0, 3, 1, 4, 6, 7] = out955 := by decide +kernel

def out956 : List Schedule := []

theorem checked956 : fastSearch 7 11 [2, 0, 5, 3, 4, 1, 6, 7] = out956 := by decide +kernel

def out957 : List Schedule := []

theorem checked957 : fastSearch 7 11 [0, 5, 2, 3, 4, 1, 6, 7] = out957 := by decide +kernel

def out958 : List Schedule := []

theorem checked958 : fastSearch 7 11 [2, 0, 5, 3, 1, 6, 4, 7] = out958 := by decide +kernel

def out959 : List Schedule := []

theorem checked959 : fastSearch 7 11 [0, 5, 2, 3, 1, 6, 4, 7] = out959 := by decide +kernel

end MarkedDeterminantCoverage7
