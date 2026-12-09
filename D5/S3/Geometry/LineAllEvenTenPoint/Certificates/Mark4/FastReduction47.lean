/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction47
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction47.checked940
   digest: Kernel-checked exact fast sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out940 : List Schedule := []

theorem checked940 : fastSearch 4 10 [1, 3, 0, 5, 4, 7, 6, 2] = out940 := by decide +kernel

def out941 : List Schedule := []

theorem checked941 : fastSearch 4 10 [1, 0, 5, 3, 4, 7, 6, 2] = out941 := by decide +kernel

theorem next942 : fastNext 4 [1, 0, 3, 5, 4, 7, 2, 6] = [[[1], [0, 3, 5], [4], [7], [2], [6]], [[1], [0, 3, 5], [4, 7], [2], [6]], [[1], [0, 3], [5], [4], [7], [2, 6]], [[1], [0], [3, 5], [4], [7], [2, 6]]] := by decide +kernel

def out943 : List Schedule := [[[[3], [0, 5, 7], [4], [1], [2], [6]], [[3], [7], [5], [0, 4], [1, 2, 6]], [[3, 7], [5], [4], [0, 6], [2], [1]], [[7], [3, 5], [4], [6], [0, 2], [1]], [[7], [5], [3, 4, 6], [2], [0], [1]], [[7], [5, 6], [4], [3], [2], [0, 1]]], [[[3], [0, 5], [7], [4], [1, 2], [6]], [[3], [5], [0, 7], [4], [2], [1, 6]], [[3, 5, 7], [0, 4], [2], [6], [1]], [[7], [5], [3], [4], [0, 2, 6], [1]], [[7], [5], [3, 4, 6], [2], [0], [1]], [[7], [5, 6], [4], [3], [2], [0, 1]]], [[[3], [0], [5, 7], [4], [1], [2, 6]], [[3], [0, 7], [5], [4], [1, 6], [2]], [[3, 7], [0, 5], [4], [6], [1], [2]], [[7], [3], [5], [0, 4, 6], [1], [2]], [[7], [3, 5, 6], [4], [0], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]]]

theorem checked943 : fastSearch 4 9 [3, 0, 5, 7, 4, 1, 2, 6] = out943 := by decide +kernel

def out944 : List Schedule := []

theorem checked944 : fastSearch 4 9 [3, 5, 0, 1, 4, 7, 6, 2] = out944 := by decide +kernel

def out945 : List Schedule := []

theorem checked945 : fastSearch 4 9 [3, 5, 0, 7, 4, 1, 6, 2] = out945 := by decide +kernel

theorem next946 : fastNext 4 [3, 0, 5, 1, 4, 7, 2, 6] = [[[3], [0], [5], [1, 4, 7], [2], [6]], [[3], [0, 5], [1], [4], [7], [2, 6]], [[3], [0, 5], [1, 4, 7], [2, 6]]] := by decide +kernel

def out947 : List Schedule := [[[[3], [0, 1, 5], [4], [7], [6], [2]], [[3], [5], [1], [0, 4, 7], [6], [2]], [[3], [5], [1, 7], [4], [0, 6], [2]], [[3, 5, 7], [1, 4], [6], [0], [2]], [[7], [5], [3], [4], [1, 6], [0, 2]], [[7], [5], [3, 4, 6], [1], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]]]

theorem checked947 : fastSearch 4 10 [3, 0, 1, 5, 4, 7, 6, 2] = out947 := by decide +kernel

def out948 : List Schedule := [[[[0], [3], [5], [1, 4, 7], [6], [2]], [[0, 3], [5, 7], [4], [1], [6], [2]], [[3], [0, 7], [5], [4], [1, 6], [2]], [[3, 7], [0, 5], [4], [6], [1], [2]], [[7], [3], [5], [0, 4, 6], [1], [2]], [[7], [3, 5, 6], [4], [0], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]], [[[0], [3], [5], [1, 4, 7], [6], [2]], [[0, 3], [5], [7], [4], [1, 6], [2]], [[3], [0, 5, 7], [4, 6], [1], [2]], [[3, 7], [5], [0, 6], [4], [1], [2]], [[7], [3, 5, 6], [0, 4], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]]]

theorem checked948 : fastSearch 4 10 [0, 3, 5, 1, 4, 7, 6, 2] = out948 := by decide +kernel

def out949 : List Schedule := []

theorem checked949 : fastSearch 4 10 [3, 0, 5, 1, 7, 4, 6, 2] = out949 := by decide +kernel

theorem next950 : fastNext 4 [0, 3, 1, 5, 4, 7, 2, 6] = [[[0, 3], [1, 5], [4], [7], [2], [6]], [[0, 3], [1], [5], [4], [7], [2, 6]], [[0], [3], [1, 5], [4], [7], [2, 6]], [[0, 3], [1, 5], [4, 7], [2, 6]]] := by decide +kernel

def out951 : List Schedule := [[[[5], [1], [0, 3], [4], [7], [2, 6]], [[5], [1], [3], [0, 4, 7], [6], [2]], [[5], [1], [3, 7], [4], [0, 6], [2]], [[5], [1, 7], [3], [4], [6], [0, 2]], [[5, 7], [1, 3, 4, 6], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[5], [1], [0, 3, 4, 7], [2, 6]], [[5], [1, 7], [4], [3], [0, 6], [2]], [[5, 7], [1], [4], [3, 6], [0], [2]], [[7], [5], [1, 4, 6], [3], [0], [2]], [[7], [5], [6], [4], [1, 3], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[5], [1], [0, 3, 4, 7], [2, 6]], [[5], [1, 7], [4], [3], [0, 6], [2]], [[5], [7], [1], [4], [3, 6], [0, 2]], [[5], [7], [1, 4, 6], [3], [2], [0]], [[5, 7], [6], [4], [1, 3], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]]]

theorem checked951 : fastSearch 4 10 [5, 1, 0, 3, 4, 7, 2, 6] = out951 := by decide +kernel

def out952 : List Schedule := [[[[5], [1], [0], [4], [3, 7], [2, 6]], [[5], [1], [0, 4, 7], [3], [6], [2]], [[5], [1], [7], [4], [0, 3, 6], [2]], [[5], [1, 7], [4], [6], [3], [0, 2]], [[5], [7], [1, 4, 6], [3], [2], [0]], [[5, 7], [6], [4], [1, 3], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]]]

theorem checked952 : fastSearch 4 10 [5, 1, 0, 4, 3, 7, 2, 6] = out952 := by decide +kernel

def out953 : List Schedule := []

theorem checked953 : fastSearch 4 10 [5, 1, 0, 3, 7, 4, 2, 6] = out953 := by decide +kernel

def out954 : List Schedule := []

theorem checked954 : fastSearch 4 10 [0, 1, 5, 7, 4, 3, 2, 6] = out954 := by decide +kernel

def out955 : List Schedule := []

theorem checked955 : fastSearch 4 10 [5, 1, 0, 7, 4, 3, 2, 6] = out955 := by decide +kernel

def out956 : List Schedule := [[[[0, 5], [1, 3, 4, 7], [6], [2]], [[5], [0, 7], [4], [3], [1, 6], [2]], [[5, 7], [0], [4], [3, 6], [1], [2]], [[7], [5], [0, 4, 6], [3], [1], [2]], [[7], [5, 6], [4], [0, 3], [1], [2]], [[7], [6], [5], [4], [3], [0, 1, 2]]]]

theorem checked956 : fastSearch 4 10 [0, 5, 1, 3, 4, 7, 6, 2] = out956 := by decide +kernel

def out957 : List Schedule := []

theorem checked957 : fastSearch 4 10 [1, 0, 5, 7, 4, 3, 6, 2] = out957 := by decide +kernel

def out958 : List Schedule := []

theorem checked958 : fastSearch 4 10 [0, 5, 1, 7, 4, 3, 6, 2] = out958 := by decide +kernel

def out959 : List Schedule := []

theorem checked959 : fastSearch 4 10 [5, 1, 0, 7, 4, 3, 6, 2] = out959 := by decide +kernel

end MarkedDeterminantCoverage4
