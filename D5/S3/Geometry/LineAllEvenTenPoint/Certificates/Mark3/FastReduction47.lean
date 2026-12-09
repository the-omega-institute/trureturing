/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction47
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction47.checked940
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out940 : List Schedule := []

theorem checked940 : fastSearch 3 9 [5, 1, 0, 3, 7, 2, 6, 4] = out940 := by decide +kernel

def out941 : List Schedule := []

theorem checked941 : fastSearch 3 9 [5, 1, 7, 3, 0, 2, 6, 4] = out941 := by decide +kernel

def out942 : List Schedule := []

theorem checked942 : fastSearch 3 9 [1, 5, 0, 3, 7, 6, 4, 2] = out942 := by decide +kernel

def out943 : List Schedule := []

theorem checked943 : fastSearch 3 9 [1, 5, 3, 0, 7, 6, 4, 2] = out943 := by decide +kernel

def out944 : List Schedule := []

theorem checked944 : fastSearch 3 9 [1, 5, 0, 7, 3, 6, 4, 2] = out944 := by decide +kernel

def out945 : List Schedule := []

theorem checked945 : fastSearch 3 9 [1, 5, 7, 3, 0, 6, 4, 2] = out945 := by decide +kernel

def out946 : List Schedule := []

theorem checked946 : fastSearch 3 9 [5, 1, 7, 3, 0, 6, 4, 2] = out946 := by decide +kernel

theorem next947 : fastNext 3 [1, 5, 0, 3, 7, 2, 4, 6] = [[[1], [5], [0, 3, 7], [2], [4], [6]], [[1, 5], [0], [3], [7], [2, 4], [6]], [[1, 5], [0, 3, 7], [2, 4], [6]], [[1, 5], [0], [3], [7], [2], [4, 6]], [[1, 5], [0, 3, 7], [2], [4, 6]], [[1], [5], [0], [3], [7], [2, 4, 6]], [[1], [5], [0, 3], [7], [2, 4, 6]], [[1], [5], [0], [3, 7], [2, 4, 6]], [[1], [5], [0, 3, 7], [2, 4, 6]], [[1, 5], [0, 3, 7], [2, 4, 6]]] := by decide +kernel

def out948 : List Schedule := []

theorem checked948 : fastSearch 3 10 [1, 5, 0, 3, 2, 7, 6, 4] = out948 := by decide +kernel

def out949 : List Schedule := []

theorem checked949 : fastSearch 3 10 [1, 0, 5, 3, 7, 2, 6, 4] = out949 := by decide +kernel

theorem next950 : fastNext 3 [1, 0, 5, 3, 2, 7, 4, 6] = [[[1], [0, 5], [3], [2, 7], [4], [6]], [[1], [0, 5], [3], [2], [7], [4, 6]], [[1], [0], [5], [3], [2, 7], [4, 6]]] := by decide +kernel

def out951 : List Schedule := [[[[5], [0, 7], [3], [1], [2, 4], [6]], [[5, 7], [0], [3], [1], [4], [2, 6]], [[7], [5], [0], [3], [1, 4, 6], [2]], [[7], [5], [0, 3, 6], [4], [1], [2]], [[7], [5, 6], [3], [0, 4], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]], [[[5], [0], [7], [3], [1], [2, 4, 6]], [[5], [0, 7], [3], [1, 6], [4], [2]], [[5], [7], [0, 3, 6], [1], [4], [2]], [[5, 7], [6], [3], [0], [1, 4], [2]], [[7], [5, 6], [3], [0, 4], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]], [[[5], [0], [7], [3], [1], [2, 4, 6]], [[5], [0, 7], [3], [1, 6], [4], [2]], [[5, 7], [0], [3], [6], [1, 4], [2]], [[7], [5], [0, 3, 6], [4], [1], [2]], [[7], [5, 6], [3], [0, 4], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]], [[[5], [0], [7], [3], [1], [2, 4, 6]], [[5], [0, 7], [3], [1, 6], [4], [2]], [[5, 7], [0, 3, 6], [1, 4], [2]], [[7], [5, 6], [3], [0, 4], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]]]

theorem checked951 : fastSearch 3 9 [5, 0, 7, 3, 1, 2, 4, 6] = out951 := by decide +kernel

def out952 : List Schedule := []

theorem checked952 : fastSearch 3 9 [5, 7, 3, 1, 0, 4, 2, 6] = out952 := by decide +kernel

def out953 : List Schedule := []

theorem checked953 : fastSearch 3 9 [5, 7, 3, 1, 0, 2, 6, 4] = out953 := by decide +kernel

def out954 : List Schedule := [[[[5], [0], [1, 3, 7], [6], [4], [2]], [[5], [0, 7], [3], [1, 6], [4], [2]], [[5], [7], [0, 3, 6], [1], [4], [2]], [[5, 7], [6], [3], [0], [1, 4], [2]], [[7], [5, 6], [3], [0, 4], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]], [[[5], [0], [1, 3, 7], [6], [4], [2]], [[5], [0, 7], [3], [1, 6], [4], [2]], [[5, 7], [0], [3], [6], [1, 4], [2]], [[7], [5], [0, 3, 6], [4], [1], [2]], [[7], [5, 6], [3], [0, 4], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]], [[[5], [0], [1, 3, 7], [6], [4], [2]], [[5], [0, 7], [3], [1, 6], [4], [2]], [[5, 7], [0, 3, 6], [1, 4], [2]], [[7], [5, 6], [3], [0, 4], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]]]

theorem checked954 : fastSearch 3 9 [5, 0, 1, 3, 7, 6, 4, 2] = out954 := by decide +kernel

def out955 : List Schedule := []

theorem checked955 : fastSearch 3 9 [5, 0, 3, 1, 7, 6, 4, 2] = out955 := by decide +kernel

def out956 : List Schedule := []

theorem checked956 : fastSearch 3 9 [5, 3, 1, 0, 7, 6, 4, 2] = out956 := by decide +kernel

def out957 : List Schedule := [[[[5], [0, 1, 7], [3], [6], [4], [2]], [[5], [7], [1], [0, 3, 6], [4], [2]], [[5, 7], [1], [6], [3], [0, 4], [2]], [[7], [5], [1, 6], [3], [4], [0, 2]], [[7], [5], [6], [1, 3, 4], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[5], [0, 1, 7], [3], [6], [4], [2]], [[5], [7], [1], [0, 3, 6], [4], [2]], [[5], [7], [1, 6], [3], [0, 4], [2]], [[5], [7], [6], [1, 3, 4], [0], [2]], [[5, 7], [6], [4], [3], [1], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[5], [0, 1, 7], [3], [6], [4], [2]], [[5], [7], [1], [0, 3, 6], [4], [2]], [[5], [7], [1, 6], [3], [0, 4], [2]], [[5, 7], [6], [1], [3], [4], [0, 2]], [[7], [5], [6], [1, 3, 4], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[5], [0, 1, 7], [3], [6], [4], [2]], [[5], [7], [1], [0, 3, 6], [4], [2]], [[5], [7], [1, 6], [3], [0, 4], [2]], [[5, 7], [6], [1, 3, 4], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]]]

theorem checked957 : fastSearch 3 9 [5, 0, 1, 7, 3, 6, 4, 2] = out957 := by decide +kernel

def out958 : List Schedule := [[[[5], [0, 7], [3], [1, 6], [4], [2]], [[5], [7], [0, 3, 6], [1], [4], [2]], [[5, 7], [6], [3], [0], [1, 4], [2]], [[7], [5, 6], [3], [0, 4], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]], [[[5], [0, 7], [3], [1, 6], [4], [2]], [[5, 7], [0], [3], [6], [1, 4], [2]], [[7], [5], [0, 3, 6], [4], [1], [2]], [[7], [5, 6], [3], [0, 4], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]], [[[5], [0, 7], [3], [1, 6], [4], [2]], [[5, 7], [0, 3, 6], [1, 4], [2]], [[7], [5, 6], [3], [0, 4], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]]]

theorem checked958 : fastSearch 3 9 [5, 0, 7, 3, 1, 6, 4, 2] = out958 := by decide +kernel

def out959 : List Schedule := []

theorem checked959 : fastSearch 3 9 [5, 7, 3, 1, 0, 6, 4, 2] = out959 := by decide +kernel

end MarkedDeterminantCoverage3
