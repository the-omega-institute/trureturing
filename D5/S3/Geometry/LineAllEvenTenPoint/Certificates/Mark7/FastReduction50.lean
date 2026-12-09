/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction50
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction50.next1000
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next1000 : fastNext 7 [2, 0, 1, 5, 6, 3, 4, 7] = [[[2], [0, 1, 5], [6], [3], [4], [7]], [[2], [0, 1], [5, 6], [3], [4], [7]], [[2], [0], [1, 5, 6], [3], [4], [7]], [[2], [0, 1], [5], [6], [3, 4], [7]], [[2], [0], [1, 5], [6], [3, 4], [7]], [[2], [0], [1], [5, 6], [3, 4], [7]], [[2], [0, 1, 5], [6], [3], [4, 7]], [[2], [0], [1, 5, 6], [3], [4, 7]], [[2], [0, 1, 5, 6], [3], [4, 7]], [[2], [0, 1, 5], [6], [3, 4, 7]], [[2], [0, 1], [5, 6], [3, 4, 7]], [[2], [0], [1, 5, 6], [3, 4, 7]], [[2], [0, 1, 5, 6], [3, 4, 7]]] := by decide +kernel

def out1001 : List Schedule := []

theorem checked1001 : fastSearch 7 10 [5, 2, 0, 1, 6, 3, 4, 7] = out1001 := by decide +kernel

def out1002 : List Schedule := []

theorem checked1002 : fastSearch 7 9 [2, 6, 5, 0, 1, 3, 4, 7] = out1002 := by decide +kernel

def out1003 : List Schedule := []

theorem checked1003 : fastSearch 7 9 [2, 5, 0, 6, 3, 1, 4, 7] = out1003 := by decide +kernel

def out1004 : List Schedule := []

theorem checked1004 : fastSearch 7 9 [2, 0, 6, 5, 3, 1, 4, 7] = out1004 := by decide +kernel

def out1005 : List Schedule := []

theorem checked1005 : fastSearch 7 9 [2, 0, 6, 5, 1, 4, 3, 7] = out1005 := by decide +kernel

def out1006 : List Schedule := []

theorem checked1006 : fastSearch 7 9 [2, 0, 5, 6, 4, 3, 1, 7] = out1006 := by decide +kernel

def out1007 : List Schedule := []

theorem checked1007 : fastSearch 7 9 [2, 6, 5, 0, 4, 3, 1, 7] = out1007 := by decide +kernel

def out1008 : List Schedule := []

theorem checked1008 : fastSearch 7 9 [2, 6, 5, 0, 1, 3, 7, 4] = out1008 := by decide +kernel

def out1009 : List Schedule := []

theorem checked1009 : fastSearch 7 9 [2, 6, 5, 0, 1, 7, 4, 3] = out1009 := by decide +kernel

def out1010 : List Schedule := []

theorem checked1010 : fastSearch 7 9 [2, 5, 0, 6, 7, 4, 3, 1] = out1010 := by decide +kernel

def out1011 : List Schedule := []

theorem checked1011 : fastSearch 7 9 [2, 0, 6, 5, 7, 4, 3, 1] = out1011 := by decide +kernel

def out1012 : List Schedule := []

theorem checked1012 : fastSearch 7 9 [2, 6, 5, 0, 7, 4, 3, 1] = out1012 := by decide +kernel

theorem next1013 : fastNext 7 [2, 0, 5, 6, 1, 3, 4, 7] = [[[2], [0, 5, 6], [1], [3], [4], [7]], [[2], [0, 5], [6], [1, 3], [4], [7]], [[2], [0], [5, 6], [1, 3], [4], [7]], [[2], [0, 5], [6], [1], [3, 4], [7]], [[2], [0], [5, 6], [1], [3, 4], [7]], [[2], [0], [5], [6], [1, 3, 4], [7]], [[2], [0, 5, 6], [1, 3, 4], [7]], [[2], [0, 5, 6], [1], [3], [4, 7]], [[2], [0, 5, 6], [1], [3, 4, 7]], [[2], [0, 5], [6], [1, 3, 4, 7]], [[2], [0], [5, 6], [1, 3, 4, 7]], [[2], [0, 5, 6], [1, 3, 4, 7]]] := by decide +kernel

def out1014 : List Schedule := []

theorem checked1014 : fastSearch 7 9 [5, 0, 6, 2, 1, 3, 4, 7] = out1014 := by decide +kernel

def out1015 : List Schedule := []

theorem checked1015 : fastSearch 7 9 [5, 0, 2, 6, 3, 1, 4, 7] = out1015 := by decide +kernel

def out1016 : List Schedule := []

theorem checked1016 : fastSearch 7 9 [0, 5, 6, 2, 3, 1, 4, 7] = out1016 := by decide +kernel

def out1017 : List Schedule := []

theorem checked1017 : fastSearch 7 9 [5, 0, 2, 6, 1, 4, 3, 7] = out1017 := by decide +kernel

def out1018 : List Schedule := []

theorem checked1018 : fastSearch 7 9 [0, 5, 6, 2, 1, 4, 3, 7] = out1018 := by decide +kernel

def out1019 : List Schedule := []

theorem checked1019 : fastSearch 7 9 [0, 5, 2, 6, 4, 3, 1, 7] = out1019 := by decide +kernel

end MarkedDeterminantCoverage7
