/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction50
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction50.next1000
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next1000 : fastNext 0 [0, 1, 6, 3, 7, 2, 4, 5] = [[[0], [1, 6], [3, 7], [2], [4], [5]], [[0], [1, 6], [3], [7], [2, 4], [5]], [[0], [1], [6], [3, 7], [2, 4], [5]], [[0, 1, 6], [3, 7], [2, 4], [5]], [[0], [1, 6], [3], [7], [2], [4, 5]], [[0], [1], [6], [3, 7], [2], [4, 5]], [[0, 1, 6], [3, 7], [2], [4, 5]], [[0], [1], [6], [3], [7], [2, 4, 5]], [[0, 1], [6], [3], [7], [2, 4, 5]], [[0, 1, 6], [3], [7], [2, 4, 5]], [[0], [1, 6], [3, 7], [2, 4, 5]], [[0, 1, 6], [3, 7], [2, 4, 5]]] := by decide +kernel

def out1001 : List Schedule := []

theorem checked1001 : fastSearch 0 10 [6, 3, 1, 0, 7, 2, 4, 5] = out1001 := by decide +kernel

def out1002 : List Schedule := []

theorem checked1002 : fastSearch 0 10 [0, 1, 6, 3, 2, 7, 5, 4] = out1002 := by decide +kernel

def out1003 : List Schedule := []

theorem checked1003 : fastSearch 0 10 [6, 3, 1, 0, 2, 7, 5, 4] = out1003 := by decide +kernel

def out1004 : List Schedule := []

theorem checked1004 : fastSearch 0 10 [0, 1, 3, 6, 7, 2, 5, 4] = out1004 := by decide +kernel

def out1005 : List Schedule := []

theorem checked1005 : fastSearch 0 10 [3, 1, 0, 6, 7, 2, 5, 4] = out1005 := by decide +kernel

def out1006 : List Schedule := []

theorem checked1006 : fastSearch 0 10 [1, 0, 6, 3, 7, 2, 5, 4] = out1006 := by decide +kernel

def out1007 : List Schedule := []

theorem checked1007 : fastSearch 0 10 [0, 6, 3, 1, 7, 2, 5, 4] = out1007 := by decide +kernel

def out1008 : List Schedule := []

theorem checked1008 : fastSearch 0 10 [6, 3, 1, 0, 7, 2, 5, 4] = out1008 := by decide +kernel

theorem next1009 : fastNext 0 [0, 1, 3, 6, 2, 7, 4, 5] = [[[0], [1, 3, 6], [2], [7], [4], [5]], [[0], [1, 3], [6], [2, 7], [4], [5]], [[0], [1], [3, 6], [2, 7], [4], [5]], [[0, 1, 3, 6], [2, 7], [4], [5]], [[0], [1, 3], [6], [2], [7], [4, 5]], [[0], [1], [3, 6], [2], [7], [4, 5]], [[0, 1, 3, 6], [2], [7], [4, 5]], [[0], [1], [3], [6], [2, 7], [4, 5]], [[0, 1, 3], [6], [2, 7], [4, 5]], [[0, 1], [3, 6], [2, 7], [4, 5]], [[0], [1, 3, 6], [2, 7], [4, 5]], [[0, 1, 3, 6], [2, 7], [4, 5]]] := by decide +kernel

def out1010 : List Schedule := []

theorem checked1010 : fastSearch 0 11 [3, 1, 0, 6, 2, 7, 4, 5] = out1010 := by decide +kernel

theorem next1011 : fastNext 0 [0, 1, 3, 2, 6, 4, 7, 5] = [[[0], [1, 3], [2, 6], [4], [7], [5]], [[0], [1, 3], [2], [6], [4, 7], [5]], [[0], [1], [3], [2, 6], [4, 7], [5]], [[0, 1, 3], [2, 6], [4, 7], [5]]] := by decide +kernel

def out1012 : List Schedule := []

theorem checked1012 : fastSearch 0 12 [3, 1, 0, 2, 6, 4, 7, 5] = out1012 := by decide +kernel

def out1013 : List Schedule := []

theorem checked1013 : fastSearch 0 12 [0, 3, 1, 6, 4, 2, 7, 5] = out1013 := by decide +kernel

def out1014 : List Schedule := []

theorem checked1014 : fastSearch 0 12 [3, 1, 0, 6, 4, 2, 7, 5] = out1014 := by decide +kernel

theorem next1015 : fastNext 0 [0, 1, 3, 2, 4, 6, 5, 7] = [[[0], [1, 3], [2, 4], [6], [5], [7]], [[0], [1, 3], [2], [4, 6], [5], [7]], [[0], [1], [3], [2, 4, 6], [5], [7]], [[0, 1], [3], [2, 4, 6], [5], [7]], [[0, 1, 3], [2, 4, 6], [5], [7]], [[0], [1, 3], [2], [4], [6], [5, 7]], [[0], [1], [3], [2, 4], [6], [5, 7]], [[0, 1, 3], [2, 4], [6], [5, 7]], [[0], [1], [3], [2], [4, 6], [5, 7]], [[0, 1, 3], [2], [4, 6], [5, 7]], [[0], [1, 3], [2, 4, 6], [5, 7]], [[0, 1, 3], [2, 4, 6], [5, 7]]] := by decide +kernel

def out1016 : List Schedule := []

theorem checked1016 : fastSearch 0 13 [3, 2, 1, 0, 4, 6, 5, 7] = out1016 := by decide +kernel

def out1017 : List Schedule := []

theorem checked1017 : fastSearch 0 11 [0, 4, 2, 6, 3, 1, 5, 7] = out1017 := by decide +kernel

def out1018 : List Schedule := []

theorem checked1018 : fastSearch 0 11 [4, 0, 2, 6, 3, 1, 5, 7] = out1018 := by decide +kernel

def out1019 : List Schedule := []

theorem checked1019 : fastSearch 0 11 [0, 4, 2, 1, 6, 3, 7, 5] = out1019 := by decide +kernel

end MarkedDeterminantCoverage0
