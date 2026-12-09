/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction36
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction36.next720
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next720 : fastNext 1 [1, 3, 0, 7, 2, 4, 6, 5] = [[[1], [3], [0, 7], [2, 4], [6], [5]], [[1], [3], [0, 7], [2], [4, 6], [5]], [[1], [3], [0], [7], [2, 4, 6], [5]], [[1, 3], [0], [7], [2, 4, 6], [5]]] := by decide +kernel

def out721 : List Schedule := []

theorem checked721 : fastSearch 1 11 [1, 3, 0, 2, 7, 6, 4, 5] = out721 := by decide +kernel

def out722 : List Schedule := []

theorem checked722 : fastSearch 1 10 [1, 7, 3, 0, 2, 6, 4, 5] = out722 := by decide +kernel

def out723 : List Schedule := []

theorem checked723 : fastSearch 1 10 [1, 3, 0, 7, 6, 2, 4, 5] = out723 := by decide +kernel

def out724 : List Schedule := []

theorem checked724 : fastSearch 1 10 [1, 0, 7, 3, 6, 2, 4, 5] = out724 := by decide +kernel

def out725 : List Schedule := []

theorem checked725 : fastSearch 1 10 [1, 3, 0, 7, 2, 6, 5, 4] = out725 := by decide +kernel

def out726 : List Schedule := []

theorem checked726 : fastSearch 1 10 [1, 0, 7, 3, 2, 6, 5, 4] = out726 := by decide +kernel

def out727 : List Schedule := []

theorem checked727 : fastSearch 1 10 [1, 0, 3, 7, 6, 2, 5, 4] = out727 := by decide +kernel

def out728 : List Schedule := []

theorem checked728 : fastSearch 1 10 [1, 7, 3, 0, 6, 2, 5, 4] = out728 := by decide +kernel

theorem next729 : fastNext 1 [1, 0, 3, 7, 2, 6, 4, 5] = [[[1], [0, 3, 7], [2], [6], [4], [5]], [[1], [0, 3], [7], [2, 6], [4], [5]], [[1], [0], [3, 7], [2, 6], [4], [5]], [[1], [0, 3], [7], [2], [6], [4, 5]], [[1], [0], [3, 7], [2], [6], [4, 5]], [[1], [0], [3], [7], [2, 6], [4, 5]], [[1], [0, 3, 7], [2, 6], [4, 5]]] := by decide +kernel

theorem next730 : fastNext 1 [1, 0, 3, 2, 7, 4, 6, 5] = [[[1], [0, 3], [2, 7], [4], [6], [5]], [[1], [0, 3], [2], [7], [4, 6], [5]], [[1], [0], [3], [2, 7], [4, 6], [5]]] := by decide +kernel

def out731 : List Schedule := []

theorem checked731 : fastSearch 1 12 [1, 7, 4, 3, 2, 0, 6, 5] = out731 := by decide +kernel

theorem next732 : fastNext 1 [1, 0, 2, 3, 4, 7, 6, 5] = [[[1], [0, 2, 3], [4], [7], [6], [5]], [[1], [0, 2], [3, 4], [7], [6], [5]], [[1], [0], [2, 3, 4], [7], [6], [5]], [[1], [0, 2], [3], [4, 7], [6], [5]], [[1], [0], [2, 3], [4, 7], [6], [5]], [[1], [0], [2], [3, 4, 7], [6], [5]], [[1], [0, 2, 3, 4, 7], [6], [5]]] := by decide +kernel

def out733 : List Schedule := []

theorem checked733 : fastSearch 1 13 [0, 2, 1, 3, 4, 7, 6, 5] = out733 := by decide +kernel

def out734 : List Schedule := []

theorem checked734 : fastSearch 1 13 [2, 1, 0, 3, 4, 7, 6, 5] = out734 := by decide +kernel

def out735 : List Schedule := []

theorem checked735 : fastSearch 1 13 [0, 3, 2, 1, 4, 7, 6, 5] = out735 := by decide +kernel

def out736 : List Schedule := []

theorem checked736 : fastSearch 1 13 [3, 2, 1, 0, 4, 7, 6, 5] = out736 := by decide +kernel

def out737 : List Schedule := []

theorem checked737 : fastSearch 1 13 [2, 1, 0, 4, 3, 7, 6, 5] = out737 := by decide +kernel

def out738 : List Schedule := []

theorem checked738 : fastSearch 1 13 [0, 1, 4, 3, 2, 7, 6, 5] = out738 := by decide +kernel

def out739 : List Schedule := []

theorem checked739 : fastSearch 1 13 [1, 0, 4, 3, 2, 7, 6, 5] = out739 := by decide +kernel

end MarkedDeterminantCoverage1
