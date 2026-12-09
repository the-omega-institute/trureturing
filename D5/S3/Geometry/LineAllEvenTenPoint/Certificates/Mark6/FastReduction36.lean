/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction36
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction36.checked720
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out720 : List Schedule := []

theorem checked720 : fastSearch 6 13 [5, 4, 3, 2, 1, 0, 7, 6] = out720 := by decide +kernel

def out721 : List Schedule := []

theorem checked721 : fastSearch 6 12 [4, 3, 2, 1, 0, 7, 6, 5] = out721 := by decide +kernel

def out722 : List Schedule := []

theorem checked722 : fastSearch 6 12 [1, 0, 2, 3, 7, 4, 6, 5] = out722 := by decide +kernel

def out723 : List Schedule := []

theorem checked723 : fastSearch 6 12 [0, 2, 1, 3, 7, 4, 6, 5] = out723 := by decide +kernel

def out724 : List Schedule := []

theorem checked724 : fastSearch 6 12 [0, 1, 3, 2, 7, 4, 6, 5] = out724 := by decide +kernel

def out725 : List Schedule := []

theorem checked725 : fastSearch 6 12 [0, 1, 2, 7, 4, 3, 6, 5] = out725 := by decide +kernel

def out726 : List Schedule := []

theorem checked726 : fastSearch 6 12 [2, 1, 0, 7, 4, 3, 6, 5] = out726 := by decide +kernel

def out727 : List Schedule := []

theorem checked727 : fastSearch 6 12 [0, 7, 4, 3, 2, 1, 6, 5] = out727 := by decide +kernel

def out728 : List Schedule := []

theorem checked728 : fastSearch 6 12 [7, 4, 3, 2, 1, 0, 6, 5] = out728 := by decide +kernel

theorem next729 : fastNext 6 [0, 1, 2, 3, 4, 7, 6, 5] = [[[0, 1, 2], [3], [4], [7], [6], [5]], [[0, 1], [2, 3], [4], [7], [6], [5]], [[0], [1, 2, 3], [4], [7], [6], [5]], [[0, 1], [2], [3, 4], [7], [6], [5]], [[0], [1, 2], [3, 4], [7], [6], [5]], [[0], [1], [2, 3, 4], [7], [6], [5]], [[0, 1, 2, 3, 4], [7], [6], [5]], [[0, 1], [2], [3], [4, 7], [6], [5]], [[0], [1, 2], [3], [4, 7], [6], [5]], [[0], [1], [2, 3], [4, 7], [6], [5]], [[0], [1], [2], [3, 4, 7], [6], [5]], [[0, 1, 2], [3, 4, 7], [6], [5]], [[0], [1, 2, 3, 4, 7], [6], [5]], [[0, 1, 2, 3, 4, 7], [6], [5]]] := by decide +kernel

def out730 : List Schedule := []

theorem checked730 : fastSearch 6 13 [2, 1, 0, 3, 4, 7, 6, 5] = out730 := by decide +kernel

def out731 : List Schedule := []

theorem checked731 : fastSearch 6 13 [1, 0, 3, 2, 4, 7, 6, 5] = out731 := by decide +kernel

def out732 : List Schedule := []

theorem checked732 : fastSearch 6 13 [0, 3, 2, 1, 4, 7, 6, 5] = out732 := by decide +kernel

def out733 : List Schedule := []

theorem checked733 : fastSearch 6 13 [3, 2, 1, 0, 4, 7, 6, 5] = out733 := by decide +kernel

def out734 : List Schedule := []

theorem checked734 : fastSearch 6 13 [1, 0, 2, 4, 3, 7, 6, 5] = out734 := by decide +kernel

def out735 : List Schedule := []

theorem checked735 : fastSearch 6 13 [0, 2, 1, 4, 3, 7, 6, 5] = out735 := by decide +kernel

def out736 : List Schedule := []

theorem checked736 : fastSearch 6 13 [2, 1, 0, 4, 3, 7, 6, 5] = out736 := by decide +kernel

def out737 : List Schedule := []

theorem checked737 : fastSearch 6 13 [0, 1, 4, 3, 2, 7, 6, 5] = out737 := by decide +kernel

def out738 : List Schedule := []

theorem checked738 : fastSearch 6 13 [1, 0, 4, 3, 2, 7, 6, 5] = out738 := by decide +kernel

def out739 : List Schedule := []

theorem checked739 : fastSearch 6 13 [0, 4, 3, 2, 1, 7, 6, 5] = out739 := by decide +kernel

end MarkedDeterminantCoverage6
