/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction36
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction36.next720
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next720 : fastNext 0 [0, 3, 2, 6, 1, 4, 5, 7] = [[[0], [3], [2, 6], [1, 4], [5], [7]], [[0], [3], [2, 6], [1], [4, 5], [7]], [[0], [3], [2], [6], [1, 4, 5], [7]], [[0, 3], [2], [6], [1, 4, 5], [7]], [[0], [3], [2, 6], [1], [4], [5, 7]], [[0], [3], [2], [6], [1, 4], [5, 7]], [[0, 3], [2, 6], [1, 4], [5, 7]], [[0], [3], [2], [6], [1], [4, 5, 7]], [[0, 3], [2], [6], [1], [4, 5, 7]], [[0, 3], [2], [6], [1, 4, 5, 7]], [[0, 3], [2, 6], [1, 4, 5, 7]]] := by decide +kernel

def out721 : List Schedule := []

theorem checked721 : fastSearch 0 10 [0, 6, 3, 2, 1, 5, 4, 7] = out721 := by decide +kernel

def out722 : List Schedule := []

theorem checked722 : fastSearch 0 10 [0, 3, 2, 6, 5, 1, 4, 7] = out722 := by decide +kernel

def out723 : List Schedule := []

theorem checked723 : fastSearch 0 10 [0, 2, 6, 3, 5, 1, 4, 7] = out723 := by decide +kernel

def out724 : List Schedule := []

theorem checked724 : fastSearch 0 10 [6, 3, 2, 0, 5, 1, 4, 7] = out724 := by decide +kernel

def out725 : List Schedule := []

theorem checked725 : fastSearch 0 10 [0, 3, 2, 6, 1, 5, 7, 4] = out725 := by decide +kernel

def out726 : List Schedule := []

theorem checked726 : fastSearch 0 10 [0, 2, 6, 3, 1, 5, 7, 4] = out726 := by decide +kernel

def out727 : List Schedule := []

theorem checked727 : fastSearch 0 10 [6, 3, 2, 0, 1, 5, 7, 4] = out727 := by decide +kernel

def out728 : List Schedule := []

theorem checked728 : fastSearch 0 10 [0, 2, 3, 6, 5, 1, 7, 4] = out728 := by decide +kernel

def out729 : List Schedule := []

theorem checked729 : fastSearch 0 10 [3, 2, 0, 6, 5, 1, 7, 4] = out729 := by decide +kernel

def out730 : List Schedule := []

theorem checked730 : fastSearch 0 10 [2, 0, 6, 3, 5, 1, 7, 4] = out730 := by decide +kernel

def out731 : List Schedule := []

theorem checked731 : fastSearch 0 10 [0, 6, 3, 2, 5, 1, 7, 4] = out731 := by decide +kernel

theorem next732 : fastNext 0 [0, 2, 3, 6, 1, 5, 4, 7] = [[[0], [2, 3, 6], [1], [5], [4], [7]], [[0], [2, 3], [6], [1, 5], [4], [7]], [[0], [2], [3, 6], [1, 5], [4], [7]], [[0, 2, 3, 6], [1, 5], [4], [7]], [[0], [2, 3], [6], [1], [5], [4, 7]], [[0], [2], [3, 6], [1], [5], [4, 7]], [[0, 2, 3, 6], [1], [5], [4, 7]], [[0], [2], [3], [6], [1, 5], [4, 7]], [[0, 2, 3], [6], [1, 5], [4, 7]], [[0, 2], [3, 6], [1, 5], [4, 7]], [[0], [2, 3, 6], [1, 5], [4, 7]], [[0, 2, 3, 6], [1, 5], [4, 7]]] := by decide +kernel

def out733 : List Schedule := []

theorem checked733 : fastSearch 0 11 [3, 2, 0, 6, 1, 5, 4, 7] = out733 := by decide +kernel

def out734 : List Schedule := []

theorem checked734 : fastSearch 0 11 [0, 3, 2, 1, 6, 4, 7, 5] = out734 := by decide +kernel

def out735 : List Schedule := []

theorem checked735 : fastSearch 0 10 [0, 6, 3, 2, 1, 4, 7, 5] = out735 := by decide +kernel

def out736 : List Schedule := []

theorem checked736 : fastSearch 0 10 [0, 2, 6, 3, 4, 1, 7, 5] = out736 := by decide +kernel

def out737 : List Schedule := []

theorem checked737 : fastSearch 0 10 [6, 3, 2, 0, 4, 1, 7, 5] = out737 := by decide +kernel

def out738 : List Schedule := []

theorem checked738 : fastSearch 0 10 [0, 3, 2, 6, 1, 7, 4, 5] = out738 := by decide +kernel

def out739 : List Schedule := []

theorem checked739 : fastSearch 0 10 [0, 2, 6, 3, 1, 7, 4, 5] = out739 := by decide +kernel

end MarkedDeterminantCoverage0
