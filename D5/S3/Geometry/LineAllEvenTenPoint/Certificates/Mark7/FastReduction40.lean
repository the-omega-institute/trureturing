/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction40
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction40.checked800
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out800 : List Schedule := []

theorem checked800 : fastSearch 7 10 [5, 1, 3, 0, 6, 2, 7, 4] = out800 := by decide +kernel

theorem next801 : fastNext 7 [1, 5, 0, 3, 2, 6, 4, 7] = [[[1, 5], [0, 3], [2], [6], [4], [7]], [[1, 5], [0], [3], [2, 6], [4], [7]], [[1], [5], [0, 3], [2, 6], [4], [7]], [[1, 5], [0, 3], [2, 6], [4, 7]]] := by decide +kernel

def out802 : List Schedule := []

theorem checked802 : fastSearch 7 11 [1, 0, 5, 3, 6, 4, 2, 7] = out802 := by decide +kernel

def out803 : List Schedule := []

theorem checked803 : fastSearch 7 11 [1, 5, 0, 3, 7, 6, 4, 2] = out803 := by decide +kernel

theorem next804 : fastNext 7 [1, 0, 5, 3, 2, 4, 6, 7] = [[[1], [0, 5], [3], [2, 4], [6], [7]], [[1], [0, 5], [3], [2], [4, 6], [7]], [[1], [0], [5], [3], [2, 4, 6], [7]], [[1], [0, 5], [3], [2, 4, 6, 7]]] := by decide +kernel

def out805 : List Schedule := []

theorem checked805 : fastSearch 7 11 [2, 1, 3, 0, 5, 6, 4, 7] = out805 := by decide +kernel

def out806 : List Schedule := []

theorem checked806 : fastSearch 7 10 [5, 2, 1, 3, 0, 6, 4, 7] = out806 := by decide +kernel

def out807 : List Schedule := []

theorem checked807 : fastSearch 7 10 [1, 5, 2, 3, 6, 0, 4, 7] = out807 := by decide +kernel

def out808 : List Schedule := []

theorem checked808 : fastSearch 7 10 [5, 2, 1, 3, 0, 6, 7, 4] = out808 := by decide +kernel

theorem next809 : fastNext 7 [1, 2, 5, 3, 0, 6, 4, 7] = [[[1, 2, 5], [3], [0], [6], [4], [7]], [[1, 2], [5], [3], [0, 6], [4], [7]], [[1], [2, 5], [3], [0, 6], [4], [7]], [[1, 2, 5], [3], [0], [6], [4, 7]]] := by decide +kernel

def out810 : List Schedule := []

theorem checked810 : fastSearch 7 11 [2, 1, 0, 3, 6, 5, 4, 7] = out810 := by decide +kernel

def out811 : List Schedule := []

theorem checked811 : fastSearch 7 10 [3, 2, 1, 0, 6, 5, 4, 7] = out811 := by decide +kernel

def out812 : List Schedule := []

theorem checked812 : fastSearch 7 10 [2, 1, 3, 6, 0, 5, 4, 7] = out812 := by decide +kernel

def out813 : List Schedule := []

theorem checked813 : fastSearch 7 10 [3, 2, 1, 0, 6, 5, 7, 4] = out813 := by decide +kernel

theorem next814 : fastNext 7 [1, 2, 3, 0, 6, 5, 4, 7] = [[[1, 2, 3], [0], [6], [5], [4], [7]], [[1, 2], [3], [0, 6], [5], [4], [7]], [[1], [2, 3], [0, 6], [5], [4], [7]], [[1, 2, 3], [0], [6], [5], [4, 7]]] := by decide +kernel

def out815 : List Schedule := []

theorem checked815 : fastSearch 7 11 [1, 2, 0, 6, 5, 3, 4, 7] = out815 := by decide +kernel

def out816 : List Schedule := []

theorem checked816 : fastSearch 7 11 [1, 2, 5, 3, 0, 6, 7, 4] = out816 := by decide +kernel

def out817 : List Schedule := []

theorem checked817 : fastSearch 7 11 [2, 1, 3, 0, 6, 5, 7, 4] = out817 := by decide +kernel

def out818 : List Schedule := []

theorem checked818 : fastSearch 7 11 [1, 2, 0, 6, 5, 3, 7, 4] = out818 := by decide +kernel

def out819 : List Schedule := []

theorem checked819 : fastSearch 7 11 [1, 2, 6, 5, 3, 0, 7, 4] = out819 := by decide +kernel

end MarkedDeterminantCoverage7
