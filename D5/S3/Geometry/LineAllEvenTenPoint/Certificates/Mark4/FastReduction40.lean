/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction40
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction40.next800
   digest: Kernel-checked exact fast sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next800 : fastNext 4 [0, 1, 3, 2, 4, 6, 5, 7] = [[[0, 1, 3], [2], [4], [6], [5], [7]], [[0, 1, 3], [2, 4], [6], [5], [7]], [[0, 1, 3], [2], [4, 6], [5], [7]], [[0], [1], [3], [2, 4, 6], [5], [7]], [[0, 1, 3], [2, 4, 6], [5], [7]], [[0, 1], [3], [2], [4], [6], [5, 7]], [[0], [1, 3], [2], [4], [6], [5, 7]], [[0, 1], [3], [2, 4, 6], [5, 7]], [[0], [1, 3], [2, 4, 6], [5, 7]], [[0, 1, 3], [2, 4, 6], [5, 7]]] := by decide +kernel

def out801 : List Schedule := []

theorem checked801 : fastSearch 4 13 [1, 0, 4, 3, 2, 6, 5, 7] = out801 := by decide +kernel

def out802 : List Schedule := []

theorem checked802 : fastSearch 4 13 [0, 4, 3, 2, 1, 6, 5, 7] = out802 := by decide +kernel

def out803 : List Schedule := []

theorem checked803 : fastSearch 4 13 [4, 3, 2, 1, 0, 6, 5, 7] = out803 := by decide +kernel

def out804 : List Schedule := []

theorem checked804 : fastSearch 4 13 [2, 1, 0, 3, 6, 5, 4, 7] = out804 := by decide +kernel

def out805 : List Schedule := []

theorem checked805 : fastSearch 4 11 [3, 1, 6, 0, 2, 5, 4, 7] = out805 := by decide +kernel

def out806 : List Schedule := []

theorem checked806 : fastSearch 4 11 [3, 1, 0, 6, 5, 2, 4, 7] = out806 := by decide +kernel

def out807 : List Schedule := []

theorem checked807 : fastSearch 4 11 [1, 3, 6, 0, 5, 2, 4, 7] = out807 := by decide +kernel

def out808 : List Schedule := []

theorem checked808 : fastSearch 4 11 [3, 1, 6, 0, 5, 2, 7, 4] = out808 := by decide +kernel

theorem next809 : fastNext 4 [1, 3, 0, 6, 2, 5, 4, 7] = [[[1, 3], [0, 6], [2], [5], [4], [7]], [[1, 3], [0], [6], [2, 5], [4], [7]], [[1], [3], [0, 6], [2, 5], [4], [7]], [[1, 3], [0, 6], [2, 5], [4, 7]]] := by decide +kernel

theorem next810 : fastNext 4 [1, 0, 3, 2, 6, 5, 4, 7] = [[[1], [0, 3], [2, 6], [5], [4], [7]]] := by decide +kernel

def out811 : List Schedule := []

theorem checked811 : fastSearch 4 13 [0, 3, 2, 1, 6, 5, 4, 7] = out811 := by decide +kernel

def out812 : List Schedule := []

theorem checked812 : fastSearch 4 13 [3, 2, 1, 0, 6, 5, 4, 7] = out812 := by decide +kernel

def out813 : List Schedule := []

theorem checked813 : fastSearch 4 13 [1, 0, 2, 6, 5, 4, 3, 7] = out813 := by decide +kernel

def out814 : List Schedule := [[[[0, 2], [1, 6], [5], [4], [3], [7]], [[2], [0, 6], [1, 5], [4], [3], [7]], [[2], [6], [0, 5], [1], [4], [3, 7]], [[2], [6], [5], [0], [1, 4, 7], [3]], [[2, 6], [5], [0, 7], [4], [1], [3]], [[6], [2, 5, 7], [0, 4], [1], [3]], [[6], [7], [5], [2, 4], [0, 1, 3]], [[6, 7], [5], [4], [2, 3], [1], [0]]]]

theorem checked814 : fastSearch 4 13 [0, 2, 1, 6, 5, 4, 3, 7] = out814 := by decide +kernel

def out815 : List Schedule := []

theorem checked815 : fastSearch 4 13 [2, 1, 0, 6, 5, 4, 3, 7] = out815 := by decide +kernel

def out816 : List Schedule := []

theorem checked816 : fastSearch 4 13 [0, 1, 6, 5, 4, 3, 2, 7] = out816 := by decide +kernel

def out817 : List Schedule := []

theorem checked817 : fastSearch 4 13 [1, 0, 6, 5, 4, 3, 2, 7] = out817 := by decide +kernel

def out818 : List Schedule := []

theorem checked818 : fastSearch 4 13 [0, 6, 5, 4, 3, 2, 1, 7] = out818 := by decide +kernel

def out819 : List Schedule := []

theorem checked819 : fastSearch 4 13 [6, 5, 4, 3, 2, 1, 0, 7] = out819 := by decide +kernel

end MarkedDeterminantCoverage4
