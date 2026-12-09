/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction40
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction40.checked800
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out800 : List Schedule := []

theorem checked800 : fastSearch 3 9 [7, 2, 1, 3, 6, 4, 0, 5] = out800 := by decide +kernel

theorem next801 : fastNext 3 [1, 2, 7, 3, 0, 4, 6, 5] = [[[1, 2, 7], [3], [0], [4], [6], [5]], [[1, 2], [7], [3], [0, 4], [6], [5]], [[1], [2, 7], [3], [0, 4], [6], [5]], [[1, 2], [7], [3], [0], [4, 6], [5]], [[1], [2, 7], [3], [0], [4, 6], [5]], [[1], [2], [7], [3], [0, 4, 6], [5]], [[1, 2, 7], [3], [0, 4, 6], [5]]] := by decide +kernel

def out802 : List Schedule := []

theorem checked802 : fastSearch 3 10 [2, 1, 7, 3, 0, 6, 4, 5] = out802 := by decide +kernel

theorem next803 : fastNext 3 [1, 2, 0, 3, 7, 4, 6, 5] = [[[1], [2], [0, 3, 7], [4], [6], [5]], [[1, 2], [0], [3], [7], [4, 6], [5]], [[1, 2], [0, 3, 7], [4, 6], [5]]] := by decide +kernel

def out804 : List Schedule := []

theorem checked804 : fastSearch 3 11 [2, 1, 3, 0, 7, 4, 6, 5] = out804 := by decide +kernel

def out805 : List Schedule := []

theorem checked805 : fastSearch 3 11 [2, 1, 0, 7, 4, 3, 6, 5] = out805 := by decide +kernel

def out806 : List Schedule := [[[[1], [2, 7], [4], [3], [0, 6], [5]], [[1], [7], [2, 4], [3], [6], [0, 5]], [[1], [7], [4], [2, 3, 6], [5], [0]], [[1, 7], [4], [6], [3], [2, 5], [0]], [[7], [1, 4, 6], [3], [5], [2], [0]], [[7], [6], [4], [1, 3, 5], [2], [0]], [[7], [6], [4, 5], [3], [1, 2], [0]]]]

theorem checked806 : fastSearch 3 11 [1, 2, 7, 4, 3, 0, 6, 5] = out806 := by decide +kernel

def out807 : List Schedule := []

theorem checked807 : fastSearch 3 11 [2, 1, 7, 4, 3, 0, 6, 5] = out807 := by decide +kernel

theorem next808 : fastNext 3 [1, 2, 0, 3, 4, 7, 5, 6] = [[[1], [2], [0, 3, 4], [7], [5], [6]], [[1, 2], [0], [3], [4, 7], [5], [6]], [[1, 2], [0, 3, 4, 7], [5], [6]], [[1, 2], [0], [3], [4], [7], [5, 6]], [[1, 2], [0, 3, 4], [7], [5, 6]], [[1], [2], [0], [3], [4, 7], [5, 6]], [[1, 2], [0, 3], [4, 7], [5, 6]], [[1, 2], [0], [3, 4, 7], [5, 6]], [[1], [2], [0, 3, 4, 7], [5, 6]], [[1, 2], [0, 3, 4, 7], [5, 6]]] := by decide +kernel

def out809 : List Schedule := []

theorem checked809 : fastSearch 3 12 [1, 4, 3, 2, 0, 7, 5, 6] = out809 := by decide +kernel

def out810 : List Schedule := [[[[1], [0, 7], [3], [2, 5], [4], [6]], [[1], [7], [0, 3, 5], [2], [4], [6]], [[1, 7], [5], [3], [0], [2, 4], [6]], [[7], [1], [5], [3], [0, 4], [2, 6]], [[7], [1, 5], [3], [4], [0, 6], [2]], [[7], [5], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[1], [0, 7], [3], [2, 5], [4], [6]], [[1, 7], [0], [3], [5], [2, 4], [6]], [[7], [1], [0, 3, 5], [4], [2], [6]], [[7], [1], [5], [3], [0, 4], [2, 6]], [[7], [1, 5], [3], [4], [0, 6], [2]], [[7], [5], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[1], [0, 7], [3], [2, 5], [4], [6]], [[1, 7], [0, 3, 5], [2, 4], [6]], [[7], [1], [5], [3], [0, 4], [2, 6]], [[7], [1, 5], [3], [4], [0, 6], [2]], [[7], [5], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[1], [0, 7], [3], [2, 5], [4], [6]], [[1], [7], [0], [3, 5], [2, 4, 6]], [[1, 7], [0, 5], [3], [6], [4], [2]], [[7], [1], [5], [0, 3, 6], [4], [2]], [[7], [1, 5], [6], [3], [0, 4], [2]], [[7], [5], [1, 6], [3], [4], [0, 2]], [[7], [5], [6], [1, 3, 4], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]]]

theorem checked810 : fastSearch 3 11 [1, 0, 7, 3, 2, 5, 4, 6] = out810 := by decide +kernel

def out811 : List Schedule := []

theorem checked811 : fastSearch 3 11 [1, 7, 3, 2, 0, 5, 6, 4] = out811 := by decide +kernel

theorem next812 : fastNext 3 [1, 0, 2, 3, 7, 5, 4, 6] = [[[1], [0], [2, 3, 7], [5], [4], [6]], [[1], [0, 2], [3], [7], [5], [4, 6]], [[1], [0, 2, 3, 7], [5], [4, 6]]] := by decide +kernel

def out813 : List Schedule := []

theorem checked813 : fastSearch 3 12 [1, 0, 3, 2, 7, 5, 4, 6] = out813 := by decide +kernel

def out814 : List Schedule := []

theorem checked814 : fastSearch 3 12 [1, 3, 2, 0, 7, 5, 4, 6] = out814 := by decide +kernel

def out815 : List Schedule := []

theorem checked815 : fastSearch 3 12 [1, 2, 0, 7, 5, 4, 3, 6] = out815 := by decide +kernel

def out816 : List Schedule := []

theorem checked816 : fastSearch 3 12 [1, 0, 7, 5, 4, 3, 2, 6] = out816 := by decide +kernel

def out817 : List Schedule := []

theorem checked817 : fastSearch 3 12 [1, 7, 5, 4, 3, 2, 0, 6] = out817 := by decide +kernel

theorem next818 : fastNext 3 [1, 0, 2, 3, 4, 5, 7, 6] = [[[1], [0], [2, 3, 4], [5], [7], [6]], [[1], [0, 2], [3], [4, 5], [7], [6]], [[1], [0, 2, 3, 4, 5], [7], [6]], [[1], [0, 2], [3], [4], [5, 7], [6]], [[1], [0, 2, 3, 4], [5, 7], [6]], [[1], [0], [2], [3], [4, 5, 7], [6]], [[1], [0], [2, 3], [4, 5, 7], [6]], [[1], [0, 2, 3], [4, 5, 7], [6]], [[1], [0, 2], [3, 4, 5, 7], [6]], [[1], [0], [2, 3, 4, 5, 7], [6]], [[1], [0, 2, 3, 4, 5, 7], [6]]] := by decide +kernel

def out819 : List Schedule := [[[[4], [2], [0], [3], [1, 5, 7], [6]], [[4], [2], [0, 3, 7], [5], [1], [6]], [[4], [2, 7], [3], [0, 5], [1], [6]], [[4], [7], [2], [3, 5], [0, 1, 6]], [[4, 7], [2, 5], [3], [6], [1], [0]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]]]

theorem checked819 : fastSearch 3 11 [4, 2, 0, 3, 1, 5, 7, 6] = out819 := by decide +kernel

end MarkedDeterminantCoverage3
