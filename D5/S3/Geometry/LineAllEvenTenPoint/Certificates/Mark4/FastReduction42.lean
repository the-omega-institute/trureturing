/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction42
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction42.checked840
   digest: Kernel-checked exact fast sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out840 : List Schedule := []

theorem checked840 : fastSearch 4 10 [1, 2, 0, 7, 4, 6, 5, 3] = out840 := by decide +kernel

def out841 : List Schedule := []

theorem checked841 : fastSearch 4 10 [2, 1, 7, 0, 4, 6, 5, 3] = out841 := by decide +kernel

theorem next842 : fastNext 4 [1, 2, 0, 7, 4, 3, 5, 6] = [[[1, 2], [0, 7], [4], [3], [5], [6]], [[1, 2], [0], [7], [4], [3, 5], [6]], [[1], [2], [0, 7], [4], [3, 5], [6]], [[1, 2], [0], [7], [4], [3], [5, 6]], [[1], [2], [0, 7], [4], [3], [5, 6]], [[1], [2], [0], [7], [4], [3, 5, 6]], [[1, 2], [0, 7], [4], [3, 5, 6]]] := by decide +kernel

def out843 : List Schedule := [[[[2], [1, 7], [4], [3], [0, 5], [6]], [[2, 7], [1], [4], [3, 5], [0], [6]], [[7], [2], [1, 4, 5], [3], [0], [6]], [[7], [2, 5], [4], [1], [3], [0, 6]], [[7], [5], [2], [4], [1, 3, 6], [0]], [[7], [5], [2, 4, 6], [3], [1], [0]], [[7], [5, 6], [4], [2, 3], [1], [0]]]]

theorem checked843 : fastSearch 4 11 [2, 1, 7, 4, 3, 0, 5, 6] = out843 := by decide +kernel

def out844 : List Schedule := []

theorem checked844 : fastSearch 4 11 [2, 1, 3, 0, 7, 4, 6, 5] = out844 := by decide +kernel

def out845 : List Schedule := []

theorem checked845 : fastSearch 4 11 [2, 1, 0, 7, 4, 3, 6, 5] = out845 := by decide +kernel

def out846 : List Schedule := [[[[1], [2, 7], [4], [3], [0, 6], [5]], [[1], [7], [2], [4], [3, 6], [0, 5]], [[1], [7], [2, 4, 6], [3], [5], [0]], [[1, 7], [6], [4], [2], [3, 5], [0]], [[7], [1, 6], [4], [2, 5], [3], [0]], [[7], [6], [1, 4, 5], [2], [3], [0]], [[7], [6], [5], [4], [1, 2, 3], [0]]], [[[1], [2, 7], [4], [3], [0, 6], [5]], [[1], [7], [2], [4], [3, 6], [0, 5]], [[1, 7], [2], [4], [6], [3, 5], [0]], [[7], [1], [2, 4, 6], [5], [3], [0]], [[7], [1, 6], [4], [2, 5], [3], [0]], [[7], [6], [1, 4, 5], [2], [3], [0]], [[7], [6], [5], [4], [1, 2, 3], [0]]], [[[1], [2, 7], [4], [3], [0, 6], [5]], [[1], [7], [2], [4], [3, 6], [0, 5]], [[1, 7], [2, 4, 6], [3, 5], [0]], [[7], [1, 6], [4], [2, 5], [3], [0]], [[7], [6], [1, 4, 5], [2], [3], [0]], [[7], [6], [5], [4], [1, 2, 3], [0]]]]

theorem checked846 : fastSearch 4 11 [1, 2, 7, 4, 3, 0, 6, 5] = out846 := by decide +kernel

def out847 : List Schedule := []

theorem checked847 : fastSearch 4 11 [2, 1, 7, 4, 3, 0, 6, 5] = out847 := by decide +kernel

theorem next848 : fastNext 4 [1, 2, 0, 3, 4, 7, 5, 6] = [[[1, 2], [0, 3], [4], [7], [5], [6]], [[1], [2], [0], [3, 4, 7], [5], [6]], [[1, 2], [0, 3, 4, 7], [5], [6]], [[1, 2], [0], [3], [4], [7], [5, 6]], [[1], [2], [0, 3], [4], [7], [5, 6]], [[1, 2], [0, 3, 4], [7], [5, 6]], [[1, 2], [0, 3], [4, 7], [5, 6]], [[1, 2], [0], [3, 4, 7], [5, 6]], [[1], [2], [0, 3, 4, 7], [5, 6]], [[1, 2], [0, 3, 4, 7], [5, 6]]] := by decide +kernel

def out849 : List Schedule := [[[[1, 7], [3], [0], [4], [2, 5], [6]], [[7], [1], [3], [0, 4, 5], [2], [6]], [[7], [1], [3, 5], [4], [0], [2, 6]], [[7], [1, 5], [3], [4], [0, 6], [2]], [[7], [5], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[1], [7], [3], [0, 4], [2, 5, 6]], [[1, 7], [3], [4], [0, 6], [5], [2]], [[7], [1, 3], [4], [6], [0, 5], [2]], [[7], [3], [1, 4, 6], [5], [0], [2]], [[7], [3], [6], [4], [1, 5], [0, 2]], [[7], [3, 6], [4], [5], [1, 2], [0]], [[7], [6], [3, 4, 5], [2], [1], [0]]]]

theorem checked849 : fastSearch 4 10 [1, 7, 3, 0, 4, 2, 5, 6] = out849 := by decide +kernel

def out850 : List Schedule := [[[[1], [3], [0, 7], [4], [5], [2, 6]], [[1, 3, 7], [0, 4], [5], [6], [2]], [[7], [3], [1], [4], [0, 5, 6], [2]], [[7], [3], [1, 4, 6], [5], [0], [2]], [[7], [3], [6], [4], [1, 5], [0, 2]], [[7], [3, 6], [4], [5], [1, 2], [0]], [[7], [6], [3, 4, 5], [2], [1], [0]]]]

theorem checked850 : fastSearch 4 10 [1, 3, 0, 7, 4, 5, 2, 6] = out850 := by decide +kernel

def out851 : List Schedule := []

theorem checked851 : fastSearch 4 10 [1, 0, 7, 3, 4, 5, 2, 6] = out851 := by decide +kernel

def out852 : List Schedule := []

theorem checked852 : fastSearch 4 10 [1, 0, 7, 3, 4, 2, 6, 5] = out852 := by decide +kernel

def out853 : List Schedule := []

theorem checked853 : fastSearch 4 10 [1, 0, 3, 7, 4, 6, 5, 2] = out853 := by decide +kernel

def out854 : List Schedule := []

theorem checked854 : fastSearch 4 10 [1, 7, 3, 0, 4, 6, 5, 2] = out854 := by decide +kernel

theorem next855 : fastNext 4 [1, 0, 3, 7, 4, 2, 5, 6] = [[[1], [0, 3, 7], [4], [2], [5], [6]], [[1], [0, 3], [7], [4], [2, 5], [6]], [[1], [0], [3, 7], [4], [2, 5], [6]], [[1], [0, 3], [7], [4], [2], [5, 6]], [[1], [0], [3, 7], [4], [2], [5, 6]], [[1], [0], [3], [7], [4], [2, 5, 6]], [[1], [0, 3, 7], [4], [2, 5, 6]]] := by decide +kernel

def out856 : List Schedule := []

theorem checked856 : fastSearch 4 11 [1, 3, 0, 7, 4, 2, 6, 5] = out856 := by decide +kernel

theorem next857 : fastNext 4 [1, 0, 3, 2, 4, 7, 5, 6] = [[[1], [0], [3], [2, 4, 7], [5], [6]], [[1], [0, 3], [2], [4], [7], [5, 6]], [[1], [0, 3], [2, 4, 7], [5, 6]]] := by decide +kernel

def out858 : List Schedule := []

theorem checked858 : fastSearch 4 12 [1, 4, 3, 2, 0, 7, 5, 6] = out858 := by decide +kernel

def out859 : List Schedule := []

theorem checked859 : fastSearch 4 12 [1, 3, 2, 0, 7, 5, 4, 6] = out859 := by decide +kernel

end MarkedDeterminantCoverage4
