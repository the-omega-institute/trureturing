/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction42
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction42.checked840
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out840 : List Schedule := []

theorem checked840 : fastSearch 7 9 [5, 1, 0, 6, 2, 4, 3, 7] = out840 := by decide +kernel

def out841 : List Schedule := []

theorem checked841 : fastSearch 7 9 [1, 5, 6, 0, 2, 4, 3, 7] = out841 := by decide +kernel

def out842 : List Schedule := []

theorem checked842 : fastSearch 7 9 [1, 5, 0, 6, 4, 3, 2, 7] = out842 := by decide +kernel

def out843 : List Schedule := []

theorem checked843 : fastSearch 7 9 [5, 1, 6, 0, 4, 3, 2, 7] = out843 := by decide +kernel

def out844 : List Schedule := []

theorem checked844 : fastSearch 7 9 [5, 1, 6, 0, 3, 2, 7, 4] = out844 := by decide +kernel

def out845 : List Schedule := []

theorem checked845 : fastSearch 7 9 [5, 1, 6, 0, 2, 7, 4, 3] = out845 := by decide +kernel

def out846 : List Schedule := []

theorem checked846 : fastSearch 7 9 [5, 1, 0, 6, 7, 4, 3, 2] = out846 := by decide +kernel

def out847 : List Schedule := []

theorem checked847 : fastSearch 7 9 [1, 5, 6, 0, 7, 4, 3, 2] = out847 := by decide +kernel

def out848 : List Schedule := []

theorem checked848 : fastSearch 7 9 [5, 1, 6, 0, 7, 4, 3, 2] = out848 := by decide +kernel

theorem next849 : fastNext 7 [1, 5, 0, 6, 2, 3, 4, 7] = [[[1, 5], [0, 6], [2], [3], [4], [7]], [[1, 5], [0], [6], [2, 3], [4], [7]], [[1], [5], [0, 6], [2, 3], [4], [7]], [[1, 5], [0], [6], [2], [3, 4], [7]], [[1], [5], [0, 6], [2], [3, 4], [7]], [[1], [5], [0], [6], [2, 3, 4], [7]], [[1, 5], [0, 6], [2, 3, 4], [7]], [[1, 5], [0, 6], [2, 3], [4, 7]], [[1, 5], [0, 6], [2], [3, 4, 7]], [[1, 5], [0], [6], [2, 3, 4, 7]], [[1], [5], [0, 6], [2, 3, 4, 7]], [[1, 5], [0, 6], [2, 3, 4, 7]]] := by decide +kernel

def out850 : List Schedule := []

theorem checked850 : fastSearch 7 10 [1, 5, 0, 2, 6, 4, 3, 7] = out850 := by decide +kernel

def out851 : List Schedule := []

theorem checked851 : fastSearch 7 10 [1, 0, 5, 6, 2, 4, 3, 7] = out851 := by decide +kernel

def out852 : List Schedule := []

theorem checked852 : fastSearch 7 10 [1, 5, 0, 6, 2, 7, 4, 3] = out852 := by decide +kernel

theorem next853 : fastNext 7 [1, 0, 5, 2, 6, 3, 4, 7] = [[[1], [0, 5], [2, 6], [3], [4], [7]], [[1], [0, 5], [2], [6], [3, 4], [7]], [[1], [0], [5], [2, 6], [3, 4], [7]], [[1], [0, 5], [2, 6], [3, 4, 7]]] := by decide +kernel

def out854 : List Schedule := []

theorem checked854 : fastSearch 7 11 [1, 5, 2, 0, 3, 6, 7, 4] = out854 := by decide +kernel

theorem next855 : fastNext 7 [1, 0, 2, 5, 3, 6, 4, 7] = [[[1], [0, 2, 5], [3], [6], [4], [7]], [[1], [0, 2], [5], [3, 6], [4], [7]], [[1], [0], [2, 5], [3, 6], [4], [7]], [[1], [0, 2, 5], [3], [6], [4, 7]]] := by decide +kernel

def out856 : List Schedule := []

theorem checked856 : fastSearch 7 12 [1, 3, 2, 0, 5, 4, 7, 6] = out856 := by decide +kernel

def out857 : List Schedule := []

theorem checked857 : fastSearch 7 12 [1, 0, 5, 3, 2, 4, 7, 6] = out857 := by decide +kernel

def out858 : List Schedule := []

theorem checked858 : fastSearch 7 12 [1, 5, 3, 2, 0, 4, 7, 6] = out858 := by decide +kernel

def out859 : List Schedule := []

theorem checked859 : fastSearch 7 12 [1, 3, 2, 0, 5, 7, 6, 4] = out859 := by decide +kernel

end MarkedDeterminantCoverage7
