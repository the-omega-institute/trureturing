/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction42
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction42.checked840
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out840 : List Schedule := []

theorem checked840 : fastSearch 0 9 [0, 3, 6, 4, 1, 5, 7, 2] = out840 := by decide +kernel

def out841 : List Schedule := []

theorem checked841 : fastSearch 0 9 [6, 4, 3, 0, 1, 5, 7, 2] = out841 := by decide +kernel

def out842 : List Schedule := []

theorem checked842 : fastSearch 0 9 [0, 3, 4, 6, 5, 1, 7, 2] = out842 := by decide +kernel

def out843 : List Schedule := []

theorem checked843 : fastSearch 0 9 [4, 3, 0, 6, 5, 1, 7, 2] = out843 := by decide +kernel

def out844 : List Schedule := []

theorem checked844 : fastSearch 0 9 [3, 0, 6, 4, 5, 1, 7, 2] = out844 := by decide +kernel

def out845 : List Schedule := []

theorem checked845 : fastSearch 0 9 [0, 6, 4, 3, 5, 1, 7, 2] = out845 := by decide +kernel

def out846 : List Schedule := []

theorem checked846 : fastSearch 0 9 [6, 4, 3, 0, 5, 1, 7, 2] = out846 := by decide +kernel

theorem next847 : fastNext 0 [0, 3, 4, 6, 1, 5, 2, 7] = [[[0], [3, 4, 6], [1], [5], [2], [7]], [[0], [3, 4], [6], [1, 5], [2], [7]], [[0], [3], [4, 6], [1, 5], [2], [7]], [[0, 3, 4, 6], [1, 5], [2], [7]], [[0], [3, 4], [6], [1], [5], [2, 7]], [[0], [3], [4, 6], [1], [5], [2, 7]], [[0, 3, 4, 6], [1], [5], [2, 7]], [[0], [3], [4], [6], [1, 5], [2, 7]], [[0, 3, 4], [6], [1, 5], [2, 7]], [[0, 3], [4, 6], [1, 5], [2, 7]], [[0], [3, 4, 6], [1, 5], [2, 7]], [[0, 3, 4, 6], [1, 5], [2, 7]]] := by decide +kernel

def out848 : List Schedule := []

theorem checked848 : fastSearch 0 10 [4, 3, 0, 6, 1, 5, 2, 7] = out848 := by decide +kernel

def out849 : List Schedule := []

theorem checked849 : fastSearch 0 10 [0, 4, 3, 1, 6, 2, 7, 5] = out849 := by decide +kernel

def out850 : List Schedule := []

theorem checked850 : fastSearch 0 9 [0, 6, 4, 3, 1, 2, 7, 5] = out850 := by decide +kernel

def out851 : List Schedule := []

theorem checked851 : fastSearch 0 9 [0, 4, 3, 6, 2, 1, 7, 5] = out851 := by decide +kernel

def out852 : List Schedule := []

theorem checked852 : fastSearch 0 9 [0, 3, 6, 4, 2, 1, 7, 5] = out852 := by decide +kernel

def out853 : List Schedule := []

theorem checked853 : fastSearch 0 9 [6, 4, 3, 0, 2, 1, 7, 5] = out853 := by decide +kernel

def out854 : List Schedule := []

theorem checked854 : fastSearch 0 9 [0, 4, 3, 6, 1, 7, 2, 5] = out854 := by decide +kernel

def out855 : List Schedule := []

theorem checked855 : fastSearch 0 9 [0, 3, 6, 4, 1, 7, 2, 5] = out855 := by decide +kernel

def out856 : List Schedule := []

theorem checked856 : fastSearch 0 9 [6, 4, 3, 0, 1, 7, 2, 5] = out856 := by decide +kernel

def out857 : List Schedule := []

theorem checked857 : fastSearch 0 9 [0, 3, 4, 6, 7, 2, 1, 5] = out857 := by decide +kernel

def out858 : List Schedule := []

theorem checked858 : fastSearch 0 9 [3, 0, 4, 6, 7, 2, 1, 5] = out858 := by decide +kernel

def out859 : List Schedule := []

theorem checked859 : fastSearch 0 9 [4, 3, 0, 6, 7, 2, 1, 5] = out859 := by decide +kernel

end MarkedDeterminantCoverage0
