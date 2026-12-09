/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction39
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction39.checked780
   digest: Kernel-checked exact fast sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out780 : List Schedule := []

theorem checked780 : fastSearch 4 9 [3, 0, 7, 6, 4, 1, 2, 5] = out780 := by decide +kernel

def out781 : List Schedule := []

theorem checked781 : fastSearch 4 9 [0, 7, 6, 3, 4, 1, 2, 5] = out781 := by decide +kernel

def out782 : List Schedule := []

theorem checked782 : fastSearch 4 9 [3, 0, 6, 7, 4, 2, 1, 5] = out782 := by decide +kernel

def out783 : List Schedule := []

theorem checked783 : fastSearch 4 9 [0, 6, 3, 7, 4, 2, 1, 5] = out783 := by decide +kernel

def out784 : List Schedule := []

theorem checked784 : fastSearch 4 9 [0, 3, 7, 6, 4, 2, 1, 5] = out784 := by decide +kernel

def out785 : List Schedule := []

theorem checked785 : fastSearch 4 9 [0, 3, 7, 6, 4, 1, 5, 2] = out785 := by decide +kernel

def out786 : List Schedule := []

theorem checked786 : fastSearch 4 9 [0, 3, 6, 7, 4, 5, 2, 1] = out786 := by decide +kernel

def out787 : List Schedule := []

theorem checked787 : fastSearch 4 9 [6, 3, 0, 7, 4, 5, 2, 1] = out787 := by decide +kernel

def out788 : List Schedule := []

theorem checked788 : fastSearch 4 9 [3, 0, 7, 6, 4, 5, 2, 1] = out788 := by decide +kernel

def out789 : List Schedule := []

theorem checked789 : fastSearch 4 9 [0, 7, 6, 3, 4, 5, 2, 1] = out789 := by decide +kernel

def out790 : List Schedule := []

theorem checked790 : fastSearch 4 9 [7, 6, 3, 0, 4, 5, 2, 1] = out790 := by decide +kernel

theorem next791 : fastNext 4 [0, 3, 6, 7, 4, 1, 2, 5] = [[[0, 3, 6], [7], [4], [1], [2], [5]], [[0, 3], [6, 7], [4], [1], [2], [5]], [[0], [3, 6, 7], [4], [1], [2], [5]], [[0, 3], [6], [7], [4], [1, 2], [5]], [[0], [3, 6], [7], [4], [1, 2], [5]], [[0], [3], [6, 7], [4], [1, 2], [5]], [[0, 3], [6], [7], [4], [1], [2, 5]], [[0], [3, 6], [7], [4], [1], [2, 5]], [[0], [3], [6, 7], [4], [1], [2, 5]], [[0], [3], [6], [7], [4], [1, 2, 5]], [[0, 3, 6], [7], [4], [1, 2, 5]], [[0, 3], [6, 7], [4], [1, 2, 5]], [[0], [3, 6, 7], [4], [1, 2, 5]], [[0, 3, 6, 7], [4], [1, 2, 5]]] := by decide +kernel

def out792 : List Schedule := [[[[6], [3], [0, 7], [4], [1], [2, 5]], [[6], [3, 7], [0], [4], [1, 5], [2]], [[6], [7], [3], [0, 4, 5], [1], [2]], [[6, 7], [3, 5], [4], [0], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]]]

theorem checked792 : fastSearch 4 10 [6, 3, 0, 7, 4, 1, 2, 5] = out792 := by decide +kernel

def out793 : List Schedule := []

theorem checked793 : fastSearch 4 10 [3, 0, 6, 1, 4, 7, 5, 2] = out793 := by decide +kernel

def out794 : List Schedule := []

theorem checked794 : fastSearch 4 10 [3, 0, 6, 7, 4, 1, 5, 2] = out794 := by decide +kernel

def out795 : List Schedule := [[[[0, 6], [3, 7], [4], [1], [5], [2]], [[6], [0, 7], [3], [4], [1, 5], [2]], [[6, 7], [0, 3, 4, 5], [1], [2]], [[7], [6], [5], [4], [3], [0, 1, 2]]], [[[0, 6], [3], [7], [4], [1, 5], [2]], [[6], [0, 3, 7], [4], [5], [1], [2]], [[6], [7], [3], [0, 4, 5], [1], [2]], [[6, 7], [3, 5], [4], [0], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]]]

theorem checked795 : fastSearch 4 10 [0, 6, 3, 7, 4, 1, 5, 2] = out795 := by decide +kernel

def out796 : List Schedule := []

theorem checked796 : fastSearch 4 10 [6, 3, 0, 7, 4, 1, 5, 2] = out796 := by decide +kernel

theorem next797 : fastNext 4 [0, 3, 6, 1, 4, 7, 2, 5] = [[[0, 3, 6], [1], [4], [7], [2], [5]], [[0, 3, 6], [1, 4], [7], [2], [5]], [[0, 3, 6], [1], [4, 7], [2], [5]], [[0], [3], [6], [1, 4, 7], [2], [5]], [[0, 3, 6], [1, 4, 7], [2], [5]], [[0, 3], [6], [1], [4], [7], [2, 5]], [[0], [3, 6], [1], [4], [7], [2, 5]], [[0, 3], [6], [1, 4, 7], [2, 5]], [[0], [3, 6], [1, 4, 7], [2, 5]], [[0, 3, 6], [1, 4, 7], [2, 5]]] := by decide +kernel

theorem next798 : fastNext 4 [0, 3, 1, 6, 4, 2, 7, 5] = [[[0, 3], [1, 6], [4], [2], [7], [5]], [[0, 3], [1], [6], [4], [2, 7], [5]], [[0], [3], [1, 6], [4], [2, 7], [5]]] := by decide +kernel

def out799 : List Schedule := [[[[3], [1], [0, 6], [4], [2, 7], [5]], [[3], [1], [6], [0, 4, 7], [2], [5]], [[3], [1, 6, 7], [4], [0], [2], [5]], [[3], [7], [6], [1, 4], [0, 2, 5]], [[3, 7], [6], [4], [1, 5], [2], [0]], [[7], [3, 6], [4], [5], [1, 2], [0]], [[7], [6], [3, 4, 5], [2], [1], [0]]], [[[3], [1], [0, 6], [4], [2, 7], [5]], [[3], [1], [6], [0, 4, 7], [2], [5]], [[3], [1, 6], [7], [4], [0, 2], [5]], [[3], [6], [1, 7], [4], [2], [0, 5]], [[3, 6, 7], [1, 4], [2], [5], [0]], [[7], [6], [3], [4], [1, 2, 5], [0]], [[7], [6], [3, 4, 5], [2], [1], [0]]]]

theorem checked799 : fastSearch 4 12 [3, 1, 0, 6, 4, 2, 7, 5] = out799 := by decide +kernel

end MarkedDeterminantCoverage4
