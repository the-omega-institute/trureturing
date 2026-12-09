/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction39
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction39.checked780
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out780 : List Schedule := []

theorem checked780 : fastSearch 3 10 [1, 2, 4, 3, 7, 0, 6, 5] = out780 := by decide +kernel

def out781 : List Schedule := []

theorem checked781 : fastSearch 3 10 [4, 2, 1, 3, 7, 0, 6, 5] = out781 := by decide +kernel

theorem next782 : fastNext 3 [1, 2, 4, 3, 0, 7, 5, 6] = [[[1, 2, 4], [3], [0], [7], [5], [6]], [[1, 2], [4], [3], [0, 7], [5], [6]], [[1], [2, 4], [3], [0, 7], [5], [6]], [[1, 2], [4], [3], [0], [7], [5, 6]], [[1], [2, 4], [3], [0], [7], [5, 6]], [[1], [2], [4], [3], [0, 7], [5, 6]], [[1, 2, 4], [3], [0, 7], [5, 6]]] := by decide +kernel

def out783 : List Schedule := []

theorem checked783 : fastSearch 3 9 [2, 7, 1, 3, 4, 0, 5, 6] = out783 := by decide +kernel

def out784 : List Schedule := []

theorem checked784 : fastSearch 3 9 [2, 7, 1, 3, 0, 5, 4, 6] = out784 := by decide +kernel

def out785 : List Schedule := []

theorem checked785 : fastSearch 3 9 [2, 1, 7, 3, 5, 4, 0, 6] = out785 := by decide +kernel

def out786 : List Schedule := []

theorem checked786 : fastSearch 3 9 [2, 7, 1, 3, 0, 4, 6, 5] = out786 := by decide +kernel

def out787 : List Schedule := []

theorem checked787 : fastSearch 3 9 [2, 1, 7, 3, 4, 0, 6, 5] = out787 := by decide +kernel

def out788 : List Schedule := []

theorem checked788 : fastSearch 3 9 [2, 1, 7, 3, 0, 6, 5, 4] = out788 := by decide +kernel

theorem next789 : fastNext 3 [2, 1, 7, 3, 0, 4, 5, 6] = [[[2], [1, 7], [3], [0, 4], [5], [6]], [[2], [1, 7], [3], [0], [4, 5], [6]], [[2], [1], [7], [3], [0, 4, 5], [6]], [[2], [1, 7], [3], [0], [4], [5, 6]], [[2], [1], [7], [3], [0, 4], [5, 6]], [[2], [1], [7], [3], [0], [4, 5, 6]]] := by decide +kernel

def out790 : List Schedule := []

theorem checked790 : fastSearch 3 10 [2, 1, 0, 3, 7, 6, 5, 4] = out790 := by decide +kernel

def out791 : List Schedule := []

theorem checked791 : fastSearch 3 10 [2, 1, 0, 7, 3, 6, 5, 4] = out791 := by decide +kernel

def out792 : List Schedule := []

theorem checked792 : fastSearch 3 10 [2, 1, 7, 3, 0, 6, 5, 4] = out792 := by decide +kernel

theorem next793 : fastNext 3 [2, 1, 0, 3, 7, 4, 5, 6] = [[[2], [1], [0, 3, 7], [4], [5], [6]], [[2], [1], [0], [3], [7], [4, 5, 6]], [[2], [1], [0, 3], [7], [4, 5, 6]], [[2], [1], [0], [3, 7], [4, 5, 6]], [[2], [1], [0, 3, 7], [4, 5, 6]]] := by decide +kernel

def out794 : List Schedule := [[[[2], [1, 7], [4], [3], [0, 5], [6]], [[2, 7], [1, 4], [3], [5], [0], [6]], [[7], [2], [4], [1, 3, 5], [0], [6]], [[7], [2, 4], [5], [3], [1], [0, 6]], [[7], [4], [2, 5], [3], [1, 6], [0]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]], [[[2], [1, 7], [4], [3], [0, 5], [6]], [[2, 7], [1, 4], [3], [5], [0], [6]], [[7], [2, 4], [1], [3], [5], [0, 6]], [[7], [4], [2], [1, 3, 5], [6], [0]], [[7], [4], [2, 5], [3], [1, 6], [0]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]], [[[2], [1, 7], [4], [3], [0, 5], [6]], [[2, 7], [1, 4], [3], [5], [0], [6]], [[7], [2, 4], [1, 3, 5], [0, 6]], [[7], [4], [2, 5], [3], [1, 6], [0]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]]]

theorem checked794 : fastSearch 3 11 [2, 1, 7, 4, 3, 0, 5, 6] = out794 := by decide +kernel

def out795 : List Schedule := []

theorem checked795 : fastSearch 3 9 [7, 2, 1, 3, 0, 4, 6, 5] = out795 := by decide +kernel

def out796 : List Schedule := []

theorem checked796 : fastSearch 3 9 [1, 7, 2, 3, 4, 0, 6, 5] = out796 := by decide +kernel

def out797 : List Schedule := []

theorem checked797 : fastSearch 3 9 [2, 1, 7, 3, 0, 6, 4, 5] = out797 := by decide +kernel

def out798 : List Schedule := [[[[1, 7], [2], [3], [0, 6], [4], [5]], [[7], [1], [2], [3, 6], [0, 4, 5]], [[7], [1, 2, 6], [3], [5], [4], [0]], [[7], [6], [2], [1, 3, 5], [4], [0]], [[7], [6], [2, 5], [3], [1, 4], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]]]

theorem checked798 : fastSearch 3 9 [1, 7, 2, 3, 0, 6, 4, 5] = out798 := by decide +kernel

def out799 : List Schedule := [[[[1, 2, 7], [3, 6], [4], [0], [5]], [[7], [2], [1, 6], [3], [4], [0, 5]], [[7], [2, 6], [1], [3], [4, 5], [0]], [[7], [6], [2], [1, 3, 5], [4], [0]], [[7], [6], [2, 5], [3], [1, 4], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]]]

theorem checked799 : fastSearch 3 9 [1, 2, 7, 3, 6, 4, 0, 5] = out799 := by decide +kernel

end MarkedDeterminantCoverage3
