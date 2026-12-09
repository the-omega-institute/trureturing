/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction39
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction39.checked780
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out780 : List Schedule := []

theorem checked780 : fastSearch 7 11 [2, 1, 0, 5, 7, 6, 4, 3] = out780 := by decide +kernel

def out781 : List Schedule := []

theorem checked781 : fastSearch 7 11 [1, 2, 5, 0, 7, 6, 4, 3] = out781 := by decide +kernel

def out782 : List Schedule := []

theorem checked782 : fastSearch 7 11 [2, 1, 5, 0, 7, 6, 4, 3] = out782 := by decide +kernel

theorem next783 : fastNext 7 [1, 2, 0, 5, 3, 4, 6, 7] = [[[1, 2], [0, 5], [3], [4], [6], [7]], [[1, 2], [0], [5], [3, 4], [6], [7]], [[1], [2], [0, 5], [3, 4], [6], [7]], [[1, 2], [0], [5], [3], [4, 6], [7]], [[1], [2], [0, 5], [3], [4, 6], [7]], [[1], [2], [0], [5], [3, 4, 6], [7]], [[1, 2], [0, 5], [3, 4, 6], [7]], [[1, 2], [0, 5], [3, 4], [6, 7]], [[1, 2], [0, 5], [3], [4, 6, 7]], [[1, 2], [0], [5], [3, 4, 6, 7]], [[1], [2], [0, 5], [3, 4, 6, 7]], [[1, 2], [0, 5], [3, 4, 6, 7]]] := by decide +kernel

def out784 : List Schedule := []

theorem checked784 : fastSearch 7 10 [5, 1, 3, 0, 4, 2, 6, 7] = out784 := by decide +kernel

def out785 : List Schedule := []

theorem checked785 : fastSearch 7 10 [5, 1, 0, 4, 3, 2, 6, 7] = out785 := by decide +kernel

def out786 : List Schedule := []

theorem checked786 : fastSearch 7 10 [1, 5, 4, 3, 0, 2, 6, 7] = out786 := by decide +kernel

def out787 : List Schedule := []

theorem checked787 : fastSearch 7 10 [5, 1, 0, 3, 4, 6, 2, 7] = out787 := by decide +kernel

def out788 : List Schedule := []

theorem checked788 : fastSearch 7 10 [1, 5, 3, 0, 4, 6, 2, 7] = out788 := by decide +kernel

def out789 : List Schedule := []

theorem checked789 : fastSearch 7 10 [1, 5, 0, 4, 3, 6, 2, 7] = out789 := by decide +kernel

def out790 : List Schedule := []

theorem checked790 : fastSearch 7 10 [5, 1, 4, 3, 0, 6, 2, 7] = out790 := by decide +kernel

def out791 : List Schedule := []

theorem checked791 : fastSearch 7 10 [1, 5, 4, 3, 0, 2, 7, 6] = out791 := by decide +kernel

def out792 : List Schedule := []

theorem checked792 : fastSearch 7 10 [5, 1, 3, 0, 4, 7, 6, 2] = out792 := by decide +kernel

def out793 : List Schedule := []

theorem checked793 : fastSearch 7 10 [5, 1, 0, 4, 3, 7, 6, 2] = out793 := by decide +kernel

def out794 : List Schedule := []

theorem checked794 : fastSearch 7 10 [1, 5, 4, 3, 0, 7, 6, 2] = out794 := by decide +kernel

def out795 : List Schedule := []

theorem checked795 : fastSearch 7 10 [5, 1, 4, 3, 0, 7, 6, 2] = out795 := by decide +kernel

theorem next796 : fastNext 7 [1, 5, 0, 3, 4, 2, 6, 7] = [[[1, 5], [0, 3], [4], [2], [6], [7]], [[1, 5], [0], [3, 4], [2], [6], [7]], [[1], [5], [0, 3, 4], [2], [6], [7]], [[1, 5], [0], [3], [4], [2, 6], [7]], [[1], [5], [0, 3], [4], [2, 6], [7]], [[1], [5], [0], [3, 4], [2, 6], [7]], [[1, 5], [0, 3, 4], [2, 6], [7]], [[1], [5], [0, 3, 4], [2], [6, 7]], [[1, 5], [0, 3], [4], [2, 6, 7]], [[1, 5], [0], [3, 4], [2, 6, 7]], [[1], [5], [0, 3, 4], [2, 6, 7]], [[1, 5], [0, 3, 4], [2, 6, 7]]] := by decide +kernel

def out797 : List Schedule := []

theorem checked797 : fastSearch 7 10 [5, 1, 3, 0, 2, 6, 4, 7] = out797 := by decide +kernel

def out798 : List Schedule := []

theorem checked798 : fastSearch 7 10 [5, 1, 0, 3, 6, 2, 4, 7] = out798 := by decide +kernel

def out799 : List Schedule := []

theorem checked799 : fastSearch 7 10 [1, 5, 3, 0, 6, 2, 4, 7] = out799 := by decide +kernel

end MarkedDeterminantCoverage7
