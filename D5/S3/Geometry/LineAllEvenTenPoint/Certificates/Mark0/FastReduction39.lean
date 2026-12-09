/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction39
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction39.checked780
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out780 : List Schedule := []

theorem checked780 : fastSearch 0 10 [0, 2, 6, 3, 4, 7, 1, 5] = out780 := by decide +kernel

def out781 : List Schedule := []

theorem checked781 : fastSearch 0 10 [6, 3, 2, 0, 4, 7, 1, 5] = out781 := by decide +kernel

theorem next782 : fastNext 0 [0, 2, 3, 6, 4, 1, 7, 5] = [[[0], [2, 3, 6], [4], [1], [7], [5]], [[0], [2, 3], [6], [4], [1, 7], [5]], [[0], [2], [3, 6], [4], [1, 7], [5]], [[0, 2, 3, 6], [4], [1, 7], [5]]] := by decide +kernel

def out783 : List Schedule := []

theorem checked783 : fastSearch 0 11 [2, 0, 3, 6, 4, 1, 7, 5] = out783 := by decide +kernel

def out784 : List Schedule := []

theorem checked784 : fastSearch 0 11 [3, 2, 0, 6, 4, 1, 7, 5] = out784 := by decide +kernel

def out785 : List Schedule := []

theorem checked785 : fastSearch 0 11 [0, 3, 2, 1, 4, 7, 6, 5] = out785 := by decide +kernel

def out786 : List Schedule := []

theorem checked786 : fastSearch 0 11 [0, 2, 3, 4, 1, 7, 6, 5] = out786 := by decide +kernel

def out787 : List Schedule := []

theorem checked787 : fastSearch 0 11 [3, 2, 0, 4, 1, 7, 6, 5] = out787 := by decide +kernel

def out788 : List Schedule := []

theorem checked788 : fastSearch 0 11 [0, 2, 3, 1, 7, 6, 4, 5] = out788 := by decide +kernel

def out789 : List Schedule := []

theorem checked789 : fastSearch 0 11 [2, 0, 3, 1, 7, 6, 4, 5] = out789 := by decide +kernel

def out790 : List Schedule := []

theorem checked790 : fastSearch 0 11 [3, 2, 0, 1, 7, 6, 4, 5] = out790 := by decide +kernel

def out791 : List Schedule := []

theorem checked791 : fastSearch 0 11 [2, 0, 3, 7, 6, 4, 1, 5] = out791 := by decide +kernel

def out792 : List Schedule := []

theorem checked792 : fastSearch 0 11 [3, 2, 0, 7, 6, 4, 1, 5] = out792 := by decide +kernel

theorem next793 : fastNext 0 [0, 2, 3, 1, 4, 6, 7, 5] = [[[0], [2, 3], [1, 4], [6], [7], [5]], [[0], [2, 3], [1], [4, 6], [7], [5]], [[0], [2], [3], [1, 4, 6], [7], [5]], [[0, 2], [3], [1, 4, 6], [7], [5]], [[0, 2, 3], [1, 4, 6], [7], [5]], [[0], [2, 3], [1], [4], [6, 7], [5]], [[0], [2], [3], [1, 4], [6, 7], [5]], [[0, 2, 3], [1, 4], [6, 7], [5]], [[0], [2], [3], [1], [4, 6, 7], [5]], [[0, 2], [3], [1], [4, 6, 7], [5]], [[0, 2, 3], [1], [4, 6, 7], [5]], [[0, 2], [3], [1, 4, 6, 7], [5]], [[0, 2, 3], [1, 4, 6, 7], [5]]] := by decide +kernel

def out794 : List Schedule := []

theorem checked794 : fastSearch 0 11 [0, 2, 4, 1, 3, 7, 6, 5] = out794 := by decide +kernel

def out795 : List Schedule := []

theorem checked795 : fastSearch 0 11 [0, 2, 1, 4, 7, 6, 3, 5] = out795 := by decide +kernel

def out796 : List Schedule := []

theorem checked796 : fastSearch 0 11 [2, 0, 1, 4, 7, 6, 3, 5] = out796 := by decide +kernel

theorem next797 : fastNext 0 [0, 2, 1, 4, 3, 6, 7, 5] = [[[0], [2], [1, 4], [3, 6], [7], [5]], [[0], [2], [1, 4], [3], [6, 7], [5]], [[0], [2], [1], [4], [3, 6, 7], [5]], [[0, 2], [1], [4], [3, 6, 7], [5]]] := by decide +kernel

def out798 : List Schedule := []

theorem checked798 : fastSearch 0 11 [0, 2, 6, 3, 1, 4, 7, 5] = out798 := by decide +kernel

def out799 : List Schedule := []

theorem checked799 : fastSearch 0 11 [2, 0, 6, 3, 1, 4, 7, 5] = out799 := by decide +kernel

end MarkedDeterminantCoverage0
