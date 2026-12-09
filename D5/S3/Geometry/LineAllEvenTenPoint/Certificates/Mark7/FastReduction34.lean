/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction34
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction34.checked680
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out680 : List Schedule := []

theorem checked680 : fastSearch 7 10 [4, 1, 0, 3, 6, 5, 2, 7] = out680 := by decide +kernel

def out681 : List Schedule := []

theorem checked681 : fastSearch 7 10 [1, 4, 3, 0, 6, 5, 2, 7] = out681 := by decide +kernel

def out682 : List Schedule := []

theorem checked682 : fastSearch 7 10 [1, 4, 0, 6, 5, 3, 2, 7] = out682 := by decide +kernel

def out683 : List Schedule := []

theorem checked683 : fastSearch 7 10 [1, 4, 5, 3, 0, 6, 7, 2] = out683 := by decide +kernel

def out684 : List Schedule := []

theorem checked684 : fastSearch 7 10 [4, 1, 3, 0, 6, 5, 7, 2] = out684 := by decide +kernel

def out685 : List Schedule := []

theorem checked685 : fastSearch 7 10 [1, 4, 0, 6, 5, 3, 7, 2] = out685 := by decide +kernel

def out686 : List Schedule := []

theorem checked686 : fastSearch 7 10 [1, 4, 6, 5, 3, 0, 7, 2] = out686 := by decide +kernel

def out687 : List Schedule := []

theorem checked687 : fastSearch 7 10 [4, 1, 6, 5, 3, 0, 7, 2] = out687 := by decide +kernel

theorem next688 : fastNext 7 [1, 4, 0, 3, 5, 6, 2, 7] = [[[1, 4], [0, 3], [5], [6], [2], [7]], [[1, 4], [0], [3, 5], [6], [2], [7]], [[1], [4], [0, 3, 5], [6], [2], [7]], [[1, 4], [0], [3], [5, 6], [2], [7]], [[1], [4], [0, 3], [5, 6], [2], [7]], [[1], [4], [0], [3, 5, 6], [2], [7]], [[1], [4], [0, 3, 5], [6], [2, 7]], [[1, 4], [0, 3], [5, 6], [2, 7]], [[1], [4], [0], [3, 5, 6], [2, 7]], [[1], [4], [0, 3, 5, 6], [2, 7]], [[1, 4], [0, 3, 5, 6], [2, 7]]] := by decide +kernel

def out689 : List Schedule := []

theorem checked689 : fastSearch 7 11 [1, 0, 4, 5, 3, 6, 2, 7] = out689 := by decide +kernel

def out690 : List Schedule := []

theorem checked690 : fastSearch 7 11 [1, 4, 0, 5, 3, 7, 6, 2] = out690 := by decide +kernel

theorem next691 : fastNext 7 [1, 0, 4, 3, 5, 2, 6, 7] = [[[1], [0, 4], [3, 5], [2], [6], [7]], [[1], [0, 4], [3], [5], [2, 6], [7]], [[1], [0], [4], [3, 5], [2, 6], [7]], [[1], [0, 4], [3, 5], [2, 6, 7]]] := by decide +kernel

def out692 : List Schedule := []

theorem checked692 : fastSearch 7 11 [4, 0, 3, 1, 5, 2, 6, 7] = out692 := by decide +kernel

def out693 : List Schedule := []

theorem checked693 : fastSearch 7 11 [4, 0, 1, 5, 3, 2, 6, 7] = out693 := by decide +kernel

def out694 : List Schedule := []

theorem checked694 : fastSearch 7 11 [0, 4, 5, 3, 1, 2, 6, 7] = out694 := by decide +kernel

def out695 : List Schedule := []

theorem checked695 : fastSearch 7 11 [4, 0, 1, 3, 5, 6, 2, 7] = out695 := by decide +kernel

def out696 : List Schedule := []

theorem checked696 : fastSearch 7 11 [0, 4, 3, 1, 5, 6, 2, 7] = out696 := by decide +kernel

def out697 : List Schedule := []

theorem checked697 : fastSearch 7 11 [0, 4, 1, 5, 3, 6, 2, 7] = out697 := by decide +kernel

def out698 : List Schedule := []

theorem checked698 : fastSearch 7 11 [4, 0, 5, 3, 1, 6, 2, 7] = out698 := by decide +kernel

def out699 : List Schedule := []

theorem checked699 : fastSearch 7 11 [0, 4, 5, 3, 1, 2, 7, 6] = out699 := by decide +kernel

end MarkedDeterminantCoverage7
