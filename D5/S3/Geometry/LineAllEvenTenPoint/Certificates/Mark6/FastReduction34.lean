/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction34
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction34.checked680
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out680 : List Schedule := []

theorem checked680 : fastSearch 6 13 [3, 2, 1, 0, 5, 4, 7, 6] = out680 := by decide +kernel

def out681 : List Schedule := []

theorem checked681 : fastSearch 6 10 [5, 1, 4, 0, 2, 3, 7, 6] = out681 := by decide +kernel

def out682 : List Schedule := []

theorem checked682 : fastSearch 6 10 [5, 1, 0, 4, 3, 2, 7, 6] = out682 := by decide +kernel

def out683 : List Schedule := []

theorem checked683 : fastSearch 6 10 [1, 5, 4, 0, 3, 2, 7, 6] = out683 := by decide +kernel

def out684 : List Schedule := []

theorem checked684 : fastSearch 6 10 [5, 1, 0, 4, 2, 7, 3, 6] = out684 := by decide +kernel

def out685 : List Schedule := []

theorem checked685 : fastSearch 6 10 [1, 5, 4, 0, 2, 7, 3, 6] = out685 := by decide +kernel

def out686 : List Schedule := []

theorem checked686 : fastSearch 6 10 [1, 5, 0, 4, 7, 3, 2, 6] = out686 := by decide +kernel

def out687 : List Schedule := []

theorem checked687 : fastSearch 6 10 [5, 1, 4, 0, 7, 3, 2, 6] = out687 := by decide +kernel

theorem next688 : fastNext 6 [1, 5, 0, 4, 2, 3, 7, 6] = [[[1, 5], [0, 4], [2], [3], [7], [6]], [[1, 5], [0], [4], [2, 3], [7], [6]], [[1], [5], [0, 4], [2, 3], [7], [6]], [[1, 5], [0], [4], [2], [3, 7], [6]], [[1], [5], [0, 4], [2], [3, 7], [6]], [[1], [5], [0], [4], [2, 3, 7], [6]], [[1, 5], [0, 4], [2, 3, 7], [6]]] := by decide +kernel

def out689 : List Schedule := []

theorem checked689 : fastSearch 6 11 [1, 5, 0, 2, 4, 7, 3, 6] = out689 := by decide +kernel

def out690 : List Schedule := []

theorem checked690 : fastSearch 6 11 [1, 0, 5, 4, 2, 7, 3, 6] = out690 := by decide +kernel

theorem next691 : fastNext 6 [1, 0, 5, 2, 4, 3, 7, 6] = [[[1], [0, 5], [2, 4], [3], [7], [6]], [[1], [0, 5], [2], [4], [3, 7], [6]], [[1], [0], [5], [2, 4], [3, 7], [6]]] := by decide +kernel

def out692 : List Schedule := []

theorem checked692 : fastSearch 6 11 [1, 5, 2, 0, 4, 7, 3, 6] = out692 := by decide +kernel

def out693 : List Schedule := []

theorem checked693 : fastSearch 6 11 [1, 2, 0, 5, 7, 4, 3, 6] = out693 := by decide +kernel

def out694 : List Schedule := []

theorem checked694 : fastSearch 6 11 [1, 0, 5, 2, 7, 4, 3, 6] = out694 := by decide +kernel

def out695 : List Schedule := []

theorem checked695 : fastSearch 6 11 [1, 5, 2, 0, 4, 7, 6, 3] = out695 := by decide +kernel

theorem next696 : fastNext 6 [1, 0, 2, 5, 4, 7, 3, 6] = [[[1], [0, 2, 5], [4], [7], [3], [6]], [[1], [0, 2], [5], [4, 7], [3], [6]], [[1], [0], [2, 5], [4, 7], [3], [6]], [[1], [0, 2, 5], [4], [7], [3, 6]]] := by decide +kernel

def out697 : List Schedule := []

theorem checked697 : fastSearch 6 11 [2, 0, 5, 1, 4, 7, 3, 6] = out697 := by decide +kernel

def out698 : List Schedule := []

theorem checked698 : fastSearch 6 11 [2, 0, 1, 5, 7, 4, 3, 6] = out698 := by decide +kernel

def out699 : List Schedule := []

theorem checked699 : fastSearch 6 11 [0, 2, 5, 1, 7, 4, 3, 6] = out699 := by decide +kernel

end MarkedDeterminantCoverage6
