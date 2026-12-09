/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction34
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction34.checked680
   digest: Kernel-checked exact fast sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out680 : List Schedule := []

theorem checked680 : fastSearch 4 10 [1, 6, 3, 0, 5, 4, 2, 7] = out680 := by decide +kernel

def out681 : List Schedule := []

theorem checked681 : fastSearch 4 10 [1, 3, 0, 6, 4, 5, 7, 2] = out681 := by decide +kernel

def out682 : List Schedule := []

theorem checked682 : fastSearch 4 10 [1, 0, 6, 3, 4, 5, 7, 2] = out682 := by decide +kernel

theorem next683 : fastNext 4 [1, 0, 3, 6, 4, 5, 2, 7] = [[[1], [0, 3, 6], [4], [5], [2], [7]], [[1], [0, 3, 6], [4, 5], [2], [7]], [[1], [0, 3], [6], [4], [5], [2, 7]], [[1], [0], [3, 6], [4], [5], [2, 7]]] := by decide +kernel

def out684 : List Schedule := []

theorem checked684 : fastSearch 4 9 [3, 0, 6, 5, 4, 1, 2, 7] = out684 := by decide +kernel

def out685 : List Schedule := []

theorem checked685 : fastSearch 4 9 [3, 6, 0, 1, 4, 5, 7, 2] = out685 := by decide +kernel

def out686 : List Schedule := []

theorem checked686 : fastSearch 4 9 [3, 6, 0, 5, 4, 1, 7, 2] = out686 := by decide +kernel

theorem next687 : fastNext 4 [3, 0, 6, 1, 4, 5, 2, 7] = [[[3], [0], [6], [1, 4, 5], [2], [7]], [[3], [0, 6], [1], [4], [5], [2, 7]], [[3], [0, 6], [1, 4, 5], [2, 7]]] := by decide +kernel

def out688 : List Schedule := []

theorem checked688 : fastSearch 4 10 [3, 0, 1, 6, 4, 5, 7, 2] = out688 := by decide +kernel

def out689 : List Schedule := []

theorem checked689 : fastSearch 4 9 [6, 3, 0, 1, 4, 5, 7, 2] = out689 := by decide +kernel

def out690 : List Schedule := [[[[6], [3], [0], [4], [1, 5, 7], [2]], [[6], [3], [0, 4, 7], [5], [1], [2]], [[6], [3, 7], [4], [0, 5], [1], [2]], [[6, 7], [3, 4, 5], [0, 1, 2]]], [[[6], [3], [0], [4], [1, 5, 7], [2]], [[6], [3], [0, 4, 7], [5], [1], [2]], [[6], [3], [7], [4], [0, 5], [1, 2]], [[6], [3, 7], [4], [5], [0, 2], [1]], [[6], [7], [3, 4, 5], [2], [0], [1]], [[6, 7], [5], [4], [3], [2], [0, 1]]], [[[6], [3], [0], [4], [1, 5, 7], [2]], [[6], [3], [0, 4, 7], [5], [1], [2]], [[6], [3], [7], [4], [0, 5], [1, 2]], [[6], [3, 7], [4], [5], [0, 2], [1]], [[6, 7], [3], [4], [5], [2], [0, 1]], [[7], [6], [3, 4, 5], [2], [1], [0]]], [[[6], [3], [0], [4], [1, 5, 7], [2]], [[6], [3], [0, 4, 7], [5], [1], [2]], [[6], [3], [7], [4], [0, 5], [1, 2]], [[6], [3, 7], [4], [5], [0, 2], [1]], [[6, 7], [3, 4, 5], [2], [0, 1]]]]

theorem checked690 : fastSearch 4 9 [6, 3, 0, 4, 1, 5, 7, 2] = out690 := by decide +kernel

def out691 : List Schedule := []

theorem checked691 : fastSearch 4 9 [6, 3, 0, 1, 5, 4, 7, 2] = out691 := by decide +kernel

def out692 : List Schedule := []

theorem checked692 : fastSearch 4 9 [0, 3, 6, 5, 4, 1, 7, 2] = out692 := by decide +kernel

def out693 : List Schedule := []

theorem checked693 : fastSearch 4 9 [6, 3, 0, 5, 4, 1, 7, 2] = out693 := by decide +kernel

def out694 : List Schedule := []

theorem checked694 : fastSearch 4 9 [3, 0, 6, 1, 4, 7, 5, 2] = out694 := by decide +kernel

def out695 : List Schedule := [[[[0], [6], [3], [1, 4, 7], [5], [2]], [[0, 6], [3, 7], [4], [1], [5], [2]], [[6], [0, 7], [3], [4], [1, 5], [2]], [[6, 7], [0, 3, 4, 5], [1], [2]], [[7], [6], [5], [4], [3], [0, 1, 2]]], [[[0], [6], [3], [1, 4, 7], [5], [2]], [[0, 6], [3], [7], [4], [1, 5], [2]], [[6], [0, 3, 7], [4], [5], [1], [2]], [[6], [7], [3], [0, 4, 5], [1], [2]], [[6, 7], [3, 5], [4], [0], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]]]

theorem checked695 : fastSearch 4 9 [0, 6, 3, 1, 4, 7, 5, 2] = out695 := by decide +kernel

def out696 : List Schedule := []

theorem checked696 : fastSearch 4 9 [6, 3, 0, 1, 7, 5, 4, 2] = out696 := by decide +kernel

def out697 : List Schedule := []

theorem checked697 : fastSearch 4 9 [3, 0, 6, 7, 5, 4, 1, 2] = out697 := by decide +kernel

def out698 : List Schedule := []

theorem checked698 : fastSearch 4 9 [0, 6, 3, 7, 5, 4, 1, 2] = out698 := by decide +kernel

def out699 : List Schedule := []

theorem checked699 : fastSearch 4 9 [6, 3, 0, 7, 5, 4, 1, 2] = out699 := by decide +kernel

end MarkedDeterminantCoverage4
