/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction34
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction34.checked680
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out680 : List Schedule := []

theorem checked680 : fastSearch 0 10 [5, 0, 2, 1, 7, 4, 6, 3] = out680 := by decide +kernel

def out681 : List Schedule := []

theorem checked681 : fastSearch 0 10 [5, 0, 7, 4, 2, 1, 6, 3] = out681 := by decide +kernel

theorem next682 : fastNext 0 [0, 5, 1, 2, 4, 7, 3, 6] = [[[0], [5], [1, 2, 4], [7], [3], [6]], [[0, 5], [1, 2, 4], [7], [3], [6]], [[0], [5], [1, 2], [4, 7], [3], [6]], [[0], [5], [1], [2, 4, 7], [3], [6]], [[0, 5], [1], [2, 4, 7], [3], [6]], [[0, 5], [1, 2, 4, 7], [3], [6]], [[0], [5], [1, 2], [4], [7], [3, 6]], [[0], [5], [1], [2, 4], [7], [3, 6]], [[0], [5], [1], [2], [4, 7], [3, 6]], [[0, 5], [1, 2], [4, 7], [3, 6]], [[0, 5], [1, 2, 4, 7], [3, 6]]] := by decide +kernel

def out683 : List Schedule := []

theorem checked683 : fastSearch 0 10 [0, 5, 1, 4, 7, 2, 3, 6] = out683 := by decide +kernel

def out684 : List Schedule := []

theorem checked684 : fastSearch 0 10 [0, 1, 5, 4, 7, 2, 6, 3] = out684 := by decide +kernel

def out685 : List Schedule := []

theorem checked685 : fastSearch 0 10 [5, 1, 0, 4, 7, 2, 6, 3] = out685 := by decide +kernel

theorem next686 : fastNext 0 [0, 1, 5, 4, 2, 7, 3, 6] = [[[0], [1, 5], [4], [2, 7], [3], [6]], [[0], [1, 5], [4], [2], [7], [3, 6]], [[0], [1], [5], [4], [2, 7], [3, 6]], [[0, 1, 5], [4], [2, 7], [3, 6]]] := by decide +kernel

def out687 : List Schedule := []

theorem checked687 : fastSearch 0 11 [5, 1, 0, 4, 2, 7, 3, 6] = out687 := by decide +kernel

theorem next688 : fastNext 0 [0, 1, 5, 2, 4, 3, 7, 6] = [[[0], [1, 5], [2, 4], [3], [7], [6]], [[0], [1, 5], [2], [4], [3, 7], [6]], [[0], [1], [5], [2, 4], [3, 7], [6]], [[0, 1, 5], [2, 4], [3, 7], [6]]] := by decide +kernel

def out689 : List Schedule := []

theorem checked689 : fastSearch 0 12 [5, 2, 1, 0, 4, 3, 7, 6] = out689 := by decide +kernel

def out690 : List Schedule := []

theorem checked690 : fastSearch 0 12 [0, 1, 2, 5, 4, 7, 6, 3] = out690 := by decide +kernel

def out691 : List Schedule := []

theorem checked691 : fastSearch 0 12 [1, 0, 2, 5, 4, 7, 6, 3] = out691 := by decide +kernel

def out692 : List Schedule := []

theorem checked692 : fastSearch 0 12 [2, 1, 0, 5, 4, 7, 6, 3] = out692 := by decide +kernel

def out693 : List Schedule := []

theorem checked693 : fastSearch 0 12 [0, 5, 2, 1, 4, 7, 6, 3] = out693 := by decide +kernel

def out694 : List Schedule := []

theorem checked694 : fastSearch 0 12 [5, 2, 1, 0, 4, 7, 6, 3] = out694 := by decide +kernel

theorem next695 : fastNext 0 [0, 1, 2, 5, 4, 3, 6, 7] = [[[0], [1, 2, 5], [4], [3], [6], [7]], [[0], [1, 2], [5], [4], [3, 6], [7]], [[0], [1], [2, 5], [4], [3, 6], [7]], [[0, 1, 2, 5], [4], [3, 6], [7]], [[0], [1, 2], [5], [4], [3], [6, 7]], [[0], [1], [2, 5], [4], [3], [6, 7]], [[0, 1, 2, 5], [4], [3], [6, 7]], [[0], [1], [2], [5], [4], [3, 6, 7]], [[0, 1], [2], [5], [4], [3, 6, 7]], [[0, 1, 2], [5], [4], [3, 6, 7]], [[0], [1, 2, 5], [4], [3, 6, 7]], [[0, 1, 2, 5], [4], [3, 6, 7]]] := by decide +kernel

def out696 : List Schedule := []

theorem checked696 : fastSearch 0 13 [1, 0, 2, 5, 4, 3, 6, 7] = out696 := by decide +kernel

def out697 : List Schedule := []

theorem checked697 : fastSearch 0 13 [2, 1, 0, 5, 4, 3, 6, 7] = out697 := by decide +kernel

def out698 : List Schedule := []

theorem checked698 : fastSearch 0 13 [1, 0, 5, 4, 3, 2, 6, 7] = out698 := by decide +kernel

def out699 : List Schedule := []

theorem checked699 : fastSearch 0 13 [0, 5, 4, 3, 2, 1, 6, 7] = out699 := by decide +kernel

end MarkedDeterminantCoverage0
