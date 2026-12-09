/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction34
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction34.checked680
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out680 : List Schedule := []

theorem checked680 : fastSearch 1 10 [1, 0, 3, 7, 5, 6, 2, 4] = out680 := by decide +kernel

theorem next681 : fastNext 1 [1, 0, 3, 5, 7, 2, 6, 4] = [[[1], [0, 3, 5], [7], [2], [6], [4]], [[1], [0, 3], [5, 7], [2], [6], [4]], [[1], [0], [3, 5, 7], [2], [6], [4]], [[1], [0, 3], [5], [7], [2, 6], [4]], [[1], [0], [3, 5], [7], [2, 6], [4]], [[1], [0], [3], [5, 7], [2, 6], [4]]] := by decide +kernel

def out682 : List Schedule := []

theorem checked682 : fastSearch 1 11 [1, 5, 3, 0, 7, 2, 6, 4] = out682 := by decide +kernel

theorem next683 : fastNext 1 [1, 0, 3, 5, 2, 7, 4, 6] = [[[1], [0, 3, 5], [2], [7], [4], [6]], [[1], [0, 3], [5], [2, 7], [4], [6]], [[1], [0], [3, 5], [2, 7], [4], [6]], [[1], [0, 3], [5], [2], [7], [4, 6]], [[1], [0], [3, 5], [2], [7], [4, 6]], [[1], [0], [3], [5], [2, 7], [4, 6]], [[1], [0, 3, 5], [2, 7], [4, 6]]] := by decide +kernel

theorem next684 : fastNext 1 [1, 0, 3, 2, 5, 4, 7, 6] = [[[1], [0, 3], [2, 5], [4], [7], [6]], [[1], [0, 3], [2], [5], [4, 7], [6]], [[1], [0], [3], [2, 5], [4, 7], [6]]] := by decide +kernel

def out685 : List Schedule := []

theorem checked685 : fastSearch 1 13 [0, 3, 2, 1, 5, 4, 7, 6] = out685 := by decide +kernel

def out686 : List Schedule := []

theorem checked686 : fastSearch 1 13 [3, 2, 1, 0, 5, 4, 7, 6] = out686 := by decide +kernel

def out687 : List Schedule := []

theorem checked687 : fastSearch 1 13 [2, 1, 0, 5, 4, 3, 7, 6] = out687 := by decide +kernel

def out688 : List Schedule := []

theorem checked688 : fastSearch 1 13 [1, 0, 5, 4, 3, 2, 7, 6] = out688 := by decide +kernel

def out689 : List Schedule := []

theorem checked689 : fastSearch 1 13 [0, 5, 4, 3, 2, 1, 7, 6] = out689 := by decide +kernel

def out690 : List Schedule := []

theorem checked690 : fastSearch 1 13 [5, 4, 3, 2, 1, 0, 7, 6] = out690 := by decide +kernel

def out691 : List Schedule := []

theorem checked691 : fastSearch 1 12 [4, 3, 2, 1, 0, 7, 6, 5] = out691 := by decide +kernel

def out692 : List Schedule := []

theorem checked692 : fastSearch 1 12 [0, 1, 3, 2, 7, 4, 6, 5] = out692 := by decide +kernel

def out693 : List Schedule := []

theorem checked693 : fastSearch 1 12 [3, 2, 1, 0, 7, 4, 6, 5] = out693 := by decide +kernel

def out694 : List Schedule := []

theorem checked694 : fastSearch 1 12 [0, 1, 2, 7, 4, 3, 6, 5] = out694 := by decide +kernel

def out695 : List Schedule := []

theorem checked695 : fastSearch 1 11 [1, 7, 2, 0, 4, 3, 6, 5] = out695 := by decide +kernel

def out696 : List Schedule := []

theorem checked696 : fastSearch 1 11 [1, 2, 0, 7, 4, 6, 3, 5] = out696 := by decide +kernel

def out697 : List Schedule := []

theorem checked697 : fastSearch 1 11 [1, 0, 7, 2, 4, 6, 3, 5] = out697 := by decide +kernel

theorem next698 : fastNext 1 [1, 0, 2, 7, 4, 3, 6, 5] = [[[1], [0, 2, 7], [4], [3], [6], [5]], [[1], [0, 2], [7], [4], [3, 6], [5]], [[1], [0], [2, 7], [4], [3, 6], [5]]] := by decide +kernel

def out699 : List Schedule := []

theorem checked699 : fastSearch 1 12 [0, 2, 1, 7, 4, 3, 6, 5] = out699 := by decide +kernel

end MarkedDeterminantCoverage1
