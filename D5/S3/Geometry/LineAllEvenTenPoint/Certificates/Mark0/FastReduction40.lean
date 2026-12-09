/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction40
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction40.checked800
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out800 : List Schedule := []

theorem checked800 : fastSearch 0 10 [0, 3, 2, 1, 7, 6, 4, 5] = out800 := by decide +kernel

def out801 : List Schedule := []

theorem checked801 : fastSearch 0 10 [0, 2, 3, 7, 6, 1, 4, 5] = out801 := by decide +kernel

def out802 : List Schedule := []

theorem checked802 : fastSearch 0 10 [2, 0, 3, 7, 6, 1, 4, 5] = out802 := by decide +kernel

def out803 : List Schedule := []

theorem checked803 : fastSearch 0 10 [3, 2, 0, 7, 6, 1, 4, 5] = out803 := by decide +kernel

def out804 : List Schedule := []

theorem checked804 : fastSearch 0 10 [0, 3, 2, 1, 6, 7, 5, 4] = out804 := by decide +kernel

def out805 : List Schedule := []

theorem checked805 : fastSearch 0 10 [0, 2, 3, 6, 1, 7, 5, 4] = out805 := by decide +kernel

def out806 : List Schedule := []

theorem checked806 : fastSearch 0 10 [3, 2, 0, 6, 1, 7, 5, 4] = out806 := by decide +kernel

def out807 : List Schedule := []

theorem checked807 : fastSearch 0 10 [0, 2, 3, 1, 7, 6, 5, 4] = out807 := by decide +kernel

def out808 : List Schedule := []

theorem checked808 : fastSearch 0 10 [3, 2, 0, 1, 7, 6, 5, 4] = out808 := by decide +kernel

def out809 : List Schedule := []

theorem checked809 : fastSearch 0 10 [0, 3, 2, 7, 6, 1, 5, 4] = out809 := by decide +kernel

def out810 : List Schedule := []

theorem checked810 : fastSearch 0 10 [3, 2, 0, 7, 6, 1, 5, 4] = out810 := by decide +kernel

theorem next811 : fastNext 0 [0, 2, 3, 1, 6, 7, 4, 5] = [[[0], [2, 3], [1, 6], [7], [4], [5]], [[0], [2, 3], [1], [6, 7], [4], [5]], [[0], [2], [3], [1, 6, 7], [4], [5]], [[0, 2], [3], [1, 6, 7], [4], [5]], [[0, 2, 3], [1, 6, 7], [4], [5]], [[0], [2, 3], [1], [6], [7], [4, 5]], [[0], [2], [3], [1, 6], [7], [4, 5]], [[0, 2, 3], [1, 6], [7], [4, 5]], [[0], [2], [3], [1], [6, 7], [4, 5]], [[0, 2, 3], [1], [6, 7], [4, 5]], [[0], [2, 3], [1, 6, 7], [4, 5]], [[0, 2, 3], [1, 6, 7], [4, 5]]] := by decide +kernel

def out812 : List Schedule := []

theorem checked812 : fastSearch 0 9 [0, 6, 2, 7, 1, 3, 4, 5] = out812 := by decide +kernel

def out813 : List Schedule := []

theorem checked813 : fastSearch 0 9 [0, 6, 2, 1, 7, 4, 3, 5] = out813 := by decide +kernel

def out814 : List Schedule := []

theorem checked814 : fastSearch 0 9 [0, 2, 6, 7, 1, 4, 3, 5] = out814 := by decide +kernel

def out815 : List Schedule := []

theorem checked815 : fastSearch 0 9 [6, 2, 0, 7, 1, 4, 3, 5] = out815 := by decide +kernel

def out816 : List Schedule := []

theorem checked816 : fastSearch 0 9 [0, 6, 2, 1, 7, 3, 5, 4] = out816 := by decide +kernel

def out817 : List Schedule := []

theorem checked817 : fastSearch 0 9 [0, 2, 6, 7, 1, 3, 5, 4] = out817 := by decide +kernel

def out818 : List Schedule := []

theorem checked818 : fastSearch 0 9 [6, 2, 0, 7, 1, 3, 5, 4] = out818 := by decide +kernel

def out819 : List Schedule := []

theorem checked819 : fastSearch 0 9 [0, 2, 6, 1, 7, 5, 4, 3] = out819 := by decide +kernel

end MarkedDeterminantCoverage0
