/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction3
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction3.checked60
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out60 : List Schedule := []

theorem checked60 : fastSearch 1 10 [1, 0, 5, 4, 7, 3, 2, 6] = out60 := by decide +kernel

def out61 : List Schedule := []

theorem checked61 : fastSearch 1 10 [1, 4, 0, 5, 3, 7, 6, 2] = out61 := by decide +kernel

def out62 : List Schedule := []

theorem checked62 : fastSearch 1 10 [1, 0, 5, 4, 3, 7, 6, 2] = out62 := by decide +kernel

def out63 : List Schedule := []

theorem checked63 : fastSearch 1 10 [1, 0, 4, 5, 7, 3, 6, 2] = out63 := by decide +kernel

def out64 : List Schedule := []

theorem checked64 : fastSearch 1 10 [1, 5, 4, 0, 7, 3, 6, 2] = out64 := by decide +kernel

theorem next65 : fastNext 1 [1, 0, 4, 5, 3, 7, 2, 6] = [[[1], [0, 4, 5], [3], [7], [2], [6]], [[1], [0, 4], [5], [3, 7], [2], [6]], [[1], [0], [4, 5], [3, 7], [2], [6]], [[1], [0, 4], [5], [3], [7], [2, 6]], [[1], [0], [4, 5], [3], [7], [2, 6]], [[1], [0], [4], [5], [3, 7], [2, 6]], [[1], [0, 4, 5], [3, 7], [2, 6]]] := by decide +kernel

theorem next66 : fastNext 1 [1, 0, 4, 3, 5, 2, 7, 6] = [[[1], [0, 4], [3, 5], [2], [7], [6]], [[1], [0, 4], [3], [5], [2, 7], [6]], [[1], [0], [4], [3, 5], [2, 7], [6]]] := by decide +kernel

theorem next67 : fastNext 1 [1, 0, 4, 3, 2, 5, 6, 7] = [[[1], [0, 4], [3], [2, 5], [6], [7]], [[1], [0, 4], [3], [2], [5, 6], [7]], [[1], [0], [4], [3], [2, 5, 6], [7]], [[1], [0, 4], [3], [2], [5], [6, 7]], [[1], [0], [4], [3], [2, 5], [6, 7]], [[1], [0], [4], [3], [2], [5, 6, 7]]] := by decide +kernel

def out68 : List Schedule := []

theorem checked68 : fastSearch 1 13 [4, 3, 2, 1, 0, 5, 6, 7] = out68 := by decide +kernel

def out69 : List Schedule := []

theorem checked69 : fastSearch 1 11 [3, 1, 5, 2, 0, 4, 6, 7] = out69 := by decide +kernel

def out70 : List Schedule := []

theorem checked70 : fastSearch 1 11 [3, 1, 2, 0, 5, 6, 4, 7] = out70 := by decide +kernel

def out71 : List Schedule := []

theorem checked71 : fastSearch 1 11 [3, 1, 0, 5, 2, 6, 4, 7] = out71 := by decide +kernel

def out72 : List Schedule := []

theorem checked72 : fastSearch 1 11 [3, 1, 2, 0, 5, 4, 7, 6] = out72 := by decide +kernel

def out73 : List Schedule := []

theorem checked73 : fastSearch 1 11 [3, 1, 0, 5, 2, 4, 7, 6] = out73 := by decide +kernel

def out74 : List Schedule := []

theorem checked74 : fastSearch 1 11 [3, 1, 0, 2, 5, 7, 6, 4] = out74 := by decide +kernel

def out75 : List Schedule := []

theorem checked75 : fastSearch 1 11 [3, 1, 5, 2, 0, 7, 6, 4] = out75 := by decide +kernel

theorem next76 : fastNext 1 [3, 1, 0, 2, 5, 4, 6, 7] = [[[3], [1], [0, 2, 5], [4], [6], [7]], [[3], [1], [0, 2], [5], [4, 6], [7]], [[3], [1], [0], [2, 5], [4, 6], [7]], [[3], [1], [0, 2], [5], [4], [6, 7]], [[3], [1], [0], [2, 5], [4], [6, 7]], [[3], [1], [0], [2], [5], [4, 6, 7]], [[3], [1], [0, 2, 5], [4, 6, 7]]] := by decide +kernel

def out77 : List Schedule := []

theorem checked77 : fastSearch 1 10 [5, 1, 0, 3, 6, 2, 4, 7] = out77 := by decide +kernel

def out78 : List Schedule := []

theorem checked78 : fastSearch 1 10 [0, 1, 5, 6, 3, 4, 2, 7] = out78 := by decide +kernel

def out79 : List Schedule := []

theorem checked79 : fastSearch 1 10 [5, 1, 0, 6, 3, 4, 2, 7] = out79 := by decide +kernel

end MarkedDeterminantCoverage1
