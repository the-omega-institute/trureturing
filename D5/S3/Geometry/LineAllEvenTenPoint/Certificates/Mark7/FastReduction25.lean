/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction25
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction25.checked500
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out500 : List Schedule := []

theorem checked500 : fastSearch 7 8 [4, 2, 5, 6, 0, 7, 3, 1] = out500 := by decide +kernel

def out501 : List Schedule := []

theorem checked501 : fastSearch 7 8 [2, 5, 4, 6, 0, 7, 3, 1] = out501 := by decide +kernel

def out502 : List Schedule := []

theorem checked502 : fastSearch 7 8 [5, 4, 2, 6, 0, 7, 3, 1] = out502 := by decide +kernel

theorem next503 : fastNext 7 [2, 4, 5, 0, 6, 1, 3, 7] = [[[2, 4, 5], [0], [6], [1], [3], [7]], [[2, 4], [5], [0, 6], [1], [3], [7]], [[2], [4, 5], [0, 6], [1], [3], [7]], [[2, 4], [5], [0], [6], [1, 3], [7]], [[2], [4, 5], [0], [6], [1, 3], [7]], [[2], [4], [5], [0, 6], [1, 3], [7]], [[2, 4, 5], [0, 6], [1, 3], [7]], [[2, 4, 5], [0], [6], [1], [3, 7]], [[2, 4, 5], [0], [6], [1, 3, 7]], [[2, 4], [5], [0, 6], [1, 3, 7]], [[2], [4, 5], [0, 6], [1, 3, 7]], [[2, 4, 5], [0, 6], [1, 3, 7]]] := by decide +kernel

def out504 : List Schedule := []

theorem checked504 : fastSearch 7 9 [4, 2, 5, 0, 6, 1, 7, 3] = out504 := by decide +kernel

theorem next505 : fastNext 7 [2, 4, 0, 5, 1, 6, 3, 7] = [[[2, 4], [0, 5], [1], [6], [3], [7]], [[2, 4], [0], [5], [1, 6], [3], [7]], [[2], [4], [0, 5], [1, 6], [3], [7]], [[2, 4], [0, 5], [1, 6], [3, 7]]] := by decide +kernel

def out506 : List Schedule := []

theorem checked506 : fastSearch 7 10 [4, 2, 5, 1, 0, 6, 3, 7] = out506 := by decide +kernel

def out507 : List Schedule := []

theorem checked507 : fastSearch 7 10 [2, 4, 5, 1, 0, 3, 7, 6] = out507 := by decide +kernel

def out508 : List Schedule := []

theorem checked508 : fastSearch 7 10 [4, 2, 1, 0, 5, 7, 6, 3] = out508 := by decide +kernel

def out509 : List Schedule := []

theorem checked509 : fastSearch 7 10 [4, 2, 0, 5, 1, 7, 6, 3] = out509 := by decide +kernel

def out510 : List Schedule := []

theorem checked510 : fastSearch 7 10 [2, 4, 5, 1, 0, 7, 6, 3] = out510 := by decide +kernel

def out511 : List Schedule := []

theorem checked511 : fastSearch 7 10 [4, 2, 5, 1, 0, 7, 6, 3] = out511 := by decide +kernel

theorem next512 : fastNext 7 [2, 4, 0, 1, 5, 3, 6, 7] = [[[2, 4], [0, 1], [5], [3], [6], [7]], [[2, 4], [0], [1, 5], [3], [6], [7]], [[2], [4], [0, 1, 5], [3], [6], [7]], [[2, 4], [0], [1], [5], [3, 6], [7]], [[2], [4], [0, 1], [5], [3, 6], [7]], [[2], [4], [0], [1, 5], [3, 6], [7]], [[2, 4], [0, 1, 5], [3, 6], [7]], [[2], [4], [0, 1, 5], [3], [6, 7]], [[2, 4], [0, 1], [5], [3, 6, 7]], [[2, 4], [0], [1, 5], [3, 6, 7]], [[2], [4], [0, 1, 5], [3, 6, 7]], [[2, 4], [0, 1, 5], [3, 6, 7]]] := by decide +kernel

def out513 : List Schedule := []

theorem checked513 : fastSearch 7 11 [2, 0, 4, 5, 3, 1, 6, 7] = out513 := by decide +kernel

def out514 : List Schedule := []

theorem checked514 : fastSearch 7 10 [4, 2, 1, 0, 3, 6, 5, 7] = out514 := by decide +kernel

def out515 : List Schedule := []

theorem checked515 : fastSearch 7 10 [2, 4, 3, 1, 0, 6, 5, 7] = out515 := by decide +kernel

def out516 : List Schedule := []

theorem checked516 : fastSearch 7 10 [4, 2, 0, 1, 6, 3, 5, 7] = out516 := by decide +kernel

def out517 : List Schedule := []

theorem checked517 : fastSearch 7 10 [2, 4, 0, 6, 3, 1, 5, 7] = out517 := by decide +kernel

def out518 : List Schedule := []

theorem checked518 : fastSearch 7 10 [2, 4, 3, 1, 0, 6, 7, 5] = out518 := by decide +kernel

def out519 : List Schedule := []

theorem checked519 : fastSearch 7 10 [2, 4, 0, 6, 3, 1, 7, 5] = out519 := by decide +kernel

end MarkedDeterminantCoverage7
