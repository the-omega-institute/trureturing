/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction25
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction25.next500
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next500 : fastNext 2 [2, 1, 4, 0, 3, 7, 5, 6] = [[[2], [1, 4], [0, 3], [7], [5], [6]], [[2], [1, 4], [0], [3, 7], [5], [6]], [[2], [1], [4], [0, 3, 7], [5], [6]], [[2], [1, 4], [0], [3], [7], [5, 6]], [[2], [1], [4], [0, 3], [7], [5, 6]], [[2], [1], [4], [0], [3, 7], [5, 6]], [[2], [1, 4], [0, 3, 7], [5, 6]]] := by decide +kernel

theorem next501 : fastNext 2 [2, 1, 0, 4, 3, 5, 7, 6] = [[[2], [1], [0, 4], [3, 5], [7], [6]], [[2], [1], [0, 4], [3], [5, 7], [6]], [[2], [1], [0], [4], [3, 5, 7], [6]]] := by decide +kernel

def out502 : List Schedule := []

theorem checked502 : fastSearch 2 13 [1, 0, 4, 3, 2, 5, 7, 6] = out502 := by decide +kernel

def out503 : List Schedule := []

theorem checked503 : fastSearch 2 13 [0, 4, 3, 2, 1, 5, 7, 6] = out503 := by decide +kernel

def out504 : List Schedule := []

theorem checked504 : fastSearch 2 13 [4, 3, 2, 1, 0, 5, 7, 6] = out504 := by decide +kernel

def out505 : List Schedule := []

theorem checked505 : fastSearch 2 12 [5, 3, 2, 1, 0, 4, 7, 6] = out505 := by decide +kernel

def out506 : List Schedule := []

theorem checked506 : fastSearch 2 11 [1, 3, 2, 0, 5, 7, 4, 6] = out506 := by decide +kernel

def out507 : List Schedule := []

theorem checked507 : fastSearch 2 11 [1, 0, 2, 7, 5, 3, 4, 6] = out507 := by decide +kernel

def out508 : List Schedule := []

theorem checked508 : fastSearch 2 11 [1, 2, 0, 7, 5, 3, 4, 6] = out508 := by decide +kernel

def out509 : List Schedule := []

theorem checked509 : fastSearch 2 11 [1, 7, 5, 3, 2, 0, 4, 6] = out509 := by decide +kernel

def out510 : List Schedule := []

theorem checked510 : fastSearch 2 11 [1, 0, 2, 5, 3, 7, 6, 4] = out510 := by decide +kernel

def out511 : List Schedule := []

theorem checked511 : fastSearch 2 11 [1, 5, 3, 2, 0, 7, 6, 4] = out511 := by decide +kernel

def out512 : List Schedule := []

theorem checked512 : fastSearch 2 11 [1, 0, 2, 3, 7, 5, 6, 4] = out512 := by decide +kernel

def out513 : List Schedule := []

theorem checked513 : fastSearch 2 11 [1, 3, 2, 0, 7, 5, 6, 4] = out513 := by decide +kernel

def out514 : List Schedule := []

theorem checked514 : fastSearch 2 11 [1, 0, 7, 5, 3, 2, 6, 4] = out514 := by decide +kernel

def out515 : List Schedule := []

theorem checked515 : fastSearch 2 11 [1, 7, 5, 3, 2, 0, 6, 4] = out515 := by decide +kernel

theorem next516 : fastNext 2 [1, 0, 2, 3, 5, 7, 4, 6] = [[[1], [0, 2, 3], [5], [7], [4], [6]], [[1], [0], [2], [3, 5, 7], [4], [6]], [[1], [0, 2], [3, 5, 7], [4], [6]], [[1], [0, 2, 3, 5, 7], [4], [6]], [[1], [0], [2], [3, 5], [7], [4, 6]], [[1], [0, 2, 3, 5], [7], [4, 6]], [[1], [0], [2], [3], [5, 7], [4, 6]], [[1], [0, 2, 3], [5, 7], [4, 6]], [[1], [0], [2, 3, 5, 7], [4, 6]], [[1], [0, 2, 3, 5, 7], [4, 6]]] := by decide +kernel

def out517 : List Schedule := []

theorem checked517 : fastSearch 2 12 [3, 2, 1, 0, 5, 7, 4, 6] = out517 := by decide +kernel

def out518 : List Schedule := []

theorem checked518 : fastSearch 2 10 [5, 0, 2, 3, 1, 7, 4, 6] = out518 := by decide +kernel

def out519 : List Schedule := []

theorem checked519 : fastSearch 2 10 [5, 0, 2, 1, 7, 3, 4, 6] = out519 := by decide +kernel

end MarkedDeterminantCoverage2
