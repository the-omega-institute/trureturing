/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction25
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction25.checked500
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out500 : List Schedule := []

theorem checked500 : fastSearch 1 10 [3, 1, 7, 0, 5, 2, 6, 4] = out500 := by decide +kernel

theorem next501 : fastNext 1 [1, 3, 0, 7, 2, 5, 4, 6] = [[[1], [3], [0, 7], [2, 5], [4], [6]], [[1], [3], [0, 7], [2], [5], [4, 6]], [[1], [3], [0], [7], [2, 5], [4, 6]], [[1, 3], [0, 7], [2, 5], [4, 6]]] := by decide +kernel

def out502 : List Schedule := []

theorem checked502 : fastSearch 1 11 [1, 0, 3, 7, 2, 5, 6, 4] = out502 := by decide +kernel

theorem next503 : fastNext 1 [1, 0, 3, 2, 7, 5, 4, 6] = [[[1], [0, 3], [2, 7], [5], [4], [6]], [[1], [0, 3], [2], [7], [5], [4, 6]], [[1], [0], [3], [2, 7], [5], [4, 6]]] := by decide +kernel

def out504 : List Schedule := []

theorem checked504 : fastSearch 1 12 [0, 3, 1, 2, 7, 5, 4, 6] = out504 := by decide +kernel

def out505 : List Schedule := []

theorem checked505 : fastSearch 1 12 [3, 1, 0, 2, 7, 5, 4, 6] = out505 := by decide +kernel

def out506 : List Schedule := []

theorem checked506 : fastSearch 1 12 [1, 0, 3, 7, 5, 4, 2, 6] = out506 := by decide +kernel

def out507 : List Schedule := []

theorem checked507 : fastSearch 1 12 [0, 3, 1, 7, 5, 4, 2, 6] = out507 := by decide +kernel

def out508 : List Schedule := []

theorem checked508 : fastSearch 1 12 [3, 1, 0, 7, 5, 4, 2, 6] = out508 := by decide +kernel

theorem next509 : fastNext 1 [0, 1, 3, 2, 4, 5, 7, 6] = [[[0, 1, 3], [2], [4], [5], [7], [6]], [[0], [1], [3], [2, 4, 5], [7], [6]], [[0, 1], [3], [2, 4, 5], [7], [6]], [[0], [1, 3], [2, 4, 5], [7], [6]], [[0, 1, 3], [2, 4, 5], [7], [6]], [[0], [1], [3], [2, 4], [5, 7], [6]], [[0, 1, 3], [2, 4], [5, 7], [6]], [[0], [1], [3], [2], [4, 5, 7], [6]], [[0, 1], [3], [2], [4, 5, 7], [6]], [[0], [1, 3], [2], [4, 5, 7], [6]], [[0, 1, 3], [2], [4, 5, 7], [6]], [[0, 1], [3], [2, 4, 5, 7], [6]], [[0], [1, 3], [2, 4, 5, 7], [6]], [[0, 1, 3], [2, 4, 5, 7], [6]]] := by decide +kernel

def out510 : List Schedule := []

theorem checked510 : fastSearch 1 13 [3, 2, 1, 0, 4, 5, 7, 6] = out510 := by decide +kernel

def out511 : List Schedule := []

theorem checked511 : fastSearch 1 11 [4, 1, 0, 2, 5, 3, 7, 6] = out511 := by decide +kernel

def out512 : List Schedule := []

theorem checked512 : fastSearch 1 10 [4, 1, 0, 5, 2, 7, 3, 6] = out512 := by decide +kernel

def out513 : List Schedule := []

theorem checked513 : fastSearch 1 10 [0, 1, 5, 4, 7, 2, 3, 6] = out513 := by decide +kernel

def out514 : List Schedule := []

theorem checked514 : fastSearch 1 10 [5, 4, 1, 0, 7, 2, 3, 6] = out514 := by decide +kernel

def out515 : List Schedule := []

theorem checked515 : fastSearch 1 10 [0, 1, 5, 4, 2, 7, 6, 3] = out515 := by decide +kernel

def out516 : List Schedule := []

theorem checked516 : fastSearch 1 10 [5, 4, 1, 0, 2, 7, 6, 3] = out516 := by decide +kernel

def out517 : List Schedule := []

theorem checked517 : fastSearch 1 10 [0, 1, 4, 5, 7, 2, 6, 3] = out517 := by decide +kernel

def out518 : List Schedule := []

theorem checked518 : fastSearch 1 10 [4, 1, 0, 5, 7, 2, 6, 3] = out518 := by decide +kernel

def out519 : List Schedule := []

theorem checked519 : fastSearch 1 10 [0, 5, 4, 1, 7, 2, 6, 3] = out519 := by decide +kernel

end MarkedDeterminantCoverage1
