/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction25
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction25.next500
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next500 : fastNext 0 [0, 3, 5, 1, 2, 4, 7, 6] = [[[0], [3, 5], [1, 2], [4], [7], [6]], [[0], [3, 5], [1], [2, 4], [7], [6]], [[0], [3], [5], [1, 2, 4], [7], [6]], [[0, 3], [5], [1, 2, 4], [7], [6]], [[0, 3, 5], [1, 2, 4], [7], [6]], [[0], [3, 5], [1], [2], [4, 7], [6]], [[0], [3], [5], [1, 2], [4, 7], [6]], [[0, 3, 5], [1, 2], [4, 7], [6]], [[0], [3], [5], [1], [2, 4, 7], [6]], [[0, 3], [5], [1], [2, 4, 7], [6]], [[0, 3, 5], [1], [2, 4, 7], [6]], [[0, 3], [5], [1, 2, 4, 7], [6]], [[0, 3, 5], [1, 2, 4, 7], [6]]] := by decide +kernel

def out501 : List Schedule := []

theorem checked501 : fastSearch 0 9 [0, 5, 3, 4, 1, 7, 2, 6] = out501 := by decide +kernel

def out502 : List Schedule := []

theorem checked502 : fastSearch 0 9 [0, 5, 3, 1, 7, 4, 2, 6] = out502 := by decide +kernel

def out503 : List Schedule := []

theorem checked503 : fastSearch 0 9 [0, 3, 5, 7, 4, 1, 2, 6] = out503 := by decide +kernel

def out504 : List Schedule := []

theorem checked504 : fastSearch 0 9 [3, 0, 5, 7, 4, 1, 2, 6] = out504 := by decide +kernel

def out505 : List Schedule := []

theorem checked505 : fastSearch 0 9 [5, 3, 0, 7, 4, 1, 2, 6] = out505 := by decide +kernel

def out506 : List Schedule := []

theorem checked506 : fastSearch 0 9 [0, 5, 3, 1, 4, 7, 6, 2] = out506 := by decide +kernel

def out507 : List Schedule := []

theorem checked507 : fastSearch 0 9 [0, 3, 5, 4, 1, 7, 6, 2] = out507 := by decide +kernel

def out508 : List Schedule := []

theorem checked508 : fastSearch 0 9 [5, 3, 0, 4, 1, 7, 6, 2] = out508 := by decide +kernel

def out509 : List Schedule := []

theorem checked509 : fastSearch 0 9 [0, 3, 5, 1, 7, 4, 6, 2] = out509 := by decide +kernel

def out510 : List Schedule := []

theorem checked510 : fastSearch 0 9 [5, 3, 0, 1, 7, 4, 6, 2] = out510 := by decide +kernel

def out511 : List Schedule := []

theorem checked511 : fastSearch 0 9 [0, 5, 3, 7, 4, 1, 6, 2] = out511 := by decide +kernel

def out512 : List Schedule := []

theorem checked512 : fastSearch 0 9 [5, 3, 0, 7, 4, 1, 6, 2] = out512 := by decide +kernel

theorem next513 : fastNext 0 [0, 3, 5, 1, 4, 7, 2, 6] = [[[0], [3, 5], [1, 4], [7], [2], [6]], [[0], [3, 5], [1], [4, 7], [2], [6]], [[0], [3], [5], [1, 4, 7], [2], [6]], [[0, 3], [5], [1, 4, 7], [2], [6]], [[0, 3, 5], [1, 4, 7], [2], [6]], [[0], [3, 5], [1], [4], [7], [2, 6]], [[0], [3], [5], [1, 4], [7], [2, 6]], [[0, 3, 5], [1, 4], [7], [2, 6]], [[0], [3], [5], [1], [4, 7], [2, 6]], [[0, 3, 5], [1], [4, 7], [2, 6]], [[0], [3, 5], [1, 4, 7], [2, 6]], [[0, 3, 5], [1, 4, 7], [2, 6]]] := by decide +kernel

theorem next514 : fastNext 0 [0, 3, 1, 5, 4, 2, 7, 6] = [[[0], [3], [1, 5], [4], [2, 7], [6]]] := by decide +kernel

def out515 : List Schedule := []

theorem checked515 : fastSearch 0 11 [3, 0, 5, 1, 4, 2, 7, 6] = out515 := by decide +kernel

def out516 : List Schedule := []

theorem checked516 : fastSearch 0 11 [0, 3, 1, 5, 2, 7, 6, 4] = out516 := by decide +kernel

def out517 : List Schedule := []

theorem checked517 : fastSearch 0 11 [3, 0, 1, 5, 2, 7, 6, 4] = out517 := by decide +kernel

def out518 : List Schedule := []

theorem checked518 : fastSearch 0 11 [3, 0, 1, 5, 7, 6, 4, 2] = out518 := by decide +kernel

def out519 : List Schedule := []

theorem checked519 : fastSearch 0 11 [3, 0, 5, 1, 7, 6, 4, 2] = out519 := by decide +kernel

end MarkedDeterminantCoverage0
