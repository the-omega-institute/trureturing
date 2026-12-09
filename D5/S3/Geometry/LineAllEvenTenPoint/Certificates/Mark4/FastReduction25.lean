/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction25
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction25.checked500
   digest: Kernel-checked exact fast sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out500 : List Schedule := []

theorem checked500 : fastSearch 4 11 [2, 1, 0, 3, 4, 7, 6, 5] = out500 := by decide +kernel

def out501 : List Schedule := []

theorem checked501 : fastSearch 4 10 [3, 2, 1, 0, 4, 7, 6, 5] = out501 := by decide +kernel

def out502 : List Schedule := []

theorem checked502 : fastSearch 4 10 [3, 2, 1, 4, 0, 7, 6, 5] = out502 := by decide +kernel

def out503 : List Schedule := []

theorem checked503 : fastSearch 4 10 [3, 2, 1, 0, 7, 4, 6, 5] = out503 := by decide +kernel

def out504 : List Schedule := []

theorem checked504 : fastSearch 4 9 [3, 2, 1, 7, 4, 0, 6, 5] = out504 := by decide +kernel

def out505 : List Schedule := []

theorem checked505 : fastSearch 4 9 [2, 1, 7, 3, 4, 0, 6, 5] = out505 := by decide +kernel

def out506 : List Schedule := []

theorem checked506 : fastSearch 4 9 [1, 7, 3, 2, 4, 0, 6, 5] = out506 := by decide +kernel

def out507 : List Schedule := []

theorem checked507 : fastSearch 4 9 [2, 1, 3, 7, 4, 6, 0, 5] = out507 := by decide +kernel

def out508 : List Schedule := []

theorem checked508 : fastSearch 4 9 [1, 3, 2, 7, 4, 6, 0, 5] = out508 := by decide +kernel

def out509 : List Schedule := []

theorem checked509 : fastSearch 4 9 [1, 2, 7, 3, 4, 6, 0, 5] = out509 := by decide +kernel

theorem next510 : fastNext 4 [1, 2, 3, 7, 4, 0, 6, 5] = [[[1, 2, 3], [7], [4], [0], [6], [5]], [[1, 2], [3, 7], [4], [0], [6], [5]], [[1], [2, 3, 7], [4], [0], [6], [5]], [[1, 2], [3], [7], [4], [0, 6], [5]], [[1], [2, 3], [7], [4], [0, 6], [5]], [[1], [2], [3, 7], [4], [0, 6], [5]]] := by decide +kernel

def out511 : List Schedule := []

theorem checked511 : fastSearch 4 10 [3, 2, 1, 7, 4, 0, 6, 5] = out511 := by decide +kernel

theorem next512 : fastNext 4 [1, 2, 3, 0, 4, 7, 6, 5] = [[[1, 2, 3], [0], [4], [7], [6], [5]], [[1, 2, 3], [0, 4], [7], [6], [5]], [[1, 2, 3], [0], [4, 7], [6], [5]], [[1], [2], [3], [0, 4, 7], [6], [5]], [[1, 2, 3], [0, 4, 7], [6], [5]]] := by decide +kernel

def out513 : List Schedule := []

theorem checked513 : fastSearch 4 11 [2, 1, 4, 3, 0, 7, 6, 5] = out513 := by decide +kernel

def out514 : List Schedule := []

theorem checked514 : fastSearch 4 11 [2, 1, 3, 0, 7, 6, 4, 5] = out514 := by decide +kernel

def out515 : List Schedule := []

theorem checked515 : fastSearch 4 11 [2, 1, 0, 7, 6, 4, 3, 5] = out515 := by decide +kernel

def out516 : List Schedule := []

theorem checked516 : fastSearch 4 11 [1, 2, 7, 6, 4, 3, 0, 5] = out516 := by decide +kernel

def out517 : List Schedule := []

theorem checked517 : fastSearch 4 11 [2, 1, 7, 6, 4, 3, 0, 5] = out517 := by decide +kernel

theorem next518 : fastNext 4 [1, 2, 0, 3, 4, 6, 7, 5] = [[[1, 2], [0, 3], [4], [6], [7], [5]], [[1], [2], [0], [3, 4, 6], [7], [5]], [[1, 2], [0, 3, 4, 6], [7], [5]], [[1, 2], [0], [3], [4], [6, 7], [5]], [[1], [2], [0, 3], [4], [6, 7], [5]], [[1, 2], [0, 3, 4], [6, 7], [5]], [[1, 2], [0, 3], [4, 6, 7], [5]], [[1, 2], [0], [3, 4, 6, 7], [5]], [[1], [2], [0, 3, 4, 6, 7], [5]], [[1, 2], [0, 3, 4, 6, 7], [5]]] := by decide +kernel

def out519 : List Schedule := [[[[1, 6], [3], [0], [4], [2, 7], [5]], [[6], [1], [3], [0, 4, 7], [2], [5]], [[6], [1], [3, 7], [4], [0], [2, 5]], [[6], [1, 7], [3], [4], [0, 5], [2]], [[6], [7], [1, 3, 4, 5], [0, 2]], [[6, 7], [5], [4], [3], [1, 2], [0]]]]

theorem checked519 : fastSearch 4 10 [1, 6, 3, 0, 4, 2, 7, 5] = out519 := by decide +kernel

end MarkedDeterminantCoverage4
