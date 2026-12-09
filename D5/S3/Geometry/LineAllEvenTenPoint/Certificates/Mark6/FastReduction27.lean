/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction27
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction27.checked540
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out540 : List Schedule := []

theorem checked540 : fastSearch 6 12 [2, 1, 0, 3, 7, 5, 4, 6] = out540 := by decide +kernel

def out541 : List Schedule := []

theorem checked541 : fastSearch 6 12 [2, 1, 7, 5, 4, 3, 0, 6] = out541 := by decide +kernel

theorem next542 : fastNext 6 [2, 1, 0, 3, 4, 5, 7, 6] = [[[2], [1], [0, 3, 4], [5], [7], [6]], [[2], [1], [0, 3], [4, 5], [7], [6]], [[2], [1], [0], [3, 4, 5], [7], [6]], [[2], [1], [0, 3], [4], [5, 7], [6]], [[2], [1], [0], [3, 4], [5, 7], [6]], [[2], [1], [0], [3], [4, 5, 7], [6]], [[2], [1], [0, 3, 4, 5, 7], [6]]] := by decide +kernel

def out543 : List Schedule := []

theorem checked543 : fastSearch 6 11 [3, 2, 0, 4, 5, 1, 7, 6] = out543 := by decide +kernel

def out544 : List Schedule := []

theorem checked544 : fastSearch 6 10 [3, 4, 0, 5, 2, 1, 7, 6] = out544 := by decide +kernel

def out545 : List Schedule := []

theorem checked545 : fastSearch 6 10 [3, 4, 0, 2, 5, 7, 1, 6] = out545 := by decide +kernel

def out546 : List Schedule := []

theorem checked546 : fastSearch 6 10 [3, 0, 4, 5, 2, 7, 1, 6] = out546 := by decide +kernel

theorem next547 : fastNext 6 [3, 0, 4, 2, 5, 1, 7, 6] = [[[3], [0, 4], [2, 5], [1], [7], [6]], [[3], [0, 4], [2], [5], [1, 7], [6]], [[3], [0], [4], [2, 5], [1, 7], [6]]] := by decide +kernel

def out548 : List Schedule := []

theorem checked548 : fastSearch 6 11 [3, 2, 0, 4, 1, 7, 5, 6] = out548 := by decide +kernel

def out549 : List Schedule := []

theorem checked549 : fastSearch 6 11 [3, 0, 4, 2, 1, 7, 5, 6] = out549 := by decide +kernel

def out550 : List Schedule := []

theorem checked550 : fastSearch 6 11 [3, 0, 2, 4, 7, 5, 1, 6] = out550 := by decide +kernel

def out551 : List Schedule := []

theorem checked551 : fastSearch 6 11 [3, 4, 2, 0, 7, 5, 1, 6] = out551 := by decide +kernel

theorem next552 : fastNext 6 [3, 0, 2, 4, 1, 5, 7, 6] = [[[3], [0, 2, 4], [1], [5], [7], [6]], [[3], [0, 2], [4], [1, 5], [7], [6]], [[3], [0], [2, 4], [1, 5], [7], [6]], [[3], [0, 2], [4], [1], [5, 7], [6]], [[3], [0], [2, 4], [1], [5, 7], [6]], [[3], [0], [2], [4], [1, 5, 7], [6]], [[3], [0, 2, 4], [1, 5, 7], [6]]] := by decide +kernel

def out553 : List Schedule := []

theorem checked553 : fastSearch 6 11 [3, 2, 0, 5, 1, 4, 7, 6] = out553 := by decide +kernel

def out554 : List Schedule := []

theorem checked554 : fastSearch 6 11 [3, 2, 0, 1, 5, 7, 4, 6] = out554 := by decide +kernel

def out555 : List Schedule := []

theorem checked555 : fastSearch 6 11 [3, 0, 2, 5, 1, 7, 4, 6] = out555 := by decide +kernel

theorem next556 : fastNext 6 [3, 0, 2, 1, 5, 4, 7, 6] = [[[3], [0, 2], [1, 5], [4], [7], [6]], [[3], [0, 2], [1], [5], [4, 7], [6]], [[3], [0], [2], [1, 5], [4, 7], [6]]] := by decide +kernel

def out557 : List Schedule := []

theorem checked557 : fastSearch 6 11 [3, 2, 0, 1, 7, 4, 5, 6] = out557 := by decide +kernel

def out558 : List Schedule := []

theorem checked558 : fastSearch 6 11 [3, 0, 2, 7, 4, 1, 5, 6] = out558 := by decide +kernel

def out559 : List Schedule := []

theorem checked559 : fastSearch 6 11 [3, 0, 2, 7, 4, 1, 6, 5] = out559 := by decide +kernel

end MarkedDeterminantCoverage6
