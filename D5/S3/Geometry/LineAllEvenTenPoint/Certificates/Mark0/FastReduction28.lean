/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction28
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction28.checked560
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out560 : List Schedule := []

theorem checked560 : fastSearch 0 10 [0, 1, 5, 3, 7, 6, 2, 4] = out560 := by decide +kernel

def out561 : List Schedule := []

theorem checked561 : fastSearch 0 10 [1, 0, 5, 3, 7, 6, 2, 4] = out561 := by decide +kernel

def out562 : List Schedule := []

theorem checked562 : fastSearch 0 10 [5, 1, 0, 3, 7, 6, 2, 4] = out562 := by decide +kernel

theorem next563 : fastNext 0 [0, 1, 5, 3, 2, 6, 7, 4] = [[[0], [1, 5], [3], [2, 6], [7], [4]], [[0], [1, 5], [3], [2], [6, 7], [4]], [[0], [1], [5], [3], [2, 6, 7], [4]], [[0, 1], [5], [3], [2, 6, 7], [4]], [[0, 1, 5], [3], [2, 6, 7], [4]]] := by decide +kernel

def out564 : List Schedule := []

theorem checked564 : fastSearch 0 11 [5, 3, 1, 0, 2, 6, 7, 4] = out564 := by decide +kernel

def out565 : List Schedule := []

theorem checked565 : fastSearch 0 10 [0, 5, 3, 1, 6, 2, 7, 4] = out565 := by decide +kernel

def out566 : List Schedule := []

theorem checked566 : fastSearch 0 10 [0, 1, 6, 5, 3, 2, 7, 4] = out566 := by decide +kernel

def out567 : List Schedule := []

theorem checked567 : fastSearch 0 10 [1, 0, 6, 5, 3, 2, 7, 4] = out567 := by decide +kernel

def out568 : List Schedule := []

theorem checked568 : fastSearch 0 10 [6, 5, 3, 1, 0, 2, 7, 4] = out568 := by decide +kernel

def out569 : List Schedule := []

theorem checked569 : fastSearch 0 10 [0, 3, 1, 5, 6, 7, 2, 4] = out569 := by decide +kernel

def out570 : List Schedule := []

theorem checked570 : fastSearch 0 10 [0, 1, 5, 3, 6, 7, 2, 4] = out570 := by decide +kernel

def out571 : List Schedule := []

theorem checked571 : fastSearch 0 10 [5, 3, 1, 0, 6, 7, 2, 4] = out571 := by decide +kernel

def out572 : List Schedule := []

theorem checked572 : fastSearch 0 10 [0, 1, 3, 6, 5, 7, 2, 4] = out572 := by decide +kernel

def out573 : List Schedule := []

theorem checked573 : fastSearch 0 10 [3, 1, 0, 6, 5, 7, 2, 4] = out573 := by decide +kernel

def out574 : List Schedule := []

theorem checked574 : fastSearch 0 10 [6, 5, 3, 1, 0, 7, 2, 4] = out574 := by decide +kernel

theorem next575 : fastNext 0 [0, 1, 3, 5, 6, 2, 7, 4] = [[[0], [1, 3, 5], [6], [2], [7], [4]], [[0], [1, 3], [5, 6], [2], [7], [4]], [[0], [1], [3, 5, 6], [2], [7], [4]], [[0, 1], [3, 5, 6], [2], [7], [4]], [[0, 1, 3, 5, 6], [2], [7], [4]], [[0], [1, 3], [5], [6], [2, 7], [4]], [[0], [1], [3, 5], [6], [2, 7], [4]], [[0, 1, 3, 5], [6], [2, 7], [4]], [[0], [1], [3], [5, 6], [2, 7], [4]], [[0, 1, 3], [5, 6], [2, 7], [4]], [[0, 1, 3, 5, 6], [2, 7], [4]]] := by decide +kernel

def out576 : List Schedule := []

theorem checked576 : fastSearch 0 11 [3, 1, 0, 5, 6, 2, 7, 4] = out576 := by decide +kernel

def out577 : List Schedule := []

theorem checked577 : fastSearch 0 11 [1, 0, 5, 3, 6, 2, 7, 4] = out577 := by decide +kernel

def out578 : List Schedule := []

theorem checked578 : fastSearch 0 11 [0, 5, 3, 1, 6, 2, 7, 4] = out578 := by decide +kernel

def out579 : List Schedule := []

theorem checked579 : fastSearch 0 11 [5, 3, 1, 0, 6, 2, 7, 4] = out579 := by decide +kernel

end MarkedDeterminantCoverage0
