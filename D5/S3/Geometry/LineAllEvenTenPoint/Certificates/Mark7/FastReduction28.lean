/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction28
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction28.checked560
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out560 : List Schedule := []

theorem checked560 : fastSearch 7 10 [2, 4, 0, 5, 3, 1, 6, 7] = out560 := by decide +kernel

def out561 : List Schedule := []

theorem checked561 : fastSearch 7 10 [2, 0, 5, 4, 3, 1, 6, 7] = out561 := by decide +kernel

def out562 : List Schedule := []

theorem checked562 : fastSearch 7 10 [2, 0, 5, 4, 1, 6, 3, 7] = out562 := by decide +kernel

def out563 : List Schedule := []

theorem checked563 : fastSearch 7 10 [2, 0, 4, 5, 6, 3, 1, 7] = out563 := by decide +kernel

def out564 : List Schedule := []

theorem checked564 : fastSearch 7 10 [2, 5, 4, 0, 6, 3, 1, 7] = out564 := by decide +kernel

def out565 : List Schedule := []

theorem checked565 : fastSearch 7 10 [2, 5, 4, 0, 1, 3, 7, 6] = out565 := by decide +kernel

def out566 : List Schedule := []

theorem checked566 : fastSearch 7 10 [2, 5, 4, 0, 1, 7, 6, 3] = out566 := by decide +kernel

def out567 : List Schedule := []

theorem checked567 : fastSearch 7 10 [2, 4, 0, 5, 7, 6, 3, 1] = out567 := by decide +kernel

def out568 : List Schedule := []

theorem checked568 : fastSearch 7 10 [2, 0, 5, 4, 7, 6, 3, 1] = out568 := by decide +kernel

def out569 : List Schedule := []

theorem checked569 : fastSearch 7 10 [2, 5, 4, 0, 7, 6, 3, 1] = out569 := by decide +kernel

theorem next570 : fastNext 7 [2, 0, 4, 5, 1, 3, 6, 7] = [[[2], [0, 4, 5], [1], [3], [6], [7]], [[2], [0, 4], [5], [1, 3], [6], [7]], [[2], [0], [4, 5], [1, 3], [6], [7]], [[2], [0, 4], [5], [1], [3, 6], [7]], [[2], [0], [4, 5], [1], [3, 6], [7]], [[2], [0], [4], [5], [1, 3, 6], [7]], [[2], [0, 4, 5], [1, 3, 6], [7]], [[2], [0, 4, 5], [1], [3], [6, 7]], [[2], [0, 4, 5], [1], [3, 6, 7]], [[2], [0, 4], [5], [1, 3, 6, 7]], [[2], [0], [4, 5], [1, 3, 6, 7]], [[2], [0, 4, 5], [1, 3, 6, 7]]] := by decide +kernel

def out571 : List Schedule := []

theorem checked571 : fastSearch 7 10 [4, 0, 5, 2, 1, 3, 6, 7] = out571 := by decide +kernel

def out572 : List Schedule := []

theorem checked572 : fastSearch 7 10 [4, 0, 2, 5, 3, 1, 6, 7] = out572 := by decide +kernel

def out573 : List Schedule := []

theorem checked573 : fastSearch 7 10 [0, 4, 5, 2, 3, 1, 6, 7] = out573 := by decide +kernel

def out574 : List Schedule := []

theorem checked574 : fastSearch 7 10 [4, 0, 2, 5, 1, 6, 3, 7] = out574 := by decide +kernel

def out575 : List Schedule := []

theorem checked575 : fastSearch 7 10 [0, 4, 5, 2, 1, 6, 3, 7] = out575 := by decide +kernel

def out576 : List Schedule := []

theorem checked576 : fastSearch 7 10 [0, 4, 2, 5, 6, 3, 1, 7] = out576 := by decide +kernel

def out577 : List Schedule := []

theorem checked577 : fastSearch 7 10 [4, 0, 5, 2, 6, 3, 1, 7] = out577 := by decide +kernel

def out578 : List Schedule := []

theorem checked578 : fastSearch 7 10 [4, 0, 5, 2, 3, 1, 7, 6] = out578 := by decide +kernel

def out579 : List Schedule := []

theorem checked579 : fastSearch 7 10 [4, 0, 5, 2, 1, 7, 6, 3] = out579 := by decide +kernel

end MarkedDeterminantCoverage7
