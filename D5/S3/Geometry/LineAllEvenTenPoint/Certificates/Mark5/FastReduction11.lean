/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction11
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction11.checked220
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out220 : List Schedule := []

theorem checked220 : fastSearch 5 11 [2, 4, 0, 1, 6, 5, 7, 3] = out220 := by decide +kernel

def out221 : List Schedule := []

theorem checked221 : fastSearch 5 11 [2, 0, 4, 6, 1, 5, 7, 3] = out221 := by decide +kernel

theorem next222 : fastNext 5 [2, 0, 4, 1, 6, 5, 3, 7] = [[[2], [0, 4], [1, 6], [5], [3], [7]], [[2], [0, 4], [1], [6], [5], [3, 7]], [[2], [0], [4], [1, 6], [5], [3, 7]]] := by decide +kernel

def out223 : List Schedule := []

theorem checked223 : fastSearch 5 11 [2, 4, 1, 0, 3, 5, 7, 6] = out223 := by decide +kernel

def out224 : List Schedule := []

theorem checked224 : fastSearch 5 11 [2, 4, 1, 0, 5, 3, 7, 6] = out224 := by decide +kernel

def out225 : List Schedule := []

theorem checked225 : fastSearch 5 11 [2, 4, 1, 0, 3, 7, 5, 6] = out225 := by decide +kernel

def out226 : List Schedule := []

theorem checked226 : fastSearch 5 11 [2, 0, 1, 4, 7, 5, 3, 6] = out226 := by decide +kernel

def out227 : List Schedule := []

theorem checked227 : fastSearch 5 11 [2, 4, 1, 0, 7, 5, 3, 6] = out227 := by decide +kernel

theorem next228 : fastNext 5 [2, 0, 1, 4, 3, 5, 7, 6] = [[[2], [0, 1, 4], [3], [5], [7], [6]], [[2], [0, 1, 4], [3, 5], [7], [6]], [[2], [0, 1, 4], [3], [5, 7], [6]], [[2], [0], [1], [4], [3, 5, 7], [6]], [[2], [0, 1, 4], [3, 5, 7], [6]]] := by decide +kernel

def out229 : List Schedule := []

theorem checked229 : fastSearch 5 11 [4, 2, 0, 1, 3, 5, 7, 6] = out229 := by decide +kernel

def out230 : List Schedule := []

theorem checked230 : fastSearch 5 11 [0, 4, 2, 3, 1, 5, 7, 6] = out230 := by decide +kernel

def out231 : List Schedule := []

theorem checked231 : fastSearch 5 11 [4, 2, 0, 1, 5, 3, 7, 6] = out231 := by decide +kernel

def out232 : List Schedule := []

theorem checked232 : fastSearch 5 11 [4, 2, 0, 5, 3, 1, 7, 6] = out232 := by decide +kernel

def out233 : List Schedule := []

theorem checked233 : fastSearch 5 11 [4, 2, 0, 1, 3, 7, 5, 6] = out233 := by decide +kernel

def out234 : List Schedule := []

theorem checked234 : fastSearch 5 10 [4, 2, 0, 1, 7, 5, 3, 6] = out234 := by decide +kernel

def out235 : List Schedule := [[[[2], [0, 4, 7], [1, 5], [3], [6]], [[2], [7], [4], [0, 5], [1, 3, 6]], [[2, 7], [4], [5], [0, 6], [3], [1]], [[7], [2, 4, 5, 6], [0, 3], [1]], [[7], [6], [5], [4], [2, 3], [0, 1]]]]

theorem checked235 : fastSearch 5 10 [2, 0, 4, 7, 1, 5, 3, 6] = out235 := by decide +kernel

def out236 : List Schedule := []

theorem checked236 : fastSearch 5 10 [0, 4, 2, 7, 1, 5, 3, 6] = out236 := by decide +kernel

def out237 : List Schedule := []

theorem checked237 : fastSearch 5 10 [2, 0, 4, 1, 7, 5, 6, 3] = out237 := by decide +kernel

def out238 : List Schedule := []

theorem checked238 : fastSearch 5 10 [0, 4, 2, 1, 7, 5, 6, 3] = out238 := by decide +kernel

def out239 : List Schedule := []

theorem checked239 : fastSearch 5 10 [0, 2, 4, 7, 1, 5, 6, 3] = out239 := by decide +kernel

end MarkedDeterminantCoverage5
