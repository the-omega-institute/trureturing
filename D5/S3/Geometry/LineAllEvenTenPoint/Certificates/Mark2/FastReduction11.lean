/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction11
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction11.checked220
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out220 : List Schedule := []

theorem checked220 : fastSearch 2 9 [1, 6, 2, 3, 0, 7, 5, 4] = out220 := by decide +kernel

def out221 : List Schedule := []

theorem checked221 : fastSearch 2 9 [1, 6, 2, 0, 7, 3, 5, 4] = out221 := by decide +kernel

def out222 : List Schedule := []

theorem checked222 : fastSearch 2 9 [6, 1, 2, 7, 3, 0, 5, 4] = out222 := by decide +kernel

theorem next223 : fastNext 2 [1, 6, 2, 0, 3, 7, 4, 5] = [[[1, 6], [2], [0, 3], [7], [4], [5]], [[1, 6], [2], [0], [3, 7], [4], [5]], [[1], [6], [2], [0, 3, 7], [4], [5]], [[1, 6], [2], [0], [3], [7], [4, 5]], [[1], [6], [2], [0, 3], [7], [4, 5]], [[1], [6], [2], [0], [3, 7], [4, 5]], [[1, 6], [2], [0, 3, 7], [4, 5]]] := by decide +kernel

def out224 : List Schedule := []

theorem checked224 : fastSearch 2 10 [1, 0, 2, 6, 7, 3, 5, 4] = out224 := by decide +kernel

def out225 : List Schedule := []

theorem checked225 : fastSearch 2 10 [1, 6, 2, 0, 7, 3, 5, 4] = out225 := by decide +kernel

theorem next226 : fastNext 2 [1, 0, 2, 6, 3, 7, 4, 5] = [[[1], [0, 2, 6], [3], [7], [4], [5]], [[1], [0], [2], [6], [3, 7], [4, 5]], [[1], [0, 2, 6], [3, 7], [4, 5]]] := by decide +kernel

def out227 : List Schedule := []

theorem checked227 : fastSearch 2 11 [1, 6, 3, 2, 0, 7, 4, 5] = out227 := by decide +kernel

theorem next228 : fastNext 2 [1, 0, 2, 3, 6, 4, 7, 5] = [[[1], [0, 2, 3], [6], [4], [7], [5]], [[1], [0], [2], [3, 6], [4, 7], [5]], [[1], [0, 2, 3, 6], [4, 7], [5]]] := by decide +kernel

def out229 : List Schedule := []

theorem checked229 : fastSearch 2 12 [1, 3, 2, 0, 6, 4, 7, 5] = out229 := by decide +kernel

def out230 : List Schedule := []

theorem checked230 : fastSearch 2 12 [1, 0, 6, 4, 3, 2, 7, 5] = out230 := by decide +kernel

def out231 : List Schedule := []

theorem checked231 : fastSearch 2 12 [1, 6, 4, 3, 2, 0, 7, 5] = out231 := by decide +kernel

theorem next232 : fastNext 2 [1, 0, 2, 3, 4, 6, 5, 7] = [[[1], [0, 2, 3], [4], [6], [5], [7]], [[1], [0], [2], [3, 4, 6], [5], [7]], [[1], [0, 2], [3, 4, 6], [5], [7]], [[1], [0, 2, 3, 4, 6], [5], [7]], [[1], [0], [2], [3, 4], [6], [5, 7]], [[1], [0, 2, 3, 4], [6], [5, 7]], [[1], [0], [2], [3], [4, 6], [5, 7]], [[1], [0, 2, 3], [4, 6], [5, 7]], [[1], [0], [2, 3, 4, 6], [5, 7]], [[1], [0, 2, 3, 4, 6], [5, 7]]] := by decide +kernel

def out233 : List Schedule := []

theorem checked233 : fastSearch 2 13 [3, 2, 1, 0, 4, 6, 5, 7] = out233 := by decide +kernel

def out234 : List Schedule := []

theorem checked234 : fastSearch 2 11 [4, 0, 2, 3, 1, 6, 5, 7] = out234 := by decide +kernel

def out235 : List Schedule := []

theorem checked235 : fastSearch 2 11 [4, 0, 2, 1, 6, 3, 5, 7] = out235 := by decide +kernel

def out236 : List Schedule := []

theorem checked236 : fastSearch 2 11 [0, 4, 2, 6, 3, 1, 5, 7] = out236 := by decide +kernel

def out237 : List Schedule := []

theorem checked237 : fastSearch 2 11 [4, 0, 2, 1, 3, 6, 7, 5] = out237 := by decide +kernel

def out238 : List Schedule := []

theorem checked238 : fastSearch 2 11 [0, 4, 2, 3, 1, 6, 7, 5] = out238 := by decide +kernel

def out239 : List Schedule := []

theorem checked239 : fastSearch 2 10 [4, 0, 2, 6, 1, 3, 7, 5] = out239 := by decide +kernel

end MarkedDeterminantCoverage2
