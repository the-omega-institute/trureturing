/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction11
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction11.checked220
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out220 : List Schedule := []

theorem checked220 : fastSearch 1 11 [0, 6, 3, 1, 4, 7, 5, 2] = out220 := by decide +kernel

def out221 : List Schedule := []

theorem checked221 : fastSearch 1 11 [6, 3, 1, 0, 4, 7, 5, 2] = out221 := by decide +kernel

theorem next222 : fastNext 1 [0, 1, 3, 6, 4, 2, 5, 7] = [[[0, 1, 3], [6], [4], [2], [5], [7]], [[0], [1], [3, 6], [4], [2, 5], [7]], [[0, 1, 3, 6], [4], [2, 5], [7]], [[0], [1], [3, 6], [4], [2], [5, 7]], [[0, 1, 3, 6], [4], [2], [5, 7]], [[0], [1], [3], [6], [4], [2, 5, 7]], [[0, 1], [3], [6], [4], [2, 5, 7]], [[0], [1, 3], [6], [4], [2, 5, 7]], [[0, 1, 3], [6], [4], [2, 5, 7]], [[0], [1, 3, 6], [4], [2, 5, 7]], [[0, 1, 3, 6], [4], [2, 5, 7]]] := by decide +kernel

def out223 : List Schedule := []

theorem checked223 : fastSearch 1 11 [1, 6, 3, 0, 4, 2, 5, 7] = out223 := by decide +kernel

def out224 : List Schedule := []

theorem checked224 : fastSearch 1 11 [1, 3, 0, 6, 4, 5, 2, 7] = out224 := by decide +kernel

def out225 : List Schedule := []

theorem checked225 : fastSearch 1 11 [1, 0, 6, 3, 4, 5, 2, 7] = out225 := by decide +kernel

def out226 : List Schedule := []

theorem checked226 : fastSearch 1 11 [1, 3, 0, 6, 4, 2, 7, 5] = out226 := by decide +kernel

def out227 : List Schedule := []

theorem checked227 : fastSearch 1 11 [1, 0, 6, 3, 4, 2, 7, 5] = out227 := by decide +kernel

def out228 : List Schedule := []

theorem checked228 : fastSearch 1 11 [1, 6, 3, 0, 4, 7, 5, 2] = out228 := by decide +kernel

theorem next229 : fastNext 1 [1, 0, 3, 6, 4, 2, 5, 7] = [[[1], [0, 3, 6], [4], [2], [5], [7]], [[1], [0, 3], [6], [4], [2, 5], [7]], [[1], [0], [3, 6], [4], [2, 5], [7]], [[1], [0, 3], [6], [4], [2], [5, 7]], [[1], [0], [3, 6], [4], [2], [5, 7]], [[1], [0], [3], [6], [4], [2, 5, 7]], [[1], [0, 3, 6], [4], [2, 5, 7]]] := by decide +kernel

def out230 : List Schedule := []

theorem checked230 : fastSearch 1 12 [0, 3, 1, 6, 4, 2, 5, 7] = out230 := by decide +kernel

def out231 : List Schedule := []

theorem checked231 : fastSearch 1 12 [3, 1, 0, 6, 4, 2, 5, 7] = out231 := by decide +kernel

def out232 : List Schedule := []

theorem checked232 : fastSearch 1 11 [3, 1, 0, 4, 2, 6, 7, 5] = out232 := by decide +kernel

def out233 : List Schedule := []

theorem checked233 : fastSearch 1 11 [0, 1, 4, 3, 6, 2, 7, 5] = out233 := by decide +kernel

def out234 : List Schedule := []

theorem checked234 : fastSearch 1 11 [4, 3, 1, 0, 6, 2, 7, 5] = out234 := by decide +kernel

def out235 : List Schedule := []

theorem checked235 : fastSearch 1 11 [0, 1, 4, 3, 2, 7, 6, 5] = out235 := by decide +kernel

def out236 : List Schedule := []

theorem checked236 : fastSearch 1 11 [4, 3, 1, 0, 2, 7, 6, 5] = out236 := by decide +kernel

def out237 : List Schedule := []

theorem checked237 : fastSearch 1 11 [0, 1, 3, 4, 7, 6, 2, 5] = out237 := by decide +kernel

def out238 : List Schedule := []

theorem checked238 : fastSearch 1 11 [1, 0, 3, 4, 7, 6, 2, 5] = out238 := by decide +kernel

def out239 : List Schedule := []

theorem checked239 : fastSearch 1 11 [0, 3, 1, 4, 7, 6, 2, 5] = out239 := by decide +kernel

end MarkedDeterminantCoverage1
