/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction11
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction11.checked220
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out220 : List Schedule := []

theorem checked220 : fastSearch 0 10 [0, 4, 1, 5, 6, 3, 7, 2] = out220 := by decide +kernel

def out221 : List Schedule := []

theorem checked221 : fastSearch 0 10 [4, 0, 5, 1, 6, 3, 7, 2] = out221 := by decide +kernel

theorem next222 : fastNext 0 [0, 4, 1, 5, 3, 6, 2, 7] = [[[0], [4], [1, 5], [3, 6], [2], [7]], [[0], [4], [1, 5], [3], [6], [2, 7]], [[0], [4], [1], [5], [3, 6], [2, 7]], [[0, 4], [1, 5], [3, 6], [2, 7]]] := by decide +kernel

def out223 : List Schedule := []

theorem checked223 : fastSearch 0 11 [0, 4, 3, 1, 5, 2, 7, 6] = out223 := by decide +kernel

def out224 : List Schedule := []

theorem checked224 : fastSearch 0 11 [0, 4, 1, 5, 3, 2, 7, 6] = out224 := by decide +kernel

def out225 : List Schedule := []

theorem checked225 : fastSearch 0 11 [0, 4, 1, 3, 5, 7, 6, 2] = out225 := by decide +kernel

def out226 : List Schedule := []

theorem checked226 : fastSearch 0 11 [4, 0, 1, 3, 5, 7, 6, 2] = out226 := by decide +kernel

def out227 : List Schedule := []

theorem checked227 : fastSearch 0 11 [0, 4, 5, 3, 1, 7, 6, 2] = out227 := by decide +kernel

def out228 : List Schedule := []

theorem checked228 : fastSearch 0 11 [4, 0, 5, 3, 1, 7, 6, 2] = out228 := by decide +kernel

theorem next229 : fastNext 0 [0, 4, 1, 3, 5, 2, 6, 7] = [[[0], [4], [1, 3, 5], [2], [6], [7]], [[0, 4], [1, 3, 5], [2], [6], [7]], [[0], [4], [1, 3], [5], [2, 6], [7]], [[0], [4], [1], [3, 5], [2, 6], [7]], [[0], [4], [1, 3], [5], [2], [6, 7]], [[0], [4], [1], [3, 5], [2], [6, 7]], [[0], [4], [1], [3], [5], [2, 6, 7]], [[0, 4], [1], [3], [5], [2, 6, 7]], [[0], [4], [1, 3, 5], [2, 6, 7]], [[0, 4], [1, 3, 5], [2, 6, 7]]] := by decide +kernel

def out230 : List Schedule := []

theorem checked230 : fastSearch 0 11 [0, 4, 3, 1, 6, 2, 5, 7] = out230 := by decide +kernel

def out231 : List Schedule := []

theorem checked231 : fastSearch 0 11 [0, 4, 3, 1, 2, 6, 7, 5] = out231 := by decide +kernel

def out232 : List Schedule := []

theorem checked232 : fastSearch 0 11 [0, 4, 1, 3, 6, 2, 7, 5] = out232 := by decide +kernel

def out233 : List Schedule := []

theorem checked233 : fastSearch 0 11 [4, 0, 3, 1, 6, 2, 7, 5] = out233 := by decide +kernel

theorem next234 : fastNext 0 [0, 4, 1, 3, 2, 6, 5, 7] = [[[0], [4], [1, 3], [2, 6], [5], [7]], [[0], [4], [1, 3], [2], [6], [5, 7]], [[0], [4], [1], [3], [2, 6], [5, 7]], [[0, 4], [1, 3], [2, 6], [5, 7]]] := by decide +kernel

def out235 : List Schedule := []

theorem checked235 : fastSearch 0 11 [0, 4, 1, 6, 3, 5, 2, 7] = out235 := by decide +kernel

def out236 : List Schedule := []

theorem checked236 : fastSearch 0 11 [0, 4, 1, 3, 6, 5, 7, 2] = out236 := by decide +kernel

def out237 : List Schedule := []

theorem checked237 : fastSearch 0 11 [0, 1, 4, 6, 3, 5, 7, 2] = out237 := by decide +kernel

def out238 : List Schedule := []

theorem checked238 : fastSearch 0 11 [4, 1, 0, 6, 3, 5, 7, 2] = out238 := by decide +kernel

theorem next239 : fastNext 0 [0, 1, 4, 3, 6, 5, 2, 7] = [[[0], [1, 4], [3, 6], [5], [2], [7]], [[0], [1, 4], [3], [6], [5], [2, 7]], [[0], [1], [4], [3, 6], [5], [2, 7]], [[0, 1, 4], [3, 6], [5], [2, 7]]] := by decide +kernel

end MarkedDeterminantCoverage0
