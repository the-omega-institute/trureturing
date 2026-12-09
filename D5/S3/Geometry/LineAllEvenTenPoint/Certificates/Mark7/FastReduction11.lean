/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction11
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction11.checked220
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out220 : List Schedule := []

theorem checked220 : fastSearch 7 11 [3, 4, 2, 0, 1, 5, 6, 7] = out220 := by decide +kernel

def out221 : List Schedule := []

theorem checked221 : fastSearch 7 11 [3, 2, 0, 4, 5, 1, 6, 7] = out221 := by decide +kernel

def out222 : List Schedule := []

theorem checked222 : fastSearch 7 10 [3, 4, 0, 5, 2, 1, 6, 7] = out222 := by decide +kernel

def out223 : List Schedule := []

theorem checked223 : fastSearch 7 10 [3, 4, 0, 2, 5, 6, 1, 7] = out223 := by decide +kernel

def out224 : List Schedule := []

theorem checked224 : fastSearch 7 10 [3, 0, 4, 5, 2, 6, 1, 7] = out224 := by decide +kernel

def out225 : List Schedule := []

theorem checked225 : fastSearch 7 10 [3, 4, 0, 5, 2, 7, 6, 1] = out225 := by decide +kernel

theorem next226 : fastNext 7 [3, 0, 4, 2, 5, 1, 6, 7] = [[[3], [0, 4], [2, 5], [1], [6], [7]], [[3], [0, 4], [2], [5], [1, 6], [7]], [[3], [0], [4], [2, 5], [1, 6], [7]], [[3], [0, 4], [2, 5], [1, 6, 7]]] := by decide +kernel

def out227 : List Schedule := []

theorem checked227 : fastSearch 7 11 [3, 2, 0, 4, 1, 6, 5, 7] = out227 := by decide +kernel

def out228 : List Schedule := []

theorem checked228 : fastSearch 7 11 [3, 0, 4, 2, 1, 6, 5, 7] = out228 := by decide +kernel

def out229 : List Schedule := []

theorem checked229 : fastSearch 7 11 [3, 0, 2, 4, 6, 5, 1, 7] = out229 := by decide +kernel

def out230 : List Schedule := []

theorem checked230 : fastSearch 7 11 [3, 4, 2, 0, 6, 5, 1, 7] = out230 := by decide +kernel

def out231 : List Schedule := []

theorem checked231 : fastSearch 7 11 [3, 4, 2, 0, 1, 5, 7, 6] = out231 := by decide +kernel

def out232 : List Schedule := []

theorem checked232 : fastSearch 7 11 [3, 4, 2, 0, 1, 7, 6, 5] = out232 := by decide +kernel

def out233 : List Schedule := []

theorem checked233 : fastSearch 7 11 [3, 2, 0, 4, 7, 6, 5, 1] = out233 := by decide +kernel

def out234 : List Schedule := []

theorem checked234 : fastSearch 7 11 [3, 0, 4, 2, 7, 6, 5, 1] = out234 := by decide +kernel

def out235 : List Schedule := []

theorem checked235 : fastSearch 7 11 [3, 4, 2, 0, 7, 6, 5, 1] = out235 := by decide +kernel

theorem next236 : fastNext 7 [3, 0, 2, 4, 1, 5, 6, 7] = [[[3], [0, 2, 4], [1], [5], [6], [7]], [[3], [0, 2], [4], [1, 5], [6], [7]], [[3], [0], [2, 4], [1, 5], [6], [7]], [[3], [0, 2], [4], [1], [5, 6], [7]], [[3], [0], [2, 4], [1], [5, 6], [7]], [[3], [0], [2], [4], [1, 5, 6], [7]], [[3], [0, 2, 4], [1, 5, 6], [7]], [[3], [0, 2, 4], [1], [5], [6, 7]], [[3], [0, 2, 4], [1], [5, 6, 7]], [[3], [0, 2], [4], [1, 5, 6, 7]], [[3], [0], [2, 4], [1, 5, 6, 7]], [[3], [0, 2, 4], [1, 5, 6, 7]]] := by decide +kernel

def out237 : List Schedule := []

theorem checked237 : fastSearch 7 11 [3, 2, 0, 5, 1, 4, 6, 7] = out237 := by decide +kernel

def out238 : List Schedule := []

theorem checked238 : fastSearch 7 11 [3, 2, 0, 1, 5, 6, 4, 7] = out238 := by decide +kernel

def out239 : List Schedule := []

theorem checked239 : fastSearch 7 11 [3, 0, 2, 5, 1, 6, 4, 7] = out239 := by decide +kernel

end MarkedDeterminantCoverage7
