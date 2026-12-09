/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction10
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction10.checked200
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out200 : List Schedule := []

theorem checked200 : fastSearch 0 10 [0, 2, 1, 5, 7, 4, 6, 3] = out200 := by decide +kernel

def out201 : List Schedule := []

theorem checked201 : fastSearch 0 10 [2, 0, 5, 1, 7, 4, 6, 3] = out201 := by decide +kernel

theorem next202 : fastNext 0 [0, 2, 1, 5, 4, 7, 3, 6] = [[[0], [2], [1, 5], [4, 7], [3], [6]], [[0], [2], [1, 5], [4], [7], [3, 6]], [[0], [2], [1], [5], [4, 7], [3, 6]], [[0, 2], [1, 5], [4, 7], [3, 6]]] := by decide +kernel

theorem next203 : fastNext 0 [0, 2, 1, 4, 5, 3, 7, 6] = [[[0], [2], [1, 4, 5], [3], [7], [6]], [[0, 2], [1, 4, 5], [3], [7], [6]], [[0], [2], [1, 4], [5], [3, 7], [6]], [[0], [2], [1], [4, 5], [3, 7], [6]]] := by decide +kernel

def out204 : List Schedule := []

theorem checked204 : fastSearch 0 12 [2, 0, 4, 1, 5, 3, 7, 6] = out204 := by decide +kernel

def out205 : List Schedule := []

theorem checked205 : fastSearch 0 10 [0, 4, 2, 7, 1, 3, 6, 5] = out205 := by decide +kernel

def out206 : List Schedule := []

theorem checked206 : fastSearch 0 10 [0, 4, 2, 1, 7, 6, 3, 5] = out206 := by decide +kernel

def out207 : List Schedule := []

theorem checked207 : fastSearch 0 10 [0, 2, 4, 7, 1, 6, 3, 5] = out207 := by decide +kernel

def out208 : List Schedule := []

theorem checked208 : fastSearch 0 10 [4, 2, 0, 7, 1, 6, 3, 5] = out208 := by decide +kernel

theorem next209 : fastNext 0 [0, 2, 4, 1, 7, 3, 6, 5] = [[[0], [2, 4], [1, 7], [3], [6], [5]], [[0], [2, 4], [1], [7], [3, 6], [5]], [[0], [2], [4], [1, 7], [3, 6], [5]], [[0, 2, 4], [1, 7], [3, 6], [5]]] := by decide +kernel

theorem next210 : fastNext 0 [0, 2, 1, 4, 3, 7, 6, 5] = [[[0], [2], [1, 4], [3, 7], [6], [5]]] := by decide +kernel

def out211 : List Schedule := []

theorem checked211 : fastSearch 0 12 [2, 0, 1, 4, 3, 7, 6, 5] = out211 := by decide +kernel

def out212 : List Schedule := []

theorem checked212 : fastSearch 0 12 [2, 0, 1, 4, 7, 6, 5, 3] = out212 := by decide +kernel

def out213 : List Schedule := []

theorem checked213 : fastSearch 0 12 [2, 0, 4, 1, 7, 6, 5, 3] = out213 := by decide +kernel

theorem next214 : fastNext 0 [0, 2, 1, 4, 3, 5, 6, 7] = [[[0], [2], [1, 4], [3, 5], [6], [7]], [[0], [2], [1, 4], [3], [5, 6], [7]], [[0], [2], [1], [4], [3, 5, 6], [7]], [[0, 2], [1], [4], [3, 5, 6], [7]], [[0], [2], [1, 4], [3], [5], [6, 7]], [[0], [2], [1], [4], [3, 5], [6, 7]], [[0, 2], [1, 4], [3, 5], [6, 7]], [[0], [2], [1], [4], [3], [5, 6, 7]], [[0, 2], [1], [4], [3], [5, 6, 7]], [[0, 2], [1], [4], [3, 5, 6, 7]], [[0, 2], [1, 4], [3, 5, 6, 7]]] := by decide +kernel

def out215 : List Schedule := []

theorem checked215 : fastSearch 0 11 [0, 4, 5, 3, 1, 2, 6, 7] = out215 := by decide +kernel

def out216 : List Schedule := []

theorem checked216 : fastSearch 0 11 [4, 0, 5, 3, 1, 2, 6, 7] = out216 := by decide +kernel

def out217 : List Schedule := []

theorem checked217 : fastSearch 0 11 [0, 4, 3, 1, 5, 6, 2, 7] = out217 := by decide +kernel

def out218 : List Schedule := []

theorem checked218 : fastSearch 0 10 [0, 4, 5, 1, 6, 3, 2, 7] = out218 := by decide +kernel

def out219 : List Schedule := []

theorem checked219 : fastSearch 0 10 [0, 4, 5, 1, 3, 6, 7, 2] = out219 := by decide +kernel

end MarkedDeterminantCoverage0
