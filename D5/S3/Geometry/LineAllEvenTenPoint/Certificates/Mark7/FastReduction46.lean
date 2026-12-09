/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction46
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction46.next920
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next920 : fastNext 7 [2, 3, 0, 5, 6, 1, 4, 7] = [[[2, 3], [0, 5], [6], [1], [4], [7]], [[2, 3], [0], [5, 6], [1], [4], [7]], [[2], [3], [0, 5, 6], [1], [4], [7]], [[2, 3], [0], [5], [6], [1, 4], [7]], [[2], [3], [0, 5], [6], [1, 4], [7]], [[2], [3], [0], [5, 6], [1, 4], [7]], [[2, 3], [0, 5, 6], [1, 4], [7]], [[2], [3], [0, 5, 6], [1], [4, 7]], [[2, 3], [0, 5], [6], [1, 4, 7]], [[2, 3], [0], [5, 6], [1, 4, 7]], [[2], [3], [0, 5, 6], [1, 4, 7]], [[2, 3], [0, 5, 6], [1, 4, 7]]] := by decide +kernel

def out921 : List Schedule := []

theorem checked921 : fastSearch 7 10 [2, 0, 5, 3, 6, 1, 4, 7] = out921 := by decide +kernel

def out922 : List Schedule := []

theorem checked922 : fastSearch 7 10 [2, 5, 3, 0, 1, 6, 7, 4] = out922 := by decide +kernel

theorem next923 : fastNext 7 [2, 0, 3, 5, 1, 6, 4, 7] = [[[2], [0, 3, 5], [1], [6], [4], [7]], [[2], [0, 3], [5], [1, 6], [4], [7]], [[2], [0], [3, 5], [1, 6], [4], [7]], [[2], [0, 3, 5], [1], [6], [4, 7]]] := by decide +kernel

def out924 : List Schedule := []

theorem checked924 : fastSearch 7 11 [2, 3, 0, 5, 1, 7, 6, 4] = out924 := by decide +kernel

theorem next925 : fastNext 7 [2, 0, 3, 1, 5, 4, 6, 7] = [[[2], [0, 3], [1, 5], [4], [6], [7]], [[2], [0, 3], [1], [5], [4, 6], [7]], [[2], [0], [3], [1, 5], [4, 6], [7]], [[2], [0, 3], [1, 5], [4, 6, 7]]] := by decide +kernel

def out926 : List Schedule := []

theorem checked926 : fastSearch 7 11 [2, 5, 1, 0, 3, 4, 6, 7] = out926 := by decide +kernel

def out927 : List Schedule := []

theorem checked927 : fastSearch 7 10 [2, 5, 0, 4, 1, 3, 6, 7] = out927 := by decide +kernel

def out928 : List Schedule := []

theorem checked928 : fastSearch 7 10 [2, 5, 0, 1, 4, 6, 3, 7] = out928 := by decide +kernel

def out929 : List Schedule := []

theorem checked929 : fastSearch 7 10 [2, 5, 0, 4, 1, 7, 6, 3] = out929 := by decide +kernel

theorem next930 : fastNext 7 [2, 0, 5, 1, 4, 3, 6, 7] = [[[2], [0, 5], [1, 4], [3], [6], [7]], [[2], [0, 5], [1], [4], [3, 6], [7]], [[2], [0], [5], [1, 4], [3, 6], [7]], [[2], [0, 5], [1, 4], [3, 6, 7]]] := by decide +kernel

def out931 : List Schedule := []

theorem checked931 : fastSearch 7 10 [2, 5, 0, 3, 1, 6, 4, 7] = out931 := by decide +kernel

def out932 : List Schedule := []

theorem checked932 : fastSearch 7 9 [5, 2, 1, 0, 6, 3, 4, 7] = out932 := by decide +kernel

def out933 : List Schedule := []

theorem checked933 : fastSearch 7 9 [5, 2, 0, 6, 1, 3, 4, 7] = out933 := by decide +kernel

def out934 : List Schedule := []

theorem checked934 : fastSearch 7 9 [2, 5, 6, 1, 0, 3, 4, 7] = out934 := by decide +kernel

def out935 : List Schedule := []

theorem checked935 : fastSearch 7 9 [5, 2, 0, 1, 6, 4, 3, 7] = out935 := by decide +kernel

def out936 : List Schedule := []

theorem checked936 : fastSearch 7 9 [2, 5, 1, 0, 6, 4, 3, 7] = out936 := by decide +kernel

def out937 : List Schedule := []

theorem checked937 : fastSearch 7 9 [2, 5, 0, 6, 1, 4, 3, 7] = out937 := by decide +kernel

def out938 : List Schedule := []

theorem checked938 : fastSearch 7 9 [5, 2, 6, 1, 0, 4, 3, 7] = out938 := by decide +kernel

def out939 : List Schedule := []

theorem checked939 : fastSearch 7 9 [2, 5, 6, 1, 0, 3, 7, 4] = out939 := by decide +kernel

end MarkedDeterminantCoverage7
