/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction46
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction46.checked920
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out920 : List Schedule := [[[[5], [0, 1], [3], [4, 7], [2], [6]], [[5], [1], [0, 3, 7], [4], [2], [6]], [[5], [1, 7], [3], [0, 4], [2], [6]], [[5], [7], [1], [3], [4], [0, 2, 6]], [[5, 7], [1, 3, 4, 6], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[5], [0, 1], [3], [4, 7], [2], [6]], [[5], [1], [0, 3, 7], [4], [2], [6]], [[5], [1], [7], [3], [0, 4], [2, 6]], [[5], [1, 7], [3], [4], [0, 6], [2]], [[5, 7], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]]]

theorem checked920 : fastSearch 3 10 [5, 0, 1, 3, 4, 7, 2, 6] = out920 := by decide +kernel

def out921 : List Schedule := []

theorem checked921 : fastSearch 3 10 [5, 0, 4, 3, 1, 7, 2, 6] = out921 := by decide +kernel

theorem next922 : fastNext 3 [0, 5, 1, 3, 4, 2, 7, 6] = [[[0], [5], [1, 3, 4], [2], [7], [6]], [[0, 5], [1], [3], [4], [2, 7], [6]], [[0, 5], [1, 3, 4], [2, 7], [6]]] := by decide +kernel

def out923 : List Schedule := []

theorem checked923 : fastSearch 3 8 [7, 5, 1, 3, 0, 2, 4, 6] = out923 := by decide +kernel

def out924 : List Schedule := []

theorem checked924 : fastSearch 3 8 [5, 1, 7, 3, 2, 0, 4, 6] = out924 := by decide +kernel

def out925 : List Schedule := []

theorem checked925 : fastSearch 3 8 [1, 7, 5, 3, 2, 0, 4, 6] = out925 := by decide +kernel

def out926 : List Schedule := [[[[5], [1, 7], [3], [0, 4], [2], [6]], [[5], [7], [1], [3], [4], [0, 2, 6]], [[5, 7], [1, 3, 4, 6], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[5], [1], [7], [3], [0, 4], [2, 6]], [[5], [1, 7], [3], [4], [0, 6], [2]], [[5, 7], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]]]

theorem checked926 : fastSearch 3 8 [5, 1, 7, 3, 0, 4, 2, 6] = out926 := by decide +kernel

def out927 : List Schedule := []

theorem checked927 : fastSearch 3 8 [1, 7, 5, 3, 0, 4, 2, 6] = out927 := by decide +kernel

def out928 : List Schedule := [[[[1, 5], [7], [3], [4], [2], [0, 6]], [[5], [1, 7], [3], [4], [2, 6], [0]], [[5, 7], [1, 3, 4, 6], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]]]

theorem checked928 : fastSearch 3 8 [1, 5, 7, 3, 4, 2, 0, 6] = out928 := by decide +kernel

def out929 : List Schedule := []

theorem checked929 : fastSearch 3 8 [7, 5, 1, 3, 4, 2, 0, 6] = out929 := by decide +kernel

def out930 : List Schedule := []

theorem checked930 : fastSearch 3 8 [5, 1, 7, 3, 0, 2, 6, 4] = out930 := by decide +kernel

def out931 : List Schedule := []

theorem checked931 : fastSearch 3 8 [1, 7, 5, 3, 0, 2, 6, 4] = out931 := by decide +kernel

def out932 : List Schedule := []

theorem checked932 : fastSearch 3 8 [1, 5, 7, 3, 2, 0, 6, 4] = out932 := by decide +kernel

def out933 : List Schedule := []

theorem checked933 : fastSearch 3 8 [7, 5, 1, 3, 2, 0, 6, 4] = out933 := by decide +kernel

def out934 : List Schedule := []

theorem checked934 : fastSearch 3 8 [1, 5, 7, 3, 0, 6, 4, 2] = out934 := by decide +kernel

def out935 : List Schedule := []

theorem checked935 : fastSearch 3 8 [7, 5, 1, 3, 0, 6, 4, 2] = out935 := by decide +kernel

def out936 : List Schedule := []

theorem checked936 : fastSearch 3 8 [7, 5, 1, 3, 6, 4, 2, 0] = out936 := by decide +kernel

theorem next937 : fastNext 3 [1, 5, 7, 3, 0, 2, 4, 6] = [[[1, 5, 7], [3], [0], [2], [4], [6]], [[1, 5], [7], [3], [0, 2], [4], [6]], [[1], [5, 7], [3], [0, 2], [4], [6]], [[1, 5], [7], [3], [0], [2, 4], [6]], [[1], [5, 7], [3], [0], [2, 4], [6]], [[1], [5], [7], [3], [0, 2, 4], [6]], [[1, 5, 7], [3], [0, 2, 4], [6]], [[1, 5], [7], [3], [0], [2], [4, 6]], [[1], [5, 7], [3], [0], [2], [4, 6]], [[1], [5], [7], [3], [0, 2], [4, 6]], [[1, 5, 7], [3], [0, 2], [4, 6]], [[1], [5], [7], [3], [0], [2, 4, 6]], [[1, 5, 7], [3], [0], [2, 4, 6]], [[1, 5, 7], [3], [0, 2, 4, 6]]] := by decide +kernel

def out938 : List Schedule := [[[[5], [1], [0, 3, 7], [4], [2], [6]], [[5], [1, 7], [3], [0, 4], [2], [6]], [[5], [7], [1], [3], [4], [0, 2, 6]], [[5, 7], [1, 3, 4, 6], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[5], [1], [0, 3, 7], [4], [2], [6]], [[5], [1], [7], [3], [0, 4], [2, 6]], [[5], [1, 7], [3], [4], [0, 6], [2]], [[5, 7], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]]]

theorem checked938 : fastSearch 3 9 [5, 1, 0, 3, 7, 4, 2, 6] = out938 := by decide +kernel

def out939 : List Schedule := [[[[5], [1, 7], [3], [0, 4], [2], [6]], [[5], [7], [1], [3], [4], [0, 2, 6]], [[5, 7], [1, 3, 4, 6], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[5], [1], [7], [3], [0, 4], [2, 6]], [[5], [1, 7], [3], [4], [0, 6], [2]], [[5, 7], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]]]

theorem checked939 : fastSearch 3 9 [5, 1, 7, 3, 0, 4, 2, 6] = out939 := by decide +kernel

end MarkedDeterminantCoverage3
