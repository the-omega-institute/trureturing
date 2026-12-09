/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction46
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction46.checked920
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out920 : List Schedule := []

theorem checked920 : fastSearch 0 10 [3, 0, 1, 6, 7, 4, 2, 5] = out920 := by decide +kernel

theorem next921 : fastNext 0 [0, 3, 1, 6, 2, 4, 7, 5] = [[[0], [3], [1, 6], [2, 4], [7], [5]], [[0], [3], [1, 6], [2], [4, 7], [5]], [[0], [3], [1], [6], [2, 4, 7], [5]], [[0, 3], [1], [6], [2, 4, 7], [5]]] := by decide +kernel

def out922 : List Schedule := []

theorem checked922 : fastSearch 0 11 [0, 3, 1, 2, 6, 7, 5, 4] = out922 := by decide +kernel

def out923 : List Schedule := []

theorem checked923 : fastSearch 0 11 [3, 0, 1, 2, 6, 7, 5, 4] = out923 := by decide +kernel

def out924 : List Schedule := []

theorem checked924 : fastSearch 0 11 [0, 3, 6, 2, 1, 7, 5, 4] = out924 := by decide +kernel

def out925 : List Schedule := []

theorem checked925 : fastSearch 0 11 [3, 0, 6, 2, 1, 7, 5, 4] = out925 := by decide +kernel

theorem next926 : fastNext 0 [0, 3, 1, 2, 6, 4, 5, 7] = [[[0], [3], [1, 2, 6], [4], [5], [7]], [[0, 3], [1, 2, 6], [4], [5], [7]], [[0], [3], [1, 2], [6], [4, 5], [7]], [[0], [3], [1], [2, 6], [4, 5], [7]], [[0], [3], [1, 2], [6], [4], [5, 7]], [[0], [3], [1], [2, 6], [4], [5, 7]], [[0], [3], [1], [2], [6], [4, 5, 7]], [[0, 3], [1], [2], [6], [4, 5, 7]], [[0], [3], [1, 2, 6], [4, 5, 7]], [[0, 3], [1, 2, 6], [4, 5, 7]]] := by decide +kernel

def out927 : List Schedule := []

theorem checked927 : fastSearch 0 11 [0, 6, 3, 1, 4, 2, 5, 7] = out927 := by decide +kernel

def out928 : List Schedule := []

theorem checked928 : fastSearch 0 11 [0, 3, 1, 6, 4, 5, 2, 7] = out928 := by decide +kernel

def out929 : List Schedule := []

theorem checked929 : fastSearch 0 11 [0, 1, 6, 3, 4, 5, 2, 7] = out929 := by decide +kernel

def out930 : List Schedule := []

theorem checked930 : fastSearch 0 11 [6, 3, 1, 0, 4, 5, 2, 7] = out930 := by decide +kernel

def out931 : List Schedule := []

theorem checked931 : fastSearch 0 11 [0, 3, 1, 6, 4, 2, 7, 5] = out931 := by decide +kernel

def out932 : List Schedule := []

theorem checked932 : fastSearch 0 11 [0, 1, 6, 3, 4, 2, 7, 5] = out932 := by decide +kernel

def out933 : List Schedule := []

theorem checked933 : fastSearch 0 11 [6, 3, 1, 0, 4, 2, 7, 5] = out933 := by decide +kernel

def out934 : List Schedule := []

theorem checked934 : fastSearch 0 11 [0, 1, 3, 6, 4, 7, 5, 2] = out934 := by decide +kernel

def out935 : List Schedule := []

theorem checked935 : fastSearch 0 11 [1, 0, 3, 6, 4, 7, 5, 2] = out935 := by decide +kernel

def out936 : List Schedule := []

theorem checked936 : fastSearch 0 11 [3, 1, 0, 6, 4, 7, 5, 2] = out936 := by decide +kernel

def out937 : List Schedule := []

theorem checked937 : fastSearch 0 11 [0, 6, 3, 1, 4, 7, 5, 2] = out937 := by decide +kernel

def out938 : List Schedule := []

theorem checked938 : fastSearch 0 11 [6, 3, 1, 0, 4, 7, 5, 2] = out938 := by decide +kernel

theorem next939 : fastNext 0 [0, 1, 3, 6, 4, 2, 5, 7] = [[[0], [1, 3, 6], [4], [2], [5], [7]], [[0], [1, 3], [6], [4], [2, 5], [7]], [[0], [1], [3, 6], [4], [2, 5], [7]], [[0, 1, 3, 6], [4], [2, 5], [7]], [[0], [1, 3], [6], [4], [2], [5, 7]], [[0], [1], [3, 6], [4], [2], [5, 7]], [[0, 1, 3, 6], [4], [2], [5, 7]], [[0], [1], [3], [6], [4], [2, 5, 7]], [[0, 1], [3], [6], [4], [2, 5, 7]], [[0, 1, 3], [6], [4], [2, 5, 7]], [[0], [1, 3, 6], [4], [2, 5, 7]], [[0, 1, 3, 6], [4], [2, 5, 7]]] := by decide +kernel

end MarkedDeterminantCoverage0
