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
set_option Elab.async false

def out920 : List Schedule := []

def out922 : List Schedule := []

def out923 : List Schedule := []

def out924 : List Schedule := []

private theorem checkedBatch920 :
    (decide (fastSearch 0 10 [3, 0, 1, 6, 7, 4, 2, 5] = out920) = true) ∧
    (decide (fastNext 0 [0, 3, 1, 6, 2, 4, 7, 5] = [[[0], [3], [1, 6], [2, 4], [7], [5]],
      [[0], [3], [1, 6], [2], [4, 7], [5]],
      [[0], [3], [1], [6], [2, 4, 7], [5]],
      [[0, 3], [1], [6], [2, 4, 7], [5]]]) = true) ∧
    (decide (fastSearch 0 11 [0, 3, 1, 2, 6, 7, 5, 4] = out922) = true) ∧
    (decide (fastSearch 0 11 [3, 0, 1, 2, 6, 7, 5, 4] = out923) = true) ∧
    (decide (fastSearch 0 11 [0, 3, 6, 2, 1, 7, 5, 4] = out924) = true) := by decide +kernel

theorem checked920 : fastSearch 0 10 [3, 0, 1, 6, 7, 4, 2, 5] = out920 :=
  of_decide_eq_true checkedBatch920.1

theorem next921 : fastNext 0 [0, 3, 1, 6, 2, 4, 7, 5] = [[[0], [3], [1, 6], [2, 4], [7], [5]], [[0], [3], [1, 6], [2], [4, 7], [5]], [[0], [3], [1], [6], [2, 4, 7], [5]], [[0, 3], [1], [6], [2, 4, 7], [5]]] :=
  of_decide_eq_true checkedBatch920.2.1

theorem checked922 : fastSearch 0 11 [0, 3, 1, 2, 6, 7, 5, 4] = out922 :=
  of_decide_eq_true checkedBatch920.2.2.1

theorem checked923 : fastSearch 0 11 [3, 0, 1, 2, 6, 7, 5, 4] = out923 :=
  of_decide_eq_true checkedBatch920.2.2.2.1

theorem checked924 : fastSearch 0 11 [0, 3, 6, 2, 1, 7, 5, 4] = out924 :=
  of_decide_eq_true checkedBatch920.2.2.2.2

def out925 : List Schedule := []

def out927 : List Schedule := []

def out928 : List Schedule := []

def out929 : List Schedule := []

private theorem checkedBatch925 :
    (decide (fastSearch 0 11 [3, 0, 6, 2, 1, 7, 5, 4] = out925) = true) ∧
    (decide (fastNext 0 [0, 3, 1, 2, 6, 4, 5, 7] = [[[0], [3], [1, 2, 6], [4], [5], [7]],
      [[0, 3], [1, 2, 6], [4], [5], [7]],
      [[0], [3], [1, 2], [6], [4, 5], [7]],
      [[0], [3], [1], [2, 6], [4, 5], [7]],
      [[0], [3], [1, 2], [6], [4], [5, 7]],
      [[0], [3], [1], [2, 6], [4], [5, 7]],
      [[0], [3], [1], [2], [6], [4, 5, 7]],
      [[0, 3], [1], [2], [6], [4, 5, 7]],
      [[0], [3], [1, 2, 6], [4, 5, 7]],
      [[0, 3], [1, 2, 6], [4, 5, 7]]]) = true) ∧
    (decide (fastSearch 0 11 [0, 6, 3, 1, 4, 2, 5, 7] = out927) = true) ∧
    (decide (fastSearch 0 11 [0, 3, 1, 6, 4, 5, 2, 7] = out928) = true) ∧
    (decide (fastSearch 0 11 [0, 1, 6, 3, 4, 5, 2, 7] = out929) = true) := by decide +kernel

theorem checked925 : fastSearch 0 11 [3, 0, 6, 2, 1, 7, 5, 4] = out925 :=
  of_decide_eq_true checkedBatch925.1

theorem next926 : fastNext 0 [0, 3, 1, 2, 6, 4, 5, 7] = [[[0], [3], [1, 2, 6], [4], [5], [7]], [[0, 3], [1, 2, 6], [4], [5], [7]], [[0], [3], [1, 2], [6], [4, 5], [7]], [[0], [3], [1], [2, 6], [4, 5], [7]], [[0], [3], [1, 2], [6], [4], [5, 7]], [[0], [3], [1], [2, 6], [4], [5, 7]], [[0], [3], [1], [2], [6], [4, 5, 7]], [[0, 3], [1], [2], [6], [4, 5, 7]], [[0], [3], [1, 2, 6], [4, 5, 7]], [[0, 3], [1, 2, 6], [4, 5, 7]]] :=
  of_decide_eq_true checkedBatch925.2.1

theorem checked927 : fastSearch 0 11 [0, 6, 3, 1, 4, 2, 5, 7] = out927 :=
  of_decide_eq_true checkedBatch925.2.2.1

theorem checked928 : fastSearch 0 11 [0, 3, 1, 6, 4, 5, 2, 7] = out928 :=
  of_decide_eq_true checkedBatch925.2.2.2.1

theorem checked929 : fastSearch 0 11 [0, 1, 6, 3, 4, 5, 2, 7] = out929 :=
  of_decide_eq_true checkedBatch925.2.2.2.2

def out930 : List Schedule := []

def out931 : List Schedule := []

def out932 : List Schedule := []

def out933 : List Schedule := []

def out934 : List Schedule := []

private theorem checkedBatch930 :
    (decide (fastSearch 0 11 [6, 3, 1, 0, 4, 5, 2, 7] = out930) = true) ∧
    (decide (fastSearch 0 11 [0, 3, 1, 6, 4, 2, 7, 5] = out931) = true) ∧
    (decide (fastSearch 0 11 [0, 1, 6, 3, 4, 2, 7, 5] = out932) = true) ∧
    (decide (fastSearch 0 11 [6, 3, 1, 0, 4, 2, 7, 5] = out933) = true) ∧
    (decide (fastSearch 0 11 [0, 1, 3, 6, 4, 7, 5, 2] = out934) = true) := by decide +kernel

theorem checked930 : fastSearch 0 11 [6, 3, 1, 0, 4, 5, 2, 7] = out930 :=
  of_decide_eq_true checkedBatch930.1

theorem checked931 : fastSearch 0 11 [0, 3, 1, 6, 4, 2, 7, 5] = out931 :=
  of_decide_eq_true checkedBatch930.2.1

theorem checked932 : fastSearch 0 11 [0, 1, 6, 3, 4, 2, 7, 5] = out932 :=
  of_decide_eq_true checkedBatch930.2.2.1

theorem checked933 : fastSearch 0 11 [6, 3, 1, 0, 4, 2, 7, 5] = out933 :=
  of_decide_eq_true checkedBatch930.2.2.2.1

theorem checked934 : fastSearch 0 11 [0, 1, 3, 6, 4, 7, 5, 2] = out934 :=
  of_decide_eq_true checkedBatch930.2.2.2.2

def out935 : List Schedule := []

def out936 : List Schedule := []

def out937 : List Schedule := []

def out938 : List Schedule := []

private theorem checkedBatch935 :
    (decide (fastSearch 0 11 [1, 0, 3, 6, 4, 7, 5, 2] = out935) = true) ∧
    (decide (fastSearch 0 11 [3, 1, 0, 6, 4, 7, 5, 2] = out936) = true) ∧
    (decide (fastSearch 0 11 [0, 6, 3, 1, 4, 7, 5, 2] = out937) = true) ∧
    (decide (fastSearch 0 11 [6, 3, 1, 0, 4, 7, 5, 2] = out938) = true) ∧
    (decide (fastNext 0 [0, 1, 3, 6, 4, 2, 5, 7] = [[[0], [1, 3, 6], [4], [2], [5], [7]],
      [[0], [1, 3], [6], [4], [2, 5], [7]],
      [[0], [1], [3, 6], [4], [2, 5], [7]],
      [[0, 1, 3, 6], [4], [2, 5], [7]],
      [[0], [1, 3], [6], [4], [2], [5, 7]],
      [[0], [1], [3, 6], [4], [2], [5, 7]],
      [[0, 1, 3, 6], [4], [2], [5, 7]],
      [[0], [1], [3], [6], [4], [2, 5, 7]],
      [[0, 1], [3], [6], [4], [2, 5, 7]],
      [[0, 1, 3], [6], [4], [2, 5, 7]],
      [[0], [1, 3, 6], [4], [2, 5, 7]],
      [[0, 1, 3, 6], [4], [2, 5, 7]]]) = true) := by decide +kernel

theorem checked935 : fastSearch 0 11 [1, 0, 3, 6, 4, 7, 5, 2] = out935 :=
  of_decide_eq_true checkedBatch935.1

theorem checked936 : fastSearch 0 11 [3, 1, 0, 6, 4, 7, 5, 2] = out936 :=
  of_decide_eq_true checkedBatch935.2.1

theorem checked937 : fastSearch 0 11 [0, 6, 3, 1, 4, 7, 5, 2] = out937 :=
  of_decide_eq_true checkedBatch935.2.2.1

theorem checked938 : fastSearch 0 11 [6, 3, 1, 0, 4, 7, 5, 2] = out938 :=
  of_decide_eq_true checkedBatch935.2.2.2.1

theorem next939 : fastNext 0 [0, 1, 3, 6, 4, 2, 5, 7] = [[[0], [1, 3, 6], [4], [2], [5], [7]], [[0], [1, 3], [6], [4], [2, 5], [7]], [[0], [1], [3, 6], [4], [2, 5], [7]], [[0, 1, 3, 6], [4], [2, 5], [7]], [[0], [1, 3], [6], [4], [2], [5, 7]], [[0], [1], [3, 6], [4], [2], [5, 7]], [[0, 1, 3, 6], [4], [2], [5, 7]], [[0], [1], [3], [6], [4], [2, 5, 7]], [[0, 1], [3], [6], [4], [2, 5, 7]], [[0, 1, 3], [6], [4], [2, 5, 7]], [[0], [1, 3, 6], [4], [2, 5, 7]], [[0, 1, 3, 6], [4], [2, 5, 7]]] :=
  of_decide_eq_true checkedBatch935.2.2.2.2

end MarkedDeterminantCoverage0
