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
set_option Elab.async false

def out920 : List Schedule := [[[[5], [0, 1], [3], [4, 7], [2], [6]], [[5], [1], [0, 3, 7], [4], [2], [6]], [[5], [1, 7], [3], [0, 4], [2], [6]], [[5], [7], [1], [3], [4], [0, 2, 6]], [[5, 7], [1, 3, 4, 6], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[5], [0, 1], [3], [4, 7], [2], [6]], [[5], [1], [0, 3, 7], [4], [2], [6]], [[5], [1], [7], [3], [0, 4], [2, 6]], [[5], [1, 7], [3], [4], [0, 6], [2]], [[5, 7], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]]]

def out921 : List Schedule := []

def out923 : List Schedule := []

def out924 : List Schedule := []

private theorem checkedBatch920 :
    (decide (fastSearch 3 10 [5, 0, 1, 3, 4, 7, 2, 6] = out920) = true) ∧
    (decide (fastSearch 3 10 [5, 0, 4, 3, 1, 7, 2, 6] = out921) = true) ∧
    (decide (fastNext 3 [0, 5, 1, 3, 4, 2, 7, 6] = [[[0], [5], [1, 3, 4], [2], [7], [6]],
      [[0, 5], [1], [3], [4], [2, 7], [6]],
      [[0, 5], [1, 3, 4], [2, 7], [6]]]) = true) ∧
    (decide (fastSearch 3 8 [7, 5, 1, 3, 0, 2, 4, 6] = out923) = true) ∧
    (decide (fastSearch 3 8 [5, 1, 7, 3, 2, 0, 4, 6] = out924) = true) := by decide +kernel

theorem checked920 : fastSearch 3 10 [5, 0, 1, 3, 4, 7, 2, 6] = out920 :=
  of_decide_eq_true checkedBatch920.1

theorem checked921 : fastSearch 3 10 [5, 0, 4, 3, 1, 7, 2, 6] = out921 :=
  of_decide_eq_true checkedBatch920.2.1

theorem next922 : fastNext 3 [0, 5, 1, 3, 4, 2, 7, 6] = [[[0], [5], [1, 3, 4], [2], [7], [6]], [[0, 5], [1], [3], [4], [2, 7], [6]], [[0, 5], [1, 3, 4], [2, 7], [6]]] :=
  of_decide_eq_true checkedBatch920.2.2.1

theorem checked923 : fastSearch 3 8 [7, 5, 1, 3, 0, 2, 4, 6] = out923 :=
  of_decide_eq_true checkedBatch920.2.2.2.1

theorem checked924 : fastSearch 3 8 [5, 1, 7, 3, 2, 0, 4, 6] = out924 :=
  of_decide_eq_true checkedBatch920.2.2.2.2

def out925 : List Schedule := []

def out926 : List Schedule := [[[[5], [1, 7], [3], [0, 4], [2], [6]], [[5], [7], [1], [3], [4], [0, 2, 6]], [[5, 7], [1, 3, 4, 6], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[5], [1], [7], [3], [0, 4], [2, 6]], [[5], [1, 7], [3], [4], [0, 6], [2]], [[5, 7], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]]]

def out927 : List Schedule := []

def out928 : List Schedule := [[[[1, 5], [7], [3], [4], [2], [0, 6]], [[5], [1, 7], [3], [4], [2, 6], [0]], [[5, 7], [1, 3, 4, 6], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]]]

def out929 : List Schedule := []

private theorem checkedBatch925 :
    (decide (fastSearch 3 8 [1, 7, 5, 3, 2, 0, 4, 6] = out925) = true) ∧
    (decide (fastSearch 3 8 [5, 1, 7, 3, 0, 4, 2, 6] = out926) = true) ∧
    (decide (fastSearch 3 8 [1, 7, 5, 3, 0, 4, 2, 6] = out927) = true) ∧
    (decide (fastSearch 3 8 [1, 5, 7, 3, 4, 2, 0, 6] = out928) = true) ∧
    (decide (fastSearch 3 8 [7, 5, 1, 3, 4, 2, 0, 6] = out929) = true) := by decide +kernel

theorem checked925 : fastSearch 3 8 [1, 7, 5, 3, 2, 0, 4, 6] = out925 :=
  of_decide_eq_true checkedBatch925.1

theorem checked926 : fastSearch 3 8 [5, 1, 7, 3, 0, 4, 2, 6] = out926 :=
  of_decide_eq_true checkedBatch925.2.1

theorem checked927 : fastSearch 3 8 [1, 7, 5, 3, 0, 4, 2, 6] = out927 :=
  of_decide_eq_true checkedBatch925.2.2.1

theorem checked928 : fastSearch 3 8 [1, 5, 7, 3, 4, 2, 0, 6] = out928 :=
  of_decide_eq_true checkedBatch925.2.2.2.1

theorem checked929 : fastSearch 3 8 [7, 5, 1, 3, 4, 2, 0, 6] = out929 :=
  of_decide_eq_true checkedBatch925.2.2.2.2

def out930 : List Schedule := []

def out931 : List Schedule := []

def out932 : List Schedule := []

def out933 : List Schedule := []

def out934 : List Schedule := []

private theorem checkedBatch930 :
    (decide (fastSearch 3 8 [5, 1, 7, 3, 0, 2, 6, 4] = out930) = true) ∧
    (decide (fastSearch 3 8 [1, 7, 5, 3, 0, 2, 6, 4] = out931) = true) ∧
    (decide (fastSearch 3 8 [1, 5, 7, 3, 2, 0, 6, 4] = out932) = true) ∧
    (decide (fastSearch 3 8 [7, 5, 1, 3, 2, 0, 6, 4] = out933) = true) ∧
    (decide (fastSearch 3 8 [1, 5, 7, 3, 0, 6, 4, 2] = out934) = true) := by decide +kernel

theorem checked930 : fastSearch 3 8 [5, 1, 7, 3, 0, 2, 6, 4] = out930 :=
  of_decide_eq_true checkedBatch930.1

theorem checked931 : fastSearch 3 8 [1, 7, 5, 3, 0, 2, 6, 4] = out931 :=
  of_decide_eq_true checkedBatch930.2.1

theorem checked932 : fastSearch 3 8 [1, 5, 7, 3, 2, 0, 6, 4] = out932 :=
  of_decide_eq_true checkedBatch930.2.2.1

theorem checked933 : fastSearch 3 8 [7, 5, 1, 3, 2, 0, 6, 4] = out933 :=
  of_decide_eq_true checkedBatch930.2.2.2.1

theorem checked934 : fastSearch 3 8 [1, 5, 7, 3, 0, 6, 4, 2] = out934 :=
  of_decide_eq_true checkedBatch930.2.2.2.2

def out935 : List Schedule := []

def out936 : List Schedule := []

def out938 : List Schedule := [[[[5], [1], [0, 3, 7], [4], [2], [6]], [[5], [1, 7], [3], [0, 4], [2], [6]], [[5], [7], [1], [3], [4], [0, 2, 6]], [[5, 7], [1, 3, 4, 6], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[5], [1], [0, 3, 7], [4], [2], [6]], [[5], [1], [7], [3], [0, 4], [2, 6]], [[5], [1, 7], [3], [4], [0, 6], [2]], [[5, 7], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]]]

def out939 : List Schedule := [[[[5], [1, 7], [3], [0, 4], [2], [6]], [[5], [7], [1], [3], [4], [0, 2, 6]], [[5, 7], [1, 3, 4, 6], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[5], [1], [7], [3], [0, 4], [2, 6]], [[5], [1, 7], [3], [4], [0, 6], [2]], [[5, 7], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]]]

private theorem checkedBatch935 :
    (decide (fastSearch 3 8 [7, 5, 1, 3, 0, 6, 4, 2] = out935) = true) ∧
    (decide (fastSearch 3 8 [7, 5, 1, 3, 6, 4, 2, 0] = out936) = true) ∧
    (decide (fastNext 3 [1, 5, 7, 3, 0, 2, 4, 6] = [[[1, 5, 7], [3], [0], [2], [4], [6]],
      [[1, 5], [7], [3], [0, 2], [4], [6]],
      [[1], [5, 7], [3], [0, 2], [4], [6]],
      [[1, 5], [7], [3], [0], [2, 4], [6]],
      [[1], [5, 7], [3], [0], [2, 4], [6]],
      [[1], [5], [7], [3], [0, 2, 4], [6]],
      [[1, 5, 7], [3], [0, 2, 4], [6]],
      [[1, 5], [7], [3], [0], [2], [4, 6]],
      [[1], [5, 7], [3], [0], [2], [4, 6]],
      [[1], [5], [7], [3], [0, 2], [4, 6]],
      [[1, 5, 7], [3], [0, 2], [4, 6]],
      [[1], [5], [7], [3], [0], [2, 4, 6]],
      [[1, 5, 7], [3], [0], [2, 4, 6]],
      [[1, 5, 7], [3], [0, 2, 4, 6]]]) = true) ∧
    (decide (fastSearch 3 9 [5, 1, 0, 3, 7, 4, 2, 6] = out938) = true) ∧
    (decide (fastSearch 3 9 [5, 1, 7, 3, 0, 4, 2, 6] = out939) = true) := by decide +kernel

theorem checked935 : fastSearch 3 8 [7, 5, 1, 3, 0, 6, 4, 2] = out935 :=
  of_decide_eq_true checkedBatch935.1

theorem checked936 : fastSearch 3 8 [7, 5, 1, 3, 6, 4, 2, 0] = out936 :=
  of_decide_eq_true checkedBatch935.2.1

theorem next937 : fastNext 3 [1, 5, 7, 3, 0, 2, 4, 6] = [[[1, 5, 7], [3], [0], [2], [4], [6]], [[1, 5], [7], [3], [0, 2], [4], [6]], [[1], [5, 7], [3], [0, 2], [4], [6]], [[1, 5], [7], [3], [0], [2, 4], [6]], [[1], [5, 7], [3], [0], [2, 4], [6]], [[1], [5], [7], [3], [0, 2, 4], [6]], [[1, 5, 7], [3], [0, 2, 4], [6]], [[1, 5], [7], [3], [0], [2], [4, 6]], [[1], [5, 7], [3], [0], [2], [4, 6]], [[1], [5], [7], [3], [0, 2], [4, 6]], [[1, 5, 7], [3], [0, 2], [4, 6]], [[1], [5], [7], [3], [0], [2, 4, 6]], [[1, 5, 7], [3], [0], [2, 4, 6]], [[1, 5, 7], [3], [0, 2, 4, 6]]] :=
  of_decide_eq_true checkedBatch935.2.2.1

theorem checked938 : fastSearch 3 9 [5, 1, 0, 3, 7, 4, 2, 6] = out938 :=
  of_decide_eq_true checkedBatch935.2.2.2.1

theorem checked939 : fastSearch 3 9 [5, 1, 7, 3, 0, 4, 2, 6] = out939 :=
  of_decide_eq_true checkedBatch935.2.2.2.2

end MarkedDeterminantCoverage3
