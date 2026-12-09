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
set_option Elab.async false

def out921 : List Schedule := []

def out922 : List Schedule := []

def out924 : List Schedule := []

private theorem checkedBatch920 :
    (decide (fastNext 7 [2, 3, 0, 5, 6, 1, 4, 7] = [[[2, 3], [0, 5], [6], [1], [4], [7]],
      [[2, 3], [0], [5, 6], [1], [4], [7]],
      [[2], [3], [0, 5, 6], [1], [4], [7]],
      [[2, 3], [0], [5], [6], [1, 4], [7]],
      [[2], [3], [0, 5], [6], [1, 4], [7]],
      [[2], [3], [0], [5, 6], [1, 4], [7]],
      [[2, 3], [0, 5, 6], [1, 4], [7]],
      [[2], [3], [0, 5, 6], [1], [4, 7]],
      [[2, 3], [0, 5], [6], [1, 4, 7]],
      [[2, 3], [0], [5, 6], [1, 4, 7]],
      [[2], [3], [0, 5, 6], [1, 4, 7]],
      [[2, 3], [0, 5, 6], [1, 4, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [2, 0, 5, 3, 6, 1, 4, 7] = out921) = true) ∧
    (decide (fastSearch 7 10 [2, 5, 3, 0, 1, 6, 7, 4] = out922) = true) ∧
    (decide (fastNext 7 [2, 0, 3, 5, 1, 6, 4, 7] = [[[2], [0, 3, 5], [1], [6], [4], [7]],
      [[2], [0, 3], [5], [1, 6], [4], [7]],
      [[2], [0], [3, 5], [1, 6], [4], [7]],
      [[2], [0, 3, 5], [1], [6], [4, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [2, 3, 0, 5, 1, 7, 6, 4] = out924) = true) := by decide +kernel

theorem next920 : fastNext 7 [2, 3, 0, 5, 6, 1, 4, 7] = [[[2, 3], [0, 5], [6], [1], [4], [7]], [[2, 3], [0], [5, 6], [1], [4], [7]], [[2], [3], [0, 5, 6], [1], [4], [7]], [[2, 3], [0], [5], [6], [1, 4], [7]], [[2], [3], [0, 5], [6], [1, 4], [7]], [[2], [3], [0], [5, 6], [1, 4], [7]], [[2, 3], [0, 5, 6], [1, 4], [7]], [[2], [3], [0, 5, 6], [1], [4, 7]], [[2, 3], [0, 5], [6], [1, 4, 7]], [[2, 3], [0], [5, 6], [1, 4, 7]], [[2], [3], [0, 5, 6], [1, 4, 7]], [[2, 3], [0, 5, 6], [1, 4, 7]]] :=
  of_decide_eq_true checkedBatch920.1

theorem checked921 : fastSearch 7 10 [2, 0, 5, 3, 6, 1, 4, 7] = out921 :=
  of_decide_eq_true checkedBatch920.2.1

theorem checked922 : fastSearch 7 10 [2, 5, 3, 0, 1, 6, 7, 4] = out922 :=
  of_decide_eq_true checkedBatch920.2.2.1

theorem next923 : fastNext 7 [2, 0, 3, 5, 1, 6, 4, 7] = [[[2], [0, 3, 5], [1], [6], [4], [7]], [[2], [0, 3], [5], [1, 6], [4], [7]], [[2], [0], [3, 5], [1, 6], [4], [7]], [[2], [0, 3, 5], [1], [6], [4, 7]]] :=
  of_decide_eq_true checkedBatch920.2.2.2.1

theorem checked924 : fastSearch 7 11 [2, 3, 0, 5, 1, 7, 6, 4] = out924 :=
  of_decide_eq_true checkedBatch920.2.2.2.2

def out926 : List Schedule := []

def out927 : List Schedule := []

def out928 : List Schedule := []

def out929 : List Schedule := []

private theorem checkedBatch925 :
    (decide (fastNext 7 [2, 0, 3, 1, 5, 4, 6, 7] = [[[2], [0, 3], [1, 5], [4], [6], [7]],
      [[2], [0, 3], [1], [5], [4, 6], [7]],
      [[2], [0], [3], [1, 5], [4, 6], [7]],
      [[2], [0, 3], [1, 5], [4, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [2, 5, 1, 0, 3, 4, 6, 7] = out926) = true) ∧
    (decide (fastSearch 7 10 [2, 5, 0, 4, 1, 3, 6, 7] = out927) = true) ∧
    (decide (fastSearch 7 10 [2, 5, 0, 1, 4, 6, 3, 7] = out928) = true) ∧
    (decide (fastSearch 7 10 [2, 5, 0, 4, 1, 7, 6, 3] = out929) = true) := by decide +kernel

theorem next925 : fastNext 7 [2, 0, 3, 1, 5, 4, 6, 7] = [[[2], [0, 3], [1, 5], [4], [6], [7]], [[2], [0, 3], [1], [5], [4, 6], [7]], [[2], [0], [3], [1, 5], [4, 6], [7]], [[2], [0, 3], [1, 5], [4, 6, 7]]] :=
  of_decide_eq_true checkedBatch925.1

theorem checked926 : fastSearch 7 11 [2, 5, 1, 0, 3, 4, 6, 7] = out926 :=
  of_decide_eq_true checkedBatch925.2.1

theorem checked927 : fastSearch 7 10 [2, 5, 0, 4, 1, 3, 6, 7] = out927 :=
  of_decide_eq_true checkedBatch925.2.2.1

theorem checked928 : fastSearch 7 10 [2, 5, 0, 1, 4, 6, 3, 7] = out928 :=
  of_decide_eq_true checkedBatch925.2.2.2.1

theorem checked929 : fastSearch 7 10 [2, 5, 0, 4, 1, 7, 6, 3] = out929 :=
  of_decide_eq_true checkedBatch925.2.2.2.2

def out931 : List Schedule := []

def out932 : List Schedule := []

def out933 : List Schedule := []

def out934 : List Schedule := []

private theorem checkedBatch930 :
    (decide (fastNext 7 [2, 0, 5, 1, 4, 3, 6, 7] = [[[2], [0, 5], [1, 4], [3], [6], [7]],
      [[2], [0, 5], [1], [4], [3, 6], [7]],
      [[2], [0], [5], [1, 4], [3, 6], [7]],
      [[2], [0, 5], [1, 4], [3, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [2, 5, 0, 3, 1, 6, 4, 7] = out931) = true) ∧
    (decide (fastSearch 7 9 [5, 2, 1, 0, 6, 3, 4, 7] = out932) = true) ∧
    (decide (fastSearch 7 9 [5, 2, 0, 6, 1, 3, 4, 7] = out933) = true) ∧
    (decide (fastSearch 7 9 [2, 5, 6, 1, 0, 3, 4, 7] = out934) = true) := by decide +kernel

theorem next930 : fastNext 7 [2, 0, 5, 1, 4, 3, 6, 7] = [[[2], [0, 5], [1, 4], [3], [6], [7]], [[2], [0, 5], [1], [4], [3, 6], [7]], [[2], [0], [5], [1, 4], [3, 6], [7]], [[2], [0, 5], [1, 4], [3, 6, 7]]] :=
  of_decide_eq_true checkedBatch930.1

theorem checked931 : fastSearch 7 10 [2, 5, 0, 3, 1, 6, 4, 7] = out931 :=
  of_decide_eq_true checkedBatch930.2.1

theorem checked932 : fastSearch 7 9 [5, 2, 1, 0, 6, 3, 4, 7] = out932 :=
  of_decide_eq_true checkedBatch930.2.2.1

theorem checked933 : fastSearch 7 9 [5, 2, 0, 6, 1, 3, 4, 7] = out933 :=
  of_decide_eq_true checkedBatch930.2.2.2.1

theorem checked934 : fastSearch 7 9 [2, 5, 6, 1, 0, 3, 4, 7] = out934 :=
  of_decide_eq_true checkedBatch930.2.2.2.2

def out935 : List Schedule := []

def out936 : List Schedule := []

def out937 : List Schedule := []

def out938 : List Schedule := []

def out939 : List Schedule := []

private theorem checkedBatch935 :
    (decide (fastSearch 7 9 [5, 2, 0, 1, 6, 4, 3, 7] = out935) = true) ∧
    (decide (fastSearch 7 9 [2, 5, 1, 0, 6, 4, 3, 7] = out936) = true) ∧
    (decide (fastSearch 7 9 [2, 5, 0, 6, 1, 4, 3, 7] = out937) = true) ∧
    (decide (fastSearch 7 9 [5, 2, 6, 1, 0, 4, 3, 7] = out938) = true) ∧
    (decide (fastSearch 7 9 [2, 5, 6, 1, 0, 3, 7, 4] = out939) = true) := by decide +kernel

theorem checked935 : fastSearch 7 9 [5, 2, 0, 1, 6, 4, 3, 7] = out935 :=
  of_decide_eq_true checkedBatch935.1

theorem checked936 : fastSearch 7 9 [2, 5, 1, 0, 6, 4, 3, 7] = out936 :=
  of_decide_eq_true checkedBatch935.2.1

theorem checked937 : fastSearch 7 9 [2, 5, 0, 6, 1, 4, 3, 7] = out937 :=
  of_decide_eq_true checkedBatch935.2.2.1

theorem checked938 : fastSearch 7 9 [5, 2, 6, 1, 0, 4, 3, 7] = out938 :=
  of_decide_eq_true checkedBatch935.2.2.2.1

theorem checked939 : fastSearch 7 9 [2, 5, 6, 1, 0, 3, 7, 4] = out939 :=
  of_decide_eq_true checkedBatch935.2.2.2.2

end MarkedDeterminantCoverage7
