/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction18
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction18.checked360
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out360 : List Schedule := []

def out361 : List Schedule := [[[[5], [0, 2, 6], [3], [7], [4], [1]], [[5], [6], [2], [0, 3, 7], [4], [1]], [[5, 6], [2, 7], [3], [0], [4], [1]], [[6], [5, 7], [2], [3], [0, 4], [1]], [[6], [7], [5], [2, 3, 4], [0], [1]], [[6, 7], [5], [4], [3], [2], [0, 1]]], [[[5], [0, 2, 6], [3], [7], [4], [1]], [[5], [6], [2], [0, 3, 7], [4], [1]], [[5, 6], [2, 7], [3], [0], [4], [1]], [[6], [5, 7], [2], [3], [0, 4], [1]], [[6, 7], [5], [2], [3], [4], [0, 1]], [[7], [6], [5], [2, 3, 4], [1], [0]]], [[[5], [0, 2, 6], [3], [7], [4], [1]], [[5], [6], [2], [0, 3, 7], [4], [1]], [[5, 6], [2, 7], [3], [0], [4], [1]], [[6], [5, 7], [2], [3], [0, 4], [1]], [[6, 7], [5], [2, 3, 4], [0, 1]]], [[[5], [0, 2, 6], [3], [7], [4], [1]], [[5], [6], [2], [0, 3, 7], [4], [1]], [[5], [6], [2, 7], [3], [0, 4], [1]], [[5, 6, 7], [2, 3, 4], [0, 1]]]]

def out362 : List Schedule := []

def out363 : List Schedule := []

private theorem checkedBatch360 :
    (decide (fastSearch 3 9 [5, 3, 2, 0, 6, 7, 4, 1] = out360) = true) ∧
    (decide (fastSearch 3 9 [5, 0, 2, 6, 3, 7, 4, 1] = out361) = true) ∧
    (decide (fastSearch 3 9 [5, 0, 6, 3, 2, 7, 4, 1] = out362) = true) ∧
    (decide (fastSearch 3 9 [5, 6, 3, 2, 0, 7, 4, 1] = out363) = true) ∧
    (decide (fastNext 3 [5, 0, 2, 3, 6, 1, 4, 7] = [[[5], [0], [2, 3, 6], [1], [4], [7]],
      [[5], [0, 2], [3], [6], [1, 4], [7]],
      [[5], [0, 2, 3, 6], [1, 4], [7]],
      [[5], [0, 2], [3], [6], [1], [4, 7]],
      [[5], [0, 2, 3, 6], [1], [4, 7]],
      [[5], [0], [2], [3], [6], [1, 4, 7]],
      [[5], [0], [2, 3], [6], [1, 4, 7]],
      [[5], [0, 2, 3], [6], [1, 4, 7]],
      [[5], [0], [2], [3, 6], [1, 4, 7]],
      [[5], [0], [2, 3, 6], [1, 4, 7]],
      [[5], [0, 2, 3, 6], [1, 4, 7]]]) = true) := by decide +kernel

theorem checked360 : fastSearch 3 9 [5, 3, 2, 0, 6, 7, 4, 1] = out360 :=
  of_decide_eq_true checkedBatch360.1

theorem checked361 : fastSearch 3 9 [5, 0, 2, 6, 3, 7, 4, 1] = out361 :=
  of_decide_eq_true checkedBatch360.2.1

theorem checked362 : fastSearch 3 9 [5, 0, 6, 3, 2, 7, 4, 1] = out362 :=
  of_decide_eq_true checkedBatch360.2.2.1

theorem checked363 : fastSearch 3 9 [5, 6, 3, 2, 0, 7, 4, 1] = out363 :=
  of_decide_eq_true checkedBatch360.2.2.2.1

theorem next364 : fastNext 3 [5, 0, 2, 3, 6, 1, 4, 7] = [[[5], [0], [2, 3, 6], [1], [4], [7]], [[5], [0, 2], [3], [6], [1, 4], [7]], [[5], [0, 2, 3, 6], [1, 4], [7]], [[5], [0, 2], [3], [6], [1], [4, 7]], [[5], [0, 2, 3, 6], [1], [4, 7]], [[5], [0], [2], [3], [6], [1, 4, 7]], [[5], [0], [2, 3], [6], [1, 4, 7]], [[5], [0, 2, 3], [6], [1, 4, 7]], [[5], [0], [2], [3, 6], [1, 4, 7]], [[5], [0], [2, 3, 6], [1, 4, 7]], [[5], [0, 2, 3, 6], [1, 4, 7]]] :=
  of_decide_eq_true checkedBatch360.2.2.2.2

def out365 : List Schedule := []

def out366 : List Schedule := []

def out367 : List Schedule := []

def out368 : List Schedule := []

private theorem checkedBatch365 :
    (decide (fastSearch 3 10 [5, 0, 2, 3, 1, 6, 7, 4] = out365) = true) ∧
    (decide (fastSearch 3 9 [0, 5, 6, 3, 2, 1, 7, 4] = out366) = true) ∧
    (decide (fastSearch 3 9 [5, 0, 2, 3, 6, 7, 1, 4] = out367) = true) ∧
    (decide (fastSearch 3 9 [5, 0, 6, 3, 2, 7, 1, 4] = out368) = true) ∧
    (decide (fastNext 3 [0, 5, 2, 3, 6, 1, 7, 4] = [[[0], [5], [2, 3, 6], [1], [7], [4]],
      [[0, 5], [2], [3], [6], [1, 7], [4]],
      [[0, 5], [2, 3, 6], [1, 7], [4]]]) = true) := by decide +kernel

theorem checked365 : fastSearch 3 10 [5, 0, 2, 3, 1, 6, 7, 4] = out365 :=
  of_decide_eq_true checkedBatch365.1

theorem checked366 : fastSearch 3 9 [0, 5, 6, 3, 2, 1, 7, 4] = out366 :=
  of_decide_eq_true checkedBatch365.2.1

theorem checked367 : fastSearch 3 9 [5, 0, 2, 3, 6, 7, 1, 4] = out367 :=
  of_decide_eq_true checkedBatch365.2.2.1

theorem checked368 : fastSearch 3 9 [5, 0, 6, 3, 2, 7, 1, 4] = out368 :=
  of_decide_eq_true checkedBatch365.2.2.2.1

theorem next369 : fastNext 3 [0, 5, 2, 3, 6, 1, 7, 4] = [[[0], [5], [2, 3, 6], [1], [7], [4]], [[0, 5], [2], [3], [6], [1, 7], [4]], [[0, 5], [2, 3, 6], [1, 7], [4]]] :=
  of_decide_eq_true checkedBatch365.2.2.2.2

def out370 : List Schedule := []

def out372 : List Schedule := [[[[5], [2], [0, 3, 6], [4], [1], [7]], [[5], [2, 6], [3], [0], [4], [1, 7]], [[5], [6], [2], [3], [0, 4, 7], [1]], [[5], [6], [2, 3, 7], [4], [0], [1]], [[5], [6], [7], [3], [2, 4], [0, 1]], [[5, 6, 7], [3, 4], [2], [1], [0]]], [[[5], [2], [0, 3, 6], [4], [1], [7]], [[5], [2], [6], [3], [0, 4], [1, 7]], [[5], [2, 6], [3], [4], [0, 7], [1]], [[5], [6], [2, 3, 4, 7], [0, 1]], [[5, 6, 7], [4], [3], [2], [1], [0]]]]

def out373 : List Schedule := [[[[5], [2], [0, 6], [3], [4], [1, 7]], [[5], [2, 6], [0], [3], [4, 7], [1]], [[5], [6], [2], [0, 3, 7], [4], [1]], [[5, 6], [2, 7], [3], [0], [4], [1]], [[6], [5, 7], [2], [3], [0, 4], [1]], [[6], [7], [5], [2, 3, 4], [0], [1]], [[6, 7], [5], [4], [3], [2], [0, 1]]], [[[5], [2], [0, 6], [3], [4], [1, 7]], [[5], [2, 6], [0], [3], [4, 7], [1]], [[5], [6], [2], [0, 3, 7], [4], [1]], [[5, 6], [2, 7], [3], [0], [4], [1]], [[6], [5, 7], [2], [3], [0, 4], [1]], [[6, 7], [5], [2], [3], [4], [0, 1]], [[7], [6], [5], [2, 3, 4], [1], [0]]], [[[5], [2], [0, 6], [3], [4], [1, 7]], [[5], [2, 6], [0], [3], [4, 7], [1]], [[5], [6], [2], [0, 3, 7], [4], [1]], [[5, 6], [2, 7], [3], [0], [4], [1]], [[6], [5, 7], [2], [3], [0, 4], [1]], [[6, 7], [5], [2, 3, 4], [0, 1]]], [[[5], [2], [0, 6], [3], [4], [1, 7]], [[5], [2, 6], [0], [3], [4, 7], [1]], [[5], [6], [2], [0, 3, 7], [4], [1]], [[5], [6], [2, 7], [3], [0, 4], [1]], [[5, 6, 7], [2, 3, 4], [0, 1]]]]

def out374 : List Schedule := [[[[2], [0, 5], [3], [6], [4, 7], [1]], [[2], [5], [0, 3, 6], [7], [4], [1]], [[2, 5], [6], [3], [0, 7], [4], [1]], [[5], [2, 6], [3], [7], [0, 4], [1]], [[5], [6], [2, 3, 7], [4], [0], [1]], [[5], [6], [7], [3], [2, 4], [0, 1]], [[5, 6, 7], [3, 4], [2], [1], [0]]], [[[2], [0, 5], [3], [6], [4, 7], [1]], [[2, 5], [0, 3, 6, 7], [4], [1]], [[5], [2, 7], [6], [3], [0, 4], [1]], [[5, 7], [2, 6], [3], [4], [0], [1]], [[7], [5], [6], [2, 3, 4], [0], [1]], [[7], [5, 6], [4], [3], [2], [0, 1]]], [[[2], [0, 5], [3], [6], [4, 7], [1]], [[2, 5], [0, 3, 6, 7], [4], [1]], [[5], [2, 7], [6], [3], [0, 4], [1]], [[5, 7], [2, 6], [3], [4], [0], [1]], [[7], [5, 6], [2], [3], [4], [0, 1]], [[7], [6], [5], [2, 3, 4], [1], [0]]], [[[2], [0, 5], [3], [6], [4, 7], [1]], [[2, 5], [0, 3, 6, 7], [4], [1]], [[5], [2, 7], [6], [3], [0, 4], [1]], [[5, 7], [2, 6], [3], [4], [0], [1]], [[7], [5, 6], [2, 3, 4], [0, 1]]]]

private theorem checkedBatch370 :
    (decide (fastSearch 3 10 [5, 0, 3, 2, 6, 1, 7, 4] = out370) = true) ∧
    (decide (fastNext 3 [0, 5, 2, 3, 1, 6, 4, 7] = [[[0, 5], [2], [3], [1, 6], [4], [7]],
      [[0, 5], [2], [3], [1], [6], [4, 7]],
      [[0], [5], [2], [3], [1, 6], [4, 7]],
      [[0, 5], [2, 3], [1, 6], [4, 7]]]) = true) ∧
    (decide (fastSearch 3 10 [5, 2, 0, 3, 6, 4, 1, 7] = out372) = true) ∧
    (decide (fastSearch 3 10 [5, 2, 0, 6, 3, 4, 1, 7] = out373) = true) ∧
    (decide (fastSearch 3 10 [2, 0, 5, 3, 6, 4, 7, 1] = out374) = true) := by decide +kernel

theorem checked370 : fastSearch 3 10 [5, 0, 3, 2, 6, 1, 7, 4] = out370 :=
  of_decide_eq_true checkedBatch370.1

theorem next371 : fastNext 3 [0, 5, 2, 3, 1, 6, 4, 7] = [[[0, 5], [2], [3], [1, 6], [4], [7]], [[0, 5], [2], [3], [1], [6], [4, 7]], [[0], [5], [2], [3], [1, 6], [4, 7]], [[0, 5], [2, 3], [1, 6], [4, 7]]] :=
  of_decide_eq_true checkedBatch370.2.1

theorem checked372 : fastSearch 3 10 [5, 2, 0, 3, 6, 4, 1, 7] = out372 :=
  of_decide_eq_true checkedBatch370.2.2.1

theorem checked373 : fastSearch 3 10 [5, 2, 0, 6, 3, 4, 1, 7] = out373 :=
  of_decide_eq_true checkedBatch370.2.2.2.1

theorem checked374 : fastSearch 3 10 [2, 0, 5, 3, 6, 4, 7, 1] = out374 :=
  of_decide_eq_true checkedBatch370.2.2.2.2

def out375 : List Schedule := [[[[0], [5], [2, 3, 6], [4], [7], [1]], [[0, 5], [6], [3], [2, 4], [7], [1]], [[5], [0, 6], [3], [4], [2, 7], [1]], [[5, 6], [0, 3, 4, 7], [2], [1]], [[6], [5, 7], [4], [3], [0, 2], [1]], [[6, 7], [5], [4], [3], [2], [0, 1]]]]

def out377 : List Schedule := [[[[5], [2], [0, 3, 6], [4], [1], [7]], [[5], [2, 6], [3], [0], [4], [1, 7]], [[5], [6], [2], [3], [0, 4, 7], [1]], [[5], [6], [2, 3, 7], [4], [0], [1]], [[5], [6], [7], [3], [2, 4], [0, 1]], [[5, 6, 7], [3, 4], [2], [1], [0]]], [[[5], [2], [0, 3, 6], [4], [1], [7]], [[5], [2], [6], [3], [0, 4], [1, 7]], [[5], [2, 6], [3], [4], [0, 7], [1]], [[5], [6], [2, 3, 4, 7], [0, 1]], [[5, 6, 7], [4], [3], [2], [1], [0]]]]

def out378 : List Schedule := []

def out379 : List Schedule := []

private theorem checkedBatch375 :
    (decide (fastSearch 3 10 [0, 5, 2, 3, 6, 4, 7, 1] = out375) = true) ∧
    (decide (fastNext 3 [0, 2, 5, 3, 6, 4, 1, 7] = [[[0, 2, 5], [3], [6], [4], [1], [7]],
      [[0, 2, 5], [3, 6], [4], [1], [7]],
      [[0, 2], [5], [3], [6], [4], [1, 7]],
      [[0], [2, 5], [3], [6], [4], [1, 7]]]) = true) ∧
    (decide (fastSearch 3 11 [5, 2, 0, 3, 6, 4, 1, 7] = out377) = true) ∧
    (decide (fastSearch 3 9 [5, 2, 0, 3, 7, 1, 4, 6] = out378) = true) ∧
    (decide (fastSearch 3 9 [5, 2, 0, 3, 1, 7, 6, 4] = out379) = true) := by decide +kernel

theorem checked375 : fastSearch 3 10 [0, 5, 2, 3, 6, 4, 7, 1] = out375 :=
  of_decide_eq_true checkedBatch375.1

theorem next376 : fastNext 3 [0, 2, 5, 3, 6, 4, 1, 7] = [[[0, 2, 5], [3], [6], [4], [1], [7]], [[0, 2, 5], [3, 6], [4], [1], [7]], [[0, 2], [5], [3], [6], [4], [1, 7]], [[0], [2, 5], [3], [6], [4], [1, 7]]] :=
  of_decide_eq_true checkedBatch375.2.1

theorem checked377 : fastSearch 3 11 [5, 2, 0, 3, 6, 4, 1, 7] = out377 :=
  of_decide_eq_true checkedBatch375.2.2.1

theorem checked378 : fastSearch 3 9 [5, 2, 0, 3, 7, 1, 4, 6] = out378 :=
  of_decide_eq_true checkedBatch375.2.2.2.1

theorem checked379 : fastSearch 3 9 [5, 2, 0, 3, 1, 7, 6, 4] = out379 :=
  of_decide_eq_true checkedBatch375.2.2.2.2

end MarkedDeterminantCoverage3
