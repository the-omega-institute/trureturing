/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction27
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction27.next540
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out541 : List Schedule := []

def out542 : List Schedule := [[[[1], [0, 6], [4], [3], [2, 7], [5]], [[1], [6], [0, 4], [3], [7], [2, 5]], [[1], [6], [4], [0, 3, 7], [5], [2]], [[1, 6], [4], [7], [3], [0, 5], [2]], [[6], [1, 4, 7], [3], [5], [0], [2]], [[6], [7], [4], [1, 3, 5], [0], [2]], [[6, 7], [4], [5], [3], [1], [0, 2]], [[7], [6], [4, 5], [3], [1, 2], [0]]], [[[1], [0, 6], [4], [3], [2, 7], [5]], [[1], [6], [0, 4], [3], [7], [2, 5]], [[1], [6], [4], [0, 3, 7], [5], [2]], [[1, 6], [4], [7], [3], [0, 5], [2]], [[6], [1, 4, 7], [3], [5], [0], [2]], [[6], [7], [4], [1, 3, 5], [0], [2]], [[6], [7], [4, 5], [3], [1], [0, 2]], [[6, 7], [5], [4], [3], [1, 2], [0]]], [[[1], [0, 6], [4], [3], [2, 7], [5]], [[1], [6], [0, 4], [3], [7], [2, 5]], [[1], [6], [4], [0, 3, 7], [5], [2]], [[1, 6], [4], [7], [3], [0, 5], [2]], [[6], [1, 4, 7], [3], [5], [0], [2]], [[6, 7], [4], [1], [3], [5], [0, 2]], [[7], [6], [4], [1, 3, 5], [2], [0]], [[7], [6], [4, 5], [3], [1, 2], [0]]], [[[1], [0, 6], [4], [3], [2, 7], [5]], [[1], [6], [0, 4], [3], [7], [2, 5]], [[1], [6], [4], [0, 3, 7], [5], [2]], [[1, 6], [4], [7], [3], [0, 5], [2]], [[6], [1, 4, 7], [3], [5], [0], [2]], [[6, 7], [4], [1, 3, 5], [0, 2]], [[7], [6], [4, 5], [3], [1, 2], [0]]], [[[1], [0, 6], [4], [3], [2, 7], [5]], [[1], [6], [0, 4], [3], [7], [2, 5]], [[1], [6], [4], [0, 3, 7], [5], [2]], [[1], [6], [4, 7], [3], [0, 5], [2]], [[1, 6, 7], [4], [3], [5], [0], [2]], [[7], [6], [1, 4], [3], [5], [0, 2]], [[7], [6], [4], [1, 3, 5], [2], [0]], [[7], [6], [4, 5], [3], [1, 2], [0]]]]

def out543 : List Schedule := []

private theorem checkedBatch540 :
    (decide (fastNext 3 [1, 3, 2, 0, 6, 4, 7, 5] = [[[1], [3], [2], [0, 6], [4, 7], [5]]]) = true) ∧
    (decide (fastSearch 3 12 [1, 2, 0, 6, 4, 3, 7, 5] = out541) = true) ∧
    (decide (fastSearch 3 12 [1, 0, 6, 4, 3, 2, 7, 5] = out542) = true) ∧
    (decide (fastSearch 3 12 [1, 6, 4, 3, 2, 0, 7, 5] = out543) = true) ∧
    (decide (fastNext 3 [1, 0, 2, 3, 4, 6, 5, 7] = [[[1], [0], [2, 3, 4], [6], [5], [7]],
      [[1], [0, 2], [3], [4, 6], [5], [7]],
      [[1], [0, 2, 3, 4, 6], [5], [7]],
      [[1], [0, 2], [3], [4], [6], [5, 7]],
      [[1], [0, 2, 3, 4], [6], [5, 7]],
      [[1], [0], [2], [3], [4, 6], [5, 7]],
      [[1], [0, 2, 3], [4, 6], [5, 7]],
      [[1], [0, 2], [3, 4, 6], [5, 7]],
      [[1], [0], [2, 3, 4, 6], [5, 7]],
      [[1], [0, 2, 3, 4, 6], [5, 7]]]) = true) := by decide +kernel

theorem next540 : fastNext 3 [1, 3, 2, 0, 6, 4, 7, 5] = [[[1], [3], [2], [0, 6], [4, 7], [5]]] :=
  of_decide_eq_true checkedBatch540.1

theorem checked541 : fastSearch 3 12 [1, 2, 0, 6, 4, 3, 7, 5] = out541 :=
  of_decide_eq_true checkedBatch540.2.1

theorem checked542 : fastSearch 3 12 [1, 0, 6, 4, 3, 2, 7, 5] = out542 :=
  of_decide_eq_true checkedBatch540.2.2.1

theorem checked543 : fastSearch 3 12 [1, 6, 4, 3, 2, 0, 7, 5] = out543 :=
  of_decide_eq_true checkedBatch540.2.2.2.1

theorem next544 : fastNext 3 [1, 0, 2, 3, 4, 6, 5, 7] = [[[1], [0], [2, 3, 4], [6], [5], [7]], [[1], [0, 2], [3], [4, 6], [5], [7]], [[1], [0, 2, 3, 4, 6], [5], [7]], [[1], [0, 2], [3], [4], [6], [5, 7]], [[1], [0, 2, 3, 4], [6], [5, 7]], [[1], [0], [2], [3], [4, 6], [5, 7]], [[1], [0, 2, 3], [4, 6], [5, 7]], [[1], [0, 2], [3, 4, 6], [5, 7]], [[1], [0], [2, 3, 4, 6], [5, 7]], [[1], [0, 2, 3, 4, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch540.2.2.2.2

def out545 : List Schedule := []

def out546 : List Schedule := [[[[2], [4], [0, 3, 6], [5], [1], [7]], [[2], [4], [6], [3], [0, 5], [1, 7]], [[2, 4, 6], [3, 5], [0], [7], [1]], [[6], [4], [2, 5], [3], [0, 7], [1]], [[6], [4], [5], [2, 3, 7], [0], [1]], [[6], [4, 5, 7], [3], [2], [0], [1]], [[6, 7], [5], [4], [3], [2], [0, 1]]]]

def out547 : List Schedule := [[[[2], [4], [0, 3, 6], [1], [7], [5]], [[2], [4, 6], [3], [0], [1, 7], [5]], [[2, 6], [4], [3], [0, 7], [1], [5]], [[6], [2], [4], [3, 7], [0, 1, 5]], [[6], [2, 4, 7], [3], [5], [1], [0]], [[6], [7], [4], [2, 3, 5], [1], [0]], [[6, 7], [4, 5], [3], [2], [1], [0]]], [[[2], [4], [0, 3, 6], [1], [7], [5]], [[2], [4], [6], [3], [0, 1, 7], [5]], [[2, 4, 6], [3, 7], [1], [0], [5]], [[6], [4], [2, 7], [3], [1], [0, 5]], [[6], [4, 7], [2], [3], [1, 5], [0]], [[6], [7], [4], [2, 3, 5], [1], [0]], [[6, 7], [4, 5], [3], [2], [1], [0]]]]

def out548 : List Schedule := []

def out549 : List Schedule := [[[[2], [0, 4, 6], [3], [7], [5], [1]], [[2], [6], [4], [0, 3, 7], [5], [1]], [[2, 6], [4, 7], [3], [0], [5], [1]], [[6], [2, 7], [4], [3], [0, 5], [1]], [[6, 7], [2, 4], [3], [5], [0], [1]], [[7], [6], [4], [2, 3, 5], [0], [1]], [[7], [6], [4, 5], [3], [2], [0, 1]]], [[[2], [0, 4, 6], [3], [7], [5], [1]], [[2], [6], [4], [0, 3, 7], [5], [1]], [[2, 6], [4, 7], [3], [0], [5], [1]], [[6], [2, 7], [4], [3], [0, 5], [1]], [[6], [7], [2, 4], [3], [5], [0, 1]], [[6], [7], [4], [2, 3, 5], [1], [0]], [[6, 7], [4, 5], [3], [2], [1], [0]]], [[[2], [0, 4, 6], [3, 7], [5], [1]], [[2, 6], [4], [0, 7], [3], [5], [1]], [[6], [2, 4, 7], [0, 3], [5], [1]], [[6, 7], [4], [2], [3], [0, 5], [1]], [[7], [6], [4], [2, 3, 5], [0], [1]], [[7], [6], [4, 5], [3], [2], [0, 1]]]]

private theorem checkedBatch545 :
    (decide (fastSearch 3 11 [4, 2, 0, 3, 1, 6, 5, 7] = out545) = true) ∧
    (decide (fastSearch 3 10 [2, 4, 0, 3, 6, 5, 1, 7] = out546) = true) ∧
    (decide (fastSearch 3 10 [2, 4, 0, 3, 6, 1, 7, 5] = out547) = true) ∧
    (decide (fastSearch 3 10 [2, 0, 4, 3, 6, 7, 5, 1] = out548) = true) ∧
    (decide (fastSearch 3 10 [2, 0, 4, 6, 3, 7, 5, 1] = out549) = true) := by decide +kernel

theorem checked545 : fastSearch 3 11 [4, 2, 0, 3, 1, 6, 5, 7] = out545 :=
  of_decide_eq_true checkedBatch545.1

theorem checked546 : fastSearch 3 10 [2, 4, 0, 3, 6, 5, 1, 7] = out546 :=
  of_decide_eq_true checkedBatch545.2.1

theorem checked547 : fastSearch 3 10 [2, 4, 0, 3, 6, 1, 7, 5] = out547 :=
  of_decide_eq_true checkedBatch545.2.2.1

theorem checked548 : fastSearch 3 10 [2, 0, 4, 3, 6, 7, 5, 1] = out548 :=
  of_decide_eq_true checkedBatch545.2.2.2.1

theorem checked549 : fastSearch 3 10 [2, 0, 4, 6, 3, 7, 5, 1] = out549 :=
  of_decide_eq_true checkedBatch545.2.2.2.2

def out551 : List Schedule := [[[[0, 4], [6], [3], [2], [1], [5, 7]], [[4], [0, 6], [3], [2], [1, 7], [5]], [[4], [6], [0], [3], [2, 7], [1, 5]], [[4], [6], [0, 3, 7], [2], [5], [1]], [[4], [6], [7], [3], [0, 2, 5], [1]], [[4, 6, 7], [3, 5], [2], [0], [1]], [[7], [6], [4, 5], [3], [2], [0, 1]]]]

def out552 : List Schedule := []

def out553 : List Schedule := []

def out554 : List Schedule := [[[[4], [0], [2, 3, 6], [1], [7], [5]], [[4], [0, 6], [3], [2], [1, 7], [5]], [[4], [6], [0], [3], [2, 7], [1, 5]], [[4], [6], [0, 3, 7], [2], [5], [1]], [[4], [6], [7], [3], [0, 2, 5], [1]], [[4, 6, 7], [3, 5], [2], [0], [1]], [[7], [6], [4, 5], [3], [2], [0, 1]]]]

private theorem checkedBatch550 :
    (decide (fastNext 3 [2, 0, 4, 3, 6, 1, 5, 7] = [[[2], [0, 4], [3], [6], [1, 5], [7]],
      [[2], [0, 4], [3], [6], [1], [5, 7]],
      [[2], [0], [4], [3], [6], [1, 5, 7]],
      [[2], [0], [4], [3, 6], [1, 5, 7]]]) = true) ∧
    (decide (fastSearch 3 10 [0, 4, 6, 3, 2, 1, 5, 7] = out551) = true) ∧
    (decide (fastSearch 3 10 [4, 0, 2, 3, 6, 5, 1, 7] = out552) = true) ∧
    (decide (fastSearch 3 10 [4, 0, 6, 3, 2, 5, 1, 7] = out553) = true) ∧
    (decide (fastSearch 3 10 [4, 0, 2, 3, 6, 1, 7, 5] = out554) = true) := by decide +kernel

theorem next550 : fastNext 3 [2, 0, 4, 3, 6, 1, 5, 7] = [[[2], [0, 4], [3], [6], [1, 5], [7]], [[2], [0, 4], [3], [6], [1], [5, 7]], [[2], [0], [4], [3], [6], [1, 5, 7]], [[2], [0], [4], [3, 6], [1, 5, 7]]] :=
  of_decide_eq_true checkedBatch550.1

theorem checked551 : fastSearch 3 10 [0, 4, 6, 3, 2, 1, 5, 7] = out551 :=
  of_decide_eq_true checkedBatch550.2.1

theorem checked552 : fastSearch 3 10 [4, 0, 2, 3, 6, 5, 1, 7] = out552 :=
  of_decide_eq_true checkedBatch550.2.2.1

theorem checked553 : fastSearch 3 10 [4, 0, 6, 3, 2, 5, 1, 7] = out553 :=
  of_decide_eq_true checkedBatch550.2.2.2.1

theorem checked554 : fastSearch 3 10 [4, 0, 2, 3, 6, 1, 7, 5] = out554 :=
  of_decide_eq_true checkedBatch550.2.2.2.2

def out555 : List Schedule := [[[[4], [0, 6], [3], [2], [1, 7], [5]], [[4], [6], [0], [3], [2, 7], [1, 5]], [[4], [6], [0, 3, 7], [2], [5], [1]], [[4], [6], [7], [3], [0, 2, 5], [1]], [[4, 6, 7], [3, 5], [2], [0], [1]], [[7], [6], [4, 5], [3], [2], [0, 1]]]]

def out556 : List Schedule := [[[[0, 4], [2, 3, 6, 7], [5], [1]], [[4], [0, 7], [6], [3], [2, 5], [1]], [[4, 7], [0, 6], [3], [5], [2], [1]], [[7], [4], [6], [0, 3, 5], [2], [1]], [[7], [4, 6], [5], [3], [0, 2], [1]], [[7], [6], [4, 5], [3], [2], [0, 1]]]]

def out557 : List Schedule := []

def out558 : List Schedule := [[[[0, 4], [2, 6], [3], [7], [5], [1]], [[4], [0], [6], [2, 3, 7], [5], [1]], [[4], [0, 6, 7], [3], [2], [5], [1]], [[4, 7], [6], [0], [3], [2, 5], [1]], [[7], [4], [6], [0, 3, 5], [2], [1]], [[7], [4, 6], [5], [3], [0, 2], [1]], [[7], [6], [4, 5], [3], [2], [0, 1]]]]

def out559 : List Schedule := []

private theorem checkedBatch555 :
    (decide (fastSearch 3 10 [4, 0, 6, 3, 2, 1, 7, 5] = out555) = true) ∧
    (decide (fastSearch 3 10 [0, 4, 2, 3, 6, 7, 5, 1] = out556) = true) ∧
    (decide (fastSearch 3 10 [0, 4, 3, 2, 6, 7, 5, 1] = out557) = true) ∧
    (decide (fastSearch 3 10 [0, 4, 2, 6, 3, 7, 5, 1] = out558) = true) ∧
    (decide (fastSearch 3 10 [0, 4, 6, 3, 2, 7, 5, 1] = out559) = true) := by decide +kernel

theorem checked555 : fastSearch 3 10 [4, 0, 6, 3, 2, 1, 7, 5] = out555 :=
  of_decide_eq_true checkedBatch555.1

theorem checked556 : fastSearch 3 10 [0, 4, 2, 3, 6, 7, 5, 1] = out556 :=
  of_decide_eq_true checkedBatch555.2.1

theorem checked557 : fastSearch 3 10 [0, 4, 3, 2, 6, 7, 5, 1] = out557 :=
  of_decide_eq_true checkedBatch555.2.2.1

theorem checked558 : fastSearch 3 10 [0, 4, 2, 6, 3, 7, 5, 1] = out558 :=
  of_decide_eq_true checkedBatch555.2.2.2.1

theorem checked559 : fastSearch 3 10 [0, 4, 6, 3, 2, 7, 5, 1] = out559 :=
  of_decide_eq_true checkedBatch555.2.2.2.2

end MarkedDeterminantCoverage3
