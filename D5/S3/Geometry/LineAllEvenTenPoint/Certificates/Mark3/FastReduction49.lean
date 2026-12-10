/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction49
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction49.checked980
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out980 : List Schedule := []

def out982 : List Schedule := []

def out983 : List Schedule := [[[[1, 2], [0, 3, 5, 7], [6], [4]], [[2], [1, 7], [5], [3], [0, 6], [4]], [[2], [7], [1, 5], [3], [6], [0, 4]], [[2], [7], [5], [1, 3, 6], [4], [0]], [[2, 7], [5], [6], [3], [1, 4], [0]], [[7], [2, 5, 6], [3], [4], [1], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]]]

def out984 : List Schedule := []

private theorem checkedBatch980 :
    (decide (fastSearch 3 10 [2, 1, 7, 3, 0, 5, 6, 4] = out980) = true) ∧
    (decide (fastNext 3 [1, 2, 0, 3, 7, 5, 4, 6] = [[[1], [2], [0, 3, 7], [5], [4], [6]],
      [[1, 2], [0], [3], [7], [5], [4, 6]],
      [[1, 2], [0, 3, 7], [5], [4, 6]]]) = true) ∧
    (decide (fastSearch 3 11 [1, 7, 5, 3, 2, 0, 4, 6] = out982) = true) ∧
    (decide (fastSearch 3 11 [1, 2, 0, 3, 5, 7, 6, 4] = out983) = true) ∧
    (decide (fastSearch 3 11 [1, 5, 3, 2, 0, 7, 6, 4] = out984) = true) := by decide +kernel

theorem checked980 : fastSearch 3 10 [2, 1, 7, 3, 0, 5, 6, 4] = out980 :=
  of_decide_eq_true checkedBatch980.1

theorem next981 : fastNext 3 [1, 2, 0, 3, 7, 5, 4, 6] = [[[1], [2], [0, 3, 7], [5], [4], [6]], [[1, 2], [0], [3], [7], [5], [4, 6]], [[1, 2], [0, 3, 7], [5], [4, 6]]] :=
  of_decide_eq_true checkedBatch980.2.1

theorem checked982 : fastSearch 3 11 [1, 7, 5, 3, 2, 0, 4, 6] = out982 :=
  of_decide_eq_true checkedBatch980.2.2.1

theorem checked983 : fastSearch 3 11 [1, 2, 0, 3, 5, 7, 6, 4] = out983 :=
  of_decide_eq_true checkedBatch980.2.2.2.1

theorem checked984 : fastSearch 3 11 [1, 5, 3, 2, 0, 7, 6, 4] = out984 :=
  of_decide_eq_true checkedBatch980.2.2.2.2

def out985 : List Schedule := []

def out986 : List Schedule := []

def out987 : List Schedule := []

def out988 : List Schedule := []

private theorem checkedBatch985 :
    (decide (fastSearch 3 11 [1, 0, 2, 3, 7, 5, 6, 4] = out985) = true) ∧
    (decide (fastSearch 3 11 [1, 3, 2, 0, 7, 5, 6, 4] = out986) = true) ∧
    (decide (fastSearch 3 11 [1, 2, 0, 7, 5, 3, 6, 4] = out987) = true) ∧
    (decide (fastSearch 3 11 [1, 0, 7, 5, 3, 2, 6, 4] = out988) = true) ∧
    (decide (fastNext 3 [1, 0, 2, 3, 5, 7, 4, 6] = [[[1], [0], [2, 3, 5], [7], [4], [6]],
      [[1], [0, 2], [3], [5, 7], [4], [6]],
      [[1], [0, 2, 3, 5, 7], [4], [6]],
      [[1], [0, 2], [3], [5], [7], [4, 6]],
      [[1], [0, 2, 3, 5], [7], [4, 6]],
      [[1], [0], [2], [3], [5, 7], [4, 6]],
      [[1], [0, 2, 3], [5, 7], [4, 6]],
      [[1], [0, 2], [3, 5, 7], [4, 6]],
      [[1], [0], [2, 3, 5, 7], [4, 6]],
      [[1], [0, 2, 3, 5, 7], [4, 6]]]) = true) := by decide +kernel

theorem checked985 : fastSearch 3 11 [1, 0, 2, 3, 7, 5, 6, 4] = out985 :=
  of_decide_eq_true checkedBatch985.1

theorem checked986 : fastSearch 3 11 [1, 3, 2, 0, 7, 5, 6, 4] = out986 :=
  of_decide_eq_true checkedBatch985.2.1

theorem checked987 : fastSearch 3 11 [1, 2, 0, 7, 5, 3, 6, 4] = out987 :=
  of_decide_eq_true checkedBatch985.2.2.1

theorem checked988 : fastSearch 3 11 [1, 0, 7, 5, 3, 2, 6, 4] = out988 :=
  of_decide_eq_true checkedBatch985.2.2.2.1

theorem next989 : fastNext 3 [1, 0, 2, 3, 5, 7, 4, 6] = [[[1], [0], [2, 3, 5], [7], [4], [6]], [[1], [0, 2], [3], [5, 7], [4], [6]], [[1], [0, 2, 3, 5, 7], [4], [6]], [[1], [0, 2], [3], [5], [7], [4, 6]], [[1], [0, 2, 3, 5], [7], [4, 6]], [[1], [0], [2], [3], [5, 7], [4, 6]], [[1], [0, 2, 3], [5, 7], [4, 6]], [[1], [0, 2], [3, 5, 7], [4, 6]], [[1], [0], [2, 3, 5, 7], [4, 6]], [[1], [0, 2, 3, 5, 7], [4, 6]]] :=
  of_decide_eq_true checkedBatch985.2.2.2.2

def out990 : List Schedule := []

def out991 : List Schedule := []

def out992 : List Schedule := []

def out993 : List Schedule := [[[[2], [0, 5, 7], [3], [6], [4], [1]], [[2], [7], [5], [0, 3, 6], [4], [1]], [[2, 7], [5, 6], [3], [0], [4], [1]], [[7], [2, 6], [5], [3], [0, 4], [1]], [[7], [6], [2, 5], [3], [4], [0, 1]], [[7], [6], [5], [2, 3, 4], [1], [0]]]]

private theorem checkedBatch990 :
    (decide (fastSearch 3 10 [5, 2, 0, 3, 1, 7, 4, 6] = out990) = true) ∧
    (decide (fastSearch 3 9 [2, 5, 0, 3, 7, 4, 1, 6] = out991) = true) ∧
    (decide (fastSearch 3 9 [2, 0, 5, 3, 7, 6, 4, 1] = out992) = true) ∧
    (decide (fastSearch 3 9 [2, 0, 5, 7, 3, 6, 4, 1] = out993) = true) ∧
    (decide (fastNext 3 [2, 0, 5, 3, 7, 1, 4, 6] = [[[2], [0, 5], [3], [7], [1, 4], [6]],
      [[2], [0, 5], [3], [7], [1], [4, 6]],
      [[2], [0], [5], [3], [7], [1, 4, 6]],
      [[2], [0], [5], [3, 7], [1, 4, 6]]]) = true) := by decide +kernel

theorem checked990 : fastSearch 3 10 [5, 2, 0, 3, 1, 7, 4, 6] = out990 :=
  of_decide_eq_true checkedBatch990.1

theorem checked991 : fastSearch 3 9 [2, 5, 0, 3, 7, 4, 1, 6] = out991 :=
  of_decide_eq_true checkedBatch990.2.1

theorem checked992 : fastSearch 3 9 [2, 0, 5, 3, 7, 6, 4, 1] = out992 :=
  of_decide_eq_true checkedBatch990.2.2.1

theorem checked993 : fastSearch 3 9 [2, 0, 5, 7, 3, 6, 4, 1] = out993 :=
  of_decide_eq_true checkedBatch990.2.2.2.1

theorem next994 : fastNext 3 [2, 0, 5, 3, 7, 1, 4, 6] = [[[2], [0, 5], [3], [7], [1, 4], [6]], [[2], [0, 5], [3], [7], [1], [4, 6]], [[2], [0], [5], [3], [7], [1, 4, 6]], [[2], [0], [5], [3, 7], [1, 4, 6]]] :=
  of_decide_eq_true checkedBatch990.2.2.2.2

def out995 : List Schedule := []

def out996 : List Schedule := []

def out997 : List Schedule := []

def out998 : List Schedule := []

def out999 : List Schedule := []

private theorem checkedBatch995 :
    (decide (fastSearch 3 9 [0, 5, 7, 3, 2, 1, 4, 6] = out995) = true) ∧
    (decide (fastSearch 3 9 [5, 0, 2, 3, 7, 4, 1, 6] = out996) = true) ∧
    (decide (fastSearch 3 9 [5, 0, 7, 3, 2, 4, 1, 6] = out997) = true) ∧
    (decide (fastSearch 3 9 [5, 0, 2, 3, 7, 1, 6, 4] = out998) = true) ∧
    (decide (fastSearch 3 9 [5, 0, 7, 3, 2, 1, 6, 4] = out999) = true) := by decide +kernel

theorem checked995 : fastSearch 3 9 [0, 5, 7, 3, 2, 1, 4, 6] = out995 :=
  of_decide_eq_true checkedBatch995.1

theorem checked996 : fastSearch 3 9 [5, 0, 2, 3, 7, 4, 1, 6] = out996 :=
  of_decide_eq_true checkedBatch995.2.1

theorem checked997 : fastSearch 3 9 [5, 0, 7, 3, 2, 4, 1, 6] = out997 :=
  of_decide_eq_true checkedBatch995.2.2.1

theorem checked998 : fastSearch 3 9 [5, 0, 2, 3, 7, 1, 6, 4] = out998 :=
  of_decide_eq_true checkedBatch995.2.2.2.1

theorem checked999 : fastSearch 3 9 [5, 0, 7, 3, 2, 1, 6, 4] = out999 :=
  of_decide_eq_true checkedBatch995.2.2.2.2

end MarkedDeterminantCoverage3
