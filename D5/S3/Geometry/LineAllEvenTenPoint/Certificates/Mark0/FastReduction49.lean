/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction49
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction49.checked980
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out980 : List Schedule := []

def out981 : List Schedule := []

def out982 : List Schedule := []

def out983 : List Schedule := []

def out984 : List Schedule := []

private theorem checkedBatch980 :
    (decide (fastSearch 0 9 [0, 3, 6, 1, 7, 4, 2, 5] = out980) = true) ∧
    (decide (fastSearch 0 9 [0, 3, 1, 7, 6, 4, 2, 5] = out981) = true) ∧
    (decide (fastSearch 0 9 [0, 3, 1, 7, 6, 2, 5, 4] = out982) = true) ∧
    (decide (fastSearch 0 9 [0, 3, 1, 6, 7, 5, 4, 2] = out983) = true) ∧
    (decide (fastSearch 0 9 [3, 0, 1, 6, 7, 5, 4, 2] = out984) = true) := by decide +kernel

theorem checked980 : fastSearch 0 9 [0, 3, 6, 1, 7, 4, 2, 5] = out980 :=
  of_decide_eq_true checkedBatch980.1

theorem checked981 : fastSearch 0 9 [0, 3, 1, 7, 6, 4, 2, 5] = out981 :=
  of_decide_eq_true checkedBatch980.2.1

theorem checked982 : fastSearch 0 9 [0, 3, 1, 7, 6, 2, 5, 4] = out982 :=
  of_decide_eq_true checkedBatch980.2.2.1

theorem checked983 : fastSearch 0 9 [0, 3, 1, 6, 7, 5, 4, 2] = out983 :=
  of_decide_eq_true checkedBatch980.2.2.2.1

theorem checked984 : fastSearch 0 9 [3, 0, 1, 6, 7, 5, 4, 2] = out984 :=
  of_decide_eq_true checkedBatch980.2.2.2.2

def out985 : List Schedule := []

def out986 : List Schedule := []

def out988 : List Schedule := []

def out989 : List Schedule := []

private theorem checkedBatch985 :
    (decide (fastSearch 0 9 [0, 3, 7, 6, 1, 5, 4, 2] = out985) = true) ∧
    (decide (fastSearch 0 9 [3, 0, 7, 6, 1, 5, 4, 2] = out986) = true) ∧
    (decide (fastNext 0 [0, 3, 1, 6, 7, 2, 4, 5] = [[[0], [3], [1, 6, 7], [2], [4], [5]],
      [[0, 3], [1, 6, 7], [2], [4], [5]],
      [[0], [3], [1, 6], [7], [2, 4], [5]],
      [[0], [3], [1], [6, 7], [2, 4], [5]],
      [[0], [3], [1, 6], [7], [2], [4, 5]],
      [[0], [3], [1], [6, 7], [2], [4, 5]],
      [[0], [3], [1], [6], [7], [2, 4, 5]],
      [[0, 3], [1], [6], [7], [2, 4, 5]],
      [[0], [3], [1, 6, 7], [2, 4, 5]],
      [[0, 3], [1, 6, 7], [2, 4, 5]]]) = true) ∧
    (decide (fastSearch 0 9 [0, 6, 1, 7, 3, 2, 4, 5] = out988) = true) ∧
    (decide (fastSearch 0 9 [0, 6, 1, 3, 7, 4, 2, 5] = out989) = true) := by decide +kernel

theorem checked985 : fastSearch 0 9 [0, 3, 7, 6, 1, 5, 4, 2] = out985 :=
  of_decide_eq_true checkedBatch985.1

theorem checked986 : fastSearch 0 9 [3, 0, 7, 6, 1, 5, 4, 2] = out986 :=
  of_decide_eq_true checkedBatch985.2.1

theorem next987 : fastNext 0 [0, 3, 1, 6, 7, 2, 4, 5] = [[[0], [3], [1, 6, 7], [2], [4], [5]], [[0, 3], [1, 6, 7], [2], [4], [5]], [[0], [3], [1, 6], [7], [2, 4], [5]], [[0], [3], [1], [6, 7], [2, 4], [5]], [[0], [3], [1, 6], [7], [2], [4, 5]], [[0], [3], [1], [6, 7], [2], [4, 5]], [[0], [3], [1], [6], [7], [2, 4, 5]], [[0, 3], [1], [6], [7], [2, 4, 5]], [[0], [3], [1, 6, 7], [2, 4, 5]], [[0, 3], [1, 6, 7], [2, 4, 5]]] :=
  of_decide_eq_true checkedBatch985.2.2.1

theorem checked988 : fastSearch 0 9 [0, 6, 1, 7, 3, 2, 4, 5] = out988 :=
  of_decide_eq_true checkedBatch985.2.2.2.1

theorem checked989 : fastSearch 0 9 [0, 6, 1, 3, 7, 4, 2, 5] = out989 :=
  of_decide_eq_true checkedBatch985.2.2.2.2

def out990 : List Schedule := []

def out991 : List Schedule := []

def out992 : List Schedule := []

def out993 : List Schedule := []

def out994 : List Schedule := []

private theorem checkedBatch990 :
    (decide (fastSearch 0 9 [0, 1, 6, 7, 3, 4, 2, 5] = out990) = true) ∧
    (decide (fastSearch 0 9 [6, 1, 0, 7, 3, 4, 2, 5] = out991) = true) ∧
    (decide (fastSearch 0 9 [0, 6, 1, 3, 7, 2, 5, 4] = out992) = true) ∧
    (decide (fastSearch 0 9 [0, 1, 6, 7, 3, 2, 5, 4] = out993) = true) ∧
    (decide (fastSearch 0 9 [6, 1, 0, 7, 3, 2, 5, 4] = out994) = true) := by decide +kernel

theorem checked990 : fastSearch 0 9 [0, 1, 6, 7, 3, 4, 2, 5] = out990 :=
  of_decide_eq_true checkedBatch990.1

theorem checked991 : fastSearch 0 9 [6, 1, 0, 7, 3, 4, 2, 5] = out991 :=
  of_decide_eq_true checkedBatch990.2.1

theorem checked992 : fastSearch 0 9 [0, 6, 1, 3, 7, 2, 5, 4] = out992 :=
  of_decide_eq_true checkedBatch990.2.2.1

theorem checked993 : fastSearch 0 9 [0, 1, 6, 7, 3, 2, 5, 4] = out993 :=
  of_decide_eq_true checkedBatch990.2.2.2.1

theorem checked994 : fastSearch 0 9 [6, 1, 0, 7, 3, 2, 5, 4] = out994 :=
  of_decide_eq_true checkedBatch990.2.2.2.2

def out995 : List Schedule := []

def out996 : List Schedule := []

def out997 : List Schedule := []

def out998 : List Schedule := []

def out999 : List Schedule := []

private theorem checkedBatch995 :
    (decide (fastSearch 0 9 [0, 1, 6, 3, 7, 5, 4, 2] = out995) = true) ∧
    (decide (fastSearch 0 9 [1, 0, 6, 3, 7, 5, 4, 2] = out996) = true) ∧
    (decide (fastSearch 0 9 [6, 1, 0, 3, 7, 5, 4, 2] = out997) = true) ∧
    (decide (fastSearch 0 9 [0, 6, 1, 7, 3, 5, 4, 2] = out998) = true) ∧
    (decide (fastSearch 0 9 [6, 1, 0, 7, 3, 5, 4, 2] = out999) = true) := by decide +kernel

theorem checked995 : fastSearch 0 9 [0, 1, 6, 3, 7, 5, 4, 2] = out995 :=
  of_decide_eq_true checkedBatch995.1

theorem checked996 : fastSearch 0 9 [1, 0, 6, 3, 7, 5, 4, 2] = out996 :=
  of_decide_eq_true checkedBatch995.2.1

theorem checked997 : fastSearch 0 9 [6, 1, 0, 3, 7, 5, 4, 2] = out997 :=
  of_decide_eq_true checkedBatch995.2.2.1

theorem checked998 : fastSearch 0 9 [0, 6, 1, 7, 3, 5, 4, 2] = out998 :=
  of_decide_eq_true checkedBatch995.2.2.2.1

theorem checked999 : fastSearch 0 9 [6, 1, 0, 7, 3, 5, 4, 2] = out999 :=
  of_decide_eq_true checkedBatch995.2.2.2.2

end MarkedDeterminantCoverage0
