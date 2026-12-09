/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction48
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction48.checked960
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out960 : List Schedule := []

def out961 : List Schedule := []

def out962 : List Schedule := []

def out963 : List Schedule := []

def out964 : List Schedule := []

private theorem checkedBatch960 :
    (decide (fastSearch 7 11 [0, 2, 5, 3, 6, 4, 1, 7] = out960) = true) ∧
    (decide (fastSearch 7 11 [5, 2, 0, 3, 6, 4, 1, 7] = out961) = true) ∧
    (decide (fastSearch 7 11 [5, 2, 0, 3, 1, 4, 7, 6] = out962) = true) ∧
    (decide (fastSearch 7 11 [5, 2, 0, 3, 1, 7, 6, 4] = out963) = true) ∧
    (decide (fastSearch 7 11 [2, 0, 5, 3, 7, 6, 4, 1] = out964) = true) := by decide +kernel

theorem checked960 : fastSearch 7 11 [0, 2, 5, 3, 6, 4, 1, 7] = out960 :=
  of_decide_eq_true checkedBatch960.1

theorem checked961 : fastSearch 7 11 [5, 2, 0, 3, 6, 4, 1, 7] = out961 :=
  of_decide_eq_true checkedBatch960.2.1

theorem checked962 : fastSearch 7 11 [5, 2, 0, 3, 1, 4, 7, 6] = out962 :=
  of_decide_eq_true checkedBatch960.2.2.1

theorem checked963 : fastSearch 7 11 [5, 2, 0, 3, 1, 7, 6, 4] = out963 :=
  of_decide_eq_true checkedBatch960.2.2.2.1

theorem checked964 : fastSearch 7 11 [2, 0, 5, 3, 7, 6, 4, 1] = out964 :=
  of_decide_eq_true checkedBatch960.2.2.2.2

def out965 : List Schedule := []

def out966 : List Schedule := []

def out968 : List Schedule := []

def out969 : List Schedule := []

private theorem checkedBatch965 :
    (decide (fastSearch 7 11 [0, 5, 2, 3, 7, 6, 4, 1] = out965) = true) ∧
    (decide (fastSearch 7 11 [5, 2, 0, 3, 7, 6, 4, 1] = out966) = true) ∧
    (decide (fastNext 7 [0, 2, 5, 3, 1, 4, 6, 7] = [[[0, 2, 5], [3], [1], [4], [6], [7]],
      [[0, 2], [5], [3], [1, 4], [6], [7]],
      [[0], [2, 5], [3], [1, 4], [6], [7]],
      [[0, 2], [5], [3], [1], [4, 6], [7]],
      [[0], [2, 5], [3], [1], [4, 6], [7]],
      [[0], [2], [5], [3], [1, 4, 6], [7]],
      [[0, 2, 5], [3], [1, 4, 6], [7]],
      [[0, 2, 5], [3], [1], [4], [6, 7]],
      [[0, 2, 5], [3], [1], [4, 6, 7]],
      [[0, 2], [5], [3], [1, 4, 6, 7]],
      [[0], [2, 5], [3], [1, 4, 6, 7]],
      [[0, 2, 5], [3], [1, 4, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [2, 0, 3, 1, 6, 5, 4, 7] = out968) = true) ∧
    (decide (fastSearch 7 11 [2, 0, 1, 6, 5, 3, 4, 7] = out969) = true) := by decide +kernel

theorem checked965 : fastSearch 7 11 [0, 5, 2, 3, 7, 6, 4, 1] = out965 :=
  of_decide_eq_true checkedBatch965.1

theorem checked966 : fastSearch 7 11 [5, 2, 0, 3, 7, 6, 4, 1] = out966 :=
  of_decide_eq_true checkedBatch965.2.1

theorem next967 : fastNext 7 [0, 2, 5, 3, 1, 4, 6, 7] = [[[0, 2, 5], [3], [1], [4], [6], [7]], [[0, 2], [5], [3], [1, 4], [6], [7]], [[0], [2, 5], [3], [1, 4], [6], [7]], [[0, 2], [5], [3], [1], [4, 6], [7]], [[0], [2, 5], [3], [1], [4, 6], [7]], [[0], [2], [5], [3], [1, 4, 6], [7]], [[0, 2, 5], [3], [1, 4, 6], [7]], [[0, 2, 5], [3], [1], [4], [6, 7]], [[0, 2, 5], [3], [1], [4, 6, 7]], [[0, 2], [5], [3], [1, 4, 6, 7]], [[0], [2, 5], [3], [1, 4, 6, 7]], [[0, 2, 5], [3], [1, 4, 6, 7]]] :=
  of_decide_eq_true checkedBatch965.2.2.1

theorem checked968 : fastSearch 7 11 [2, 0, 3, 1, 6, 5, 4, 7] = out968 :=
  of_decide_eq_true checkedBatch965.2.2.2.1

theorem checked969 : fastSearch 7 11 [2, 0, 1, 6, 5, 3, 4, 7] = out969 :=
  of_decide_eq_true checkedBatch965.2.2.2.2

def out970 : List Schedule := []

def out971 : List Schedule := []

def out972 : List Schedule := []

def out973 : List Schedule := []

def out974 : List Schedule := []

private theorem checkedBatch970 :
    (decide (fastSearch 7 11 [2, 6, 5, 3, 1, 0, 4, 7] = out970) = true) ∧
    (decide (fastSearch 7 11 [2, 3, 1, 0, 5, 6, 7, 4] = out971) = true) ∧
    (decide (fastSearch 7 11 [2, 0, 5, 3, 1, 6, 7, 4] = out972) = true) ∧
    (decide (fastSearch 7 11 [2, 5, 3, 1, 0, 6, 7, 4] = out973) = true) ∧
    (decide (fastSearch 7 11 [2, 0, 1, 6, 5, 3, 7, 4] = out974) = true) := by decide +kernel

theorem checked970 : fastSearch 7 11 [2, 6, 5, 3, 1, 0, 4, 7] = out970 :=
  of_decide_eq_true checkedBatch970.1

theorem checked971 : fastSearch 7 11 [2, 3, 1, 0, 5, 6, 7, 4] = out971 :=
  of_decide_eq_true checkedBatch970.2.1

theorem checked972 : fastSearch 7 11 [2, 0, 5, 3, 1, 6, 7, 4] = out972 :=
  of_decide_eq_true checkedBatch970.2.2.1

theorem checked973 : fastSearch 7 11 [2, 5, 3, 1, 0, 6, 7, 4] = out973 :=
  of_decide_eq_true checkedBatch970.2.2.2.1

theorem checked974 : fastSearch 7 11 [2, 0, 1, 6, 5, 3, 7, 4] = out974 :=
  of_decide_eq_true checkedBatch970.2.2.2.2

def out975 : List Schedule := []

def out976 : List Schedule := []

def out978 : List Schedule := []

def out979 : List Schedule := []

private theorem checkedBatch975 :
    (decide (fastSearch 7 11 [2, 0, 6, 5, 3, 1, 7, 4] = out975) = true) ∧
    (decide (fastSearch 7 11 [2, 6, 5, 3, 1, 0, 7, 4] = out976) = true) ∧
    (decide (fastNext 7 [2, 0, 1, 3, 5, 6, 4, 7] = [[[2], [0, 1, 3], [5], [6], [4], [7]],
      [[2], [0, 1], [3, 5], [6], [4], [7]],
      [[2], [0], [1, 3, 5], [6], [4], [7]],
      [[2], [0, 1], [3], [5, 6], [4], [7]],
      [[2], [0], [1, 3], [5, 6], [4], [7]],
      [[2], [0], [1], [3, 5, 6], [4], [7]],
      [[2], [0, 1, 3, 5, 6], [4], [7]],
      [[2], [0, 1, 3], [5], [6], [4, 7]],
      [[2], [0], [1, 3, 5], [6], [4, 7]],
      [[2], [0, 1, 3, 5], [6], [4, 7]],
      [[2], [0], [1], [3, 5, 6], [4, 7]],
      [[2], [0], [1, 3, 5, 6], [4, 7]],
      [[2], [0, 1, 3, 5, 6], [4, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [3, 0, 5, 2, 1, 6, 4, 7] = out978) = true) ∧
    (decide (fastSearch 7 10 [3, 0, 2, 5, 6, 1, 4, 7] = out979) = true) := by decide +kernel

theorem checked975 : fastSearch 7 11 [2, 0, 6, 5, 3, 1, 7, 4] = out975 :=
  of_decide_eq_true checkedBatch975.1

theorem checked976 : fastSearch 7 11 [2, 6, 5, 3, 1, 0, 7, 4] = out976 :=
  of_decide_eq_true checkedBatch975.2.1

theorem next977 : fastNext 7 [2, 0, 1, 3, 5, 6, 4, 7] = [[[2], [0, 1, 3], [5], [6], [4], [7]], [[2], [0, 1], [3, 5], [6], [4], [7]], [[2], [0], [1, 3, 5], [6], [4], [7]], [[2], [0, 1], [3], [5, 6], [4], [7]], [[2], [0], [1, 3], [5, 6], [4], [7]], [[2], [0], [1], [3, 5, 6], [4], [7]], [[2], [0, 1, 3, 5, 6], [4], [7]], [[2], [0, 1, 3], [5], [6], [4, 7]], [[2], [0], [1, 3, 5], [6], [4, 7]], [[2], [0, 1, 3, 5], [6], [4, 7]], [[2], [0], [1], [3, 5, 6], [4, 7]], [[2], [0], [1, 3, 5, 6], [4, 7]], [[2], [0, 1, 3, 5, 6], [4, 7]]] :=
  of_decide_eq_true checkedBatch975.2.2.1

theorem checked978 : fastSearch 7 10 [3, 0, 5, 2, 1, 6, 4, 7] = out978 :=
  of_decide_eq_true checkedBatch975.2.2.2.1

theorem checked979 : fastSearch 7 10 [3, 0, 2, 5, 6, 1, 4, 7] = out979 :=
  of_decide_eq_true checkedBatch975.2.2.2.2

end MarkedDeterminantCoverage7
