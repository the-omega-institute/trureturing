/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction48
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction48.checked960
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out960 : List Schedule := []

def out961 : List Schedule := []

def out962 : List Schedule := []

def out963 : List Schedule := []

def out964 : List Schedule := []

private theorem checkedBatch960 :
    (decide (fastSearch 0 11 [0, 1, 3, 4, 7, 6, 2, 5] = out960) = true) ∧
    (decide (fastSearch 0 11 [1, 0, 3, 4, 7, 6, 2, 5] = out961) = true) ∧
    (decide (fastSearch 0 11 [3, 1, 0, 4, 7, 6, 2, 5] = out962) = true) ∧
    (decide (fastSearch 0 11 [0, 4, 3, 1, 7, 6, 2, 5] = out963) = true) ∧
    (decide (fastSearch 0 11 [4, 3, 1, 0, 7, 6, 2, 5] = out964) = true) := by decide +kernel

theorem checked960 : fastSearch 0 11 [0, 1, 3, 4, 7, 6, 2, 5] = out960 :=
  of_decide_eq_true checkedBatch960.1

theorem checked961 : fastSearch 0 11 [1, 0, 3, 4, 7, 6, 2, 5] = out961 :=
  of_decide_eq_true checkedBatch960.2.1

theorem checked962 : fastSearch 0 11 [3, 1, 0, 4, 7, 6, 2, 5] = out962 :=
  of_decide_eq_true checkedBatch960.2.2.1

theorem checked963 : fastSearch 0 11 [0, 4, 3, 1, 7, 6, 2, 5] = out963 :=
  of_decide_eq_true checkedBatch960.2.2.2.1

theorem checked964 : fastSearch 0 11 [4, 3, 1, 0, 7, 6, 2, 5] = out964 :=
  of_decide_eq_true checkedBatch960.2.2.2.2

def out966 : List Schedule := []

def out967 : List Schedule := []

def out968 : List Schedule := []

def out969 : List Schedule := []

private theorem checkedBatch965 :
    (decide (fastNext 0 [0, 1, 3, 4, 2, 6, 7, 5] = [[[0], [1, 3, 4], [2], [6], [7], [5]],
      [[0], [1, 3], [4], [2, 6], [7], [5]],
      [[0], [1], [3, 4], [2, 6], [7], [5]],
      [[0, 1, 3, 4], [2, 6], [7], [5]],
      [[0], [1, 3], [4], [2], [6, 7], [5]],
      [[0], [1], [3, 4], [2], [6, 7], [5]],
      [[0, 1, 3, 4], [2], [6, 7], [5]],
      [[0], [1], [3], [4], [2, 6, 7], [5]],
      [[0, 1], [3], [4], [2, 6, 7], [5]],
      [[0, 1, 3], [4], [2, 6, 7], [5]],
      [[0], [1, 3, 4], [2, 6, 7], [5]],
      [[0, 1, 3, 4], [2, 6, 7], [5]]]) = true) ∧
    (decide (fastSearch 0 12 [3, 1, 0, 4, 2, 6, 7, 5] = out966) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 6, 2, 1, 7, 4, 5] = out967) = true) ∧
    (decide (fastSearch 0 10 [3, 0, 6, 2, 1, 7, 4, 5] = out968) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 1, 7, 6, 2, 4, 5] = out969) = true) := by decide +kernel

theorem next965 : fastNext 0 [0, 1, 3, 4, 2, 6, 7, 5] = [[[0], [1, 3, 4], [2], [6], [7], [5]], [[0], [1, 3], [4], [2, 6], [7], [5]], [[0], [1], [3, 4], [2, 6], [7], [5]], [[0, 1, 3, 4], [2, 6], [7], [5]], [[0], [1, 3], [4], [2], [6, 7], [5]], [[0], [1], [3, 4], [2], [6, 7], [5]], [[0, 1, 3, 4], [2], [6, 7], [5]], [[0], [1], [3], [4], [2, 6, 7], [5]], [[0, 1], [3], [4], [2, 6, 7], [5]], [[0, 1, 3], [4], [2, 6, 7], [5]], [[0], [1, 3, 4], [2, 6, 7], [5]], [[0, 1, 3, 4], [2, 6, 7], [5]]] :=
  of_decide_eq_true checkedBatch965.1

theorem checked966 : fastSearch 0 12 [3, 1, 0, 4, 2, 6, 7, 5] = out966 :=
  of_decide_eq_true checkedBatch965.2.1

theorem checked967 : fastSearch 0 10 [0, 3, 6, 2, 1, 7, 4, 5] = out967 :=
  of_decide_eq_true checkedBatch965.2.2.1

theorem checked968 : fastSearch 0 10 [3, 0, 6, 2, 1, 7, 4, 5] = out968 :=
  of_decide_eq_true checkedBatch965.2.2.2.1

theorem checked969 : fastSearch 0 10 [0, 3, 1, 7, 6, 2, 4, 5] = out969 :=
  of_decide_eq_true checkedBatch965.2.2.2.2

def out970 : List Schedule := []

def out971 : List Schedule := []

def out972 : List Schedule := []

def out973 : List Schedule := []

def out974 : List Schedule := []

private theorem checkedBatch970 :
    (decide (fastSearch 0 10 [3, 0, 1, 7, 6, 2, 4, 5] = out970) = true) ∧
    (decide (fastSearch 0 10 [3, 0, 7, 6, 2, 1, 4, 5] = out971) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 1, 6, 2, 7, 5, 4] = out972) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 1, 2, 7, 6, 5, 4] = out973) = true) ∧
    (decide (fastSearch 0 10 [3, 0, 2, 1, 7, 6, 5, 4] = out974) = true) := by decide +kernel

theorem checked970 : fastSearch 0 10 [3, 0, 1, 7, 6, 2, 4, 5] = out970 :=
  of_decide_eq_true checkedBatch970.1

theorem checked971 : fastSearch 0 10 [3, 0, 7, 6, 2, 1, 4, 5] = out971 :=
  of_decide_eq_true checkedBatch970.2.1

theorem checked972 : fastSearch 0 10 [0, 3, 1, 6, 2, 7, 5, 4] = out972 :=
  of_decide_eq_true checkedBatch970.2.2.1

theorem checked973 : fastSearch 0 10 [0, 3, 1, 2, 7, 6, 5, 4] = out973 :=
  of_decide_eq_true checkedBatch970.2.2.2.1

theorem checked974 : fastSearch 0 10 [3, 0, 2, 1, 7, 6, 5, 4] = out974 :=
  of_decide_eq_true checkedBatch970.2.2.2.2

def out975 : List Schedule := []

def out977 : List Schedule := []

def out978 : List Schedule := []

def out979 : List Schedule := []

private theorem checkedBatch975 :
    (decide (fastSearch 0 10 [3, 0, 7, 6, 2, 1, 5, 4] = out975) = true) ∧
    (decide (fastNext 0 [0, 3, 1, 2, 6, 7, 4, 5] = [[[0], [3], [1, 2, 6], [7], [4], [5]],
      [[0, 3], [1, 2, 6], [7], [4], [5]],
      [[0], [3], [1, 2], [6, 7], [4], [5]],
      [[0], [3], [1], [2, 6, 7], [4], [5]],
      [[0, 3], [1], [2, 6, 7], [4], [5]],
      [[0, 3], [1, 2, 6, 7], [4], [5]],
      [[0], [3], [1, 2], [6], [7], [4, 5]],
      [[0], [3], [1], [2, 6], [7], [4, 5]],
      [[0], [3], [1], [2], [6, 7], [4, 5]],
      [[0, 3], [1, 2], [6, 7], [4, 5]],
      [[0, 3], [1, 2, 6, 7], [4, 5]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 6, 3, 1, 2, 7, 4, 5] = out977) = true) ∧
    (decide (fastSearch 0 9 [0, 3, 7, 6, 1, 2, 4, 5] = out978) = true) ∧
    (decide (fastSearch 0 9 [3, 0, 7, 6, 1, 2, 4, 5] = out979) = true) := by decide +kernel

theorem checked975 : fastSearch 0 10 [3, 0, 7, 6, 2, 1, 5, 4] = out975 :=
  of_decide_eq_true checkedBatch975.1

theorem next976 : fastNext 0 [0, 3, 1, 2, 6, 7, 4, 5] = [[[0], [3], [1, 2, 6], [7], [4], [5]], [[0, 3], [1, 2, 6], [7], [4], [5]], [[0], [3], [1, 2], [6, 7], [4], [5]], [[0], [3], [1], [2, 6, 7], [4], [5]], [[0, 3], [1], [2, 6, 7], [4], [5]], [[0, 3], [1, 2, 6, 7], [4], [5]], [[0], [3], [1, 2], [6], [7], [4, 5]], [[0], [3], [1], [2, 6], [7], [4, 5]], [[0], [3], [1], [2], [6, 7], [4, 5]], [[0, 3], [1, 2], [6, 7], [4, 5]], [[0, 3], [1, 2, 6, 7], [4, 5]]] :=
  of_decide_eq_true checkedBatch975.2.1

theorem checked977 : fastSearch 0 10 [0, 6, 3, 1, 2, 7, 4, 5] = out977 :=
  of_decide_eq_true checkedBatch975.2.2.1

theorem checked978 : fastSearch 0 9 [0, 3, 7, 6, 1, 2, 4, 5] = out978 :=
  of_decide_eq_true checkedBatch975.2.2.2.1

theorem checked979 : fastSearch 0 9 [3, 0, 7, 6, 1, 2, 4, 5] = out979 :=
  of_decide_eq_true checkedBatch975.2.2.2.2

end MarkedDeterminantCoverage0
