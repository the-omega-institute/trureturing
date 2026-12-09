/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction65
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction65.checked1300
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1300 : List Schedule := []

def out1301 : List Schedule := []

def out1302 : List Schedule := []

def out1304 : List Schedule := []

private theorem checkedBatch1300 :
    (decide (fastSearch 7 9 [3, 1, 6, 4, 0, 7, 5, 2] = out1300) = true) ∧
    (decide (fastSearch 7 9 [1, 6, 3, 4, 0, 7, 5, 2] = out1301) = true) ∧
    (decide (fastSearch 7 9 [6, 3, 1, 4, 0, 7, 5, 2] = out1302) = true) ∧
    (decide (fastNext 7 [1, 3, 6, 0, 4, 2, 5, 7] = [[[1, 3, 6], [0], [4], [2], [5], [7]],
      [[1, 3], [6], [0, 4], [2], [5], [7]],
      [[1], [3, 6], [0, 4], [2], [5], [7]],
      [[1, 3], [6], [0], [4], [2, 5], [7]],
      [[1], [3, 6], [0], [4], [2, 5], [7]],
      [[1], [3], [6], [0, 4], [2, 5], [7]],
      [[1, 3, 6], [0, 4], [2, 5], [7]],
      [[1, 3, 6], [0], [4], [2], [5, 7]],
      [[1, 3, 6], [0], [4], [2, 5, 7]],
      [[1, 3], [6], [0, 4], [2, 5, 7]],
      [[1], [3, 6], [0, 4], [2, 5, 7]],
      [[1, 3, 6], [0, 4], [2, 5, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [3, 1, 0, 6, 2, 5, 4, 7] = out1304) = true) := by decide +kernel

theorem checked1300 : fastSearch 7 9 [3, 1, 6, 4, 0, 7, 5, 2] = out1300 :=
  of_decide_eq_true checkedBatch1300.1

theorem checked1301 : fastSearch 7 9 [1, 6, 3, 4, 0, 7, 5, 2] = out1301 :=
  of_decide_eq_true checkedBatch1300.2.1

theorem checked1302 : fastSearch 7 9 [6, 3, 1, 4, 0, 7, 5, 2] = out1302 :=
  of_decide_eq_true checkedBatch1300.2.2.1

theorem next1303 : fastNext 7 [1, 3, 6, 0, 4, 2, 5, 7] = [[[1, 3, 6], [0], [4], [2], [5], [7]], [[1, 3], [6], [0, 4], [2], [5], [7]], [[1], [3, 6], [0, 4], [2], [5], [7]], [[1, 3], [6], [0], [4], [2, 5], [7]], [[1], [3, 6], [0], [4], [2, 5], [7]], [[1], [3], [6], [0, 4], [2, 5], [7]], [[1, 3, 6], [0, 4], [2, 5], [7]], [[1, 3, 6], [0], [4], [2], [5, 7]], [[1, 3, 6], [0], [4], [2, 5, 7]], [[1, 3], [6], [0, 4], [2, 5, 7]], [[1], [3, 6], [0, 4], [2, 5, 7]], [[1, 3, 6], [0, 4], [2, 5, 7]]] :=
  of_decide_eq_true checkedBatch1300.2.2.2.1

theorem checked1304 : fastSearch 7 10 [3, 1, 0, 6, 2, 5, 4, 7] = out1304 :=
  of_decide_eq_true checkedBatch1300.2.2.2.2

def out1305 : List Schedule := []

def out1306 : List Schedule := []

def out1307 : List Schedule := []

def out1308 : List Schedule := []

def out1309 : List Schedule := []

private theorem checkedBatch1305 :
    (decide (fastSearch 7 10 [1, 3, 6, 0, 2, 5, 4, 7] = out1305) = true) ∧
    (decide (fastSearch 7 10 [1, 3, 0, 6, 5, 4, 2, 7] = out1306) = true) ∧
    (decide (fastSearch 7 10 [3, 1, 6, 0, 5, 4, 2, 7] = out1307) = true) ∧
    (decide (fastSearch 7 10 [3, 1, 6, 0, 4, 2, 7, 5] = out1308) = true) ∧
    (decide (fastSearch 7 10 [3, 1, 6, 0, 2, 7, 5, 4] = out1309) = true) := by decide +kernel

theorem checked1305 : fastSearch 7 10 [1, 3, 6, 0, 2, 5, 4, 7] = out1305 :=
  of_decide_eq_true checkedBatch1305.1

theorem checked1306 : fastSearch 7 10 [1, 3, 0, 6, 5, 4, 2, 7] = out1306 :=
  of_decide_eq_true checkedBatch1305.2.1

theorem checked1307 : fastSearch 7 10 [3, 1, 6, 0, 5, 4, 2, 7] = out1307 :=
  of_decide_eq_true checkedBatch1305.2.2.1

theorem checked1308 : fastSearch 7 10 [3, 1, 6, 0, 4, 2, 7, 5] = out1308 :=
  of_decide_eq_true checkedBatch1305.2.2.2.1

theorem checked1309 : fastSearch 7 10 [3, 1, 6, 0, 2, 7, 5, 4] = out1309 :=
  of_decide_eq_true checkedBatch1305.2.2.2.2

def out1310 : List Schedule := []

def out1311 : List Schedule := []

def out1312 : List Schedule := []

def out1314 : List Schedule := []

private theorem checkedBatch1310 :
    (decide (fastSearch 7 10 [3, 1, 0, 6, 7, 5, 4, 2] = out1310) = true) ∧
    (decide (fastSearch 7 10 [1, 3, 6, 0, 7, 5, 4, 2] = out1311) = true) ∧
    (decide (fastSearch 7 10 [3, 1, 6, 0, 7, 5, 4, 2] = out1312) = true) ∧
    (decide (fastNext 7 [1, 3, 0, 6, 2, 4, 5, 7] = [[[1, 3], [0, 6], [2], [4], [5], [7]],
      [[1, 3], [0], [6], [2, 4], [5], [7]],
      [[1], [3], [0, 6], [2, 4], [5], [7]],
      [[1, 3], [0], [6], [2], [4, 5], [7]],
      [[1], [3], [0, 6], [2], [4, 5], [7]],
      [[1], [3], [0], [6], [2, 4, 5], [7]],
      [[1, 3], [0, 6], [2, 4, 5], [7]],
      [[1, 3], [0, 6], [2, 4], [5, 7]],
      [[1, 3], [0, 6], [2], [4, 5, 7]],
      [[1, 3], [0], [6], [2, 4, 5, 7]],
      [[1], [3], [0, 6], [2, 4, 5, 7]],
      [[1, 3], [0, 6], [2, 4, 5, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [1, 6, 3, 0, 2, 5, 4, 7] = out1314) = true) := by decide +kernel

theorem checked1310 : fastSearch 7 10 [3, 1, 0, 6, 7, 5, 4, 2] = out1310 :=
  of_decide_eq_true checkedBatch1310.1

theorem checked1311 : fastSearch 7 10 [1, 3, 6, 0, 7, 5, 4, 2] = out1311 :=
  of_decide_eq_true checkedBatch1310.2.1

theorem checked1312 : fastSearch 7 10 [3, 1, 6, 0, 7, 5, 4, 2] = out1312 :=
  of_decide_eq_true checkedBatch1310.2.2.1

theorem next1313 : fastNext 7 [1, 3, 0, 6, 2, 4, 5, 7] = [[[1, 3], [0, 6], [2], [4], [5], [7]], [[1, 3], [0], [6], [2, 4], [5], [7]], [[1], [3], [0, 6], [2, 4], [5], [7]], [[1, 3], [0], [6], [2], [4, 5], [7]], [[1], [3], [0, 6], [2], [4, 5], [7]], [[1], [3], [0], [6], [2, 4, 5], [7]], [[1, 3], [0, 6], [2, 4, 5], [7]], [[1, 3], [0, 6], [2, 4], [5, 7]], [[1, 3], [0, 6], [2], [4, 5, 7]], [[1, 3], [0], [6], [2, 4, 5, 7]], [[1], [3], [0, 6], [2, 4, 5, 7]], [[1, 3], [0, 6], [2, 4, 5, 7]]] :=
  of_decide_eq_true checkedBatch1310.2.2.2.1

theorem checked1314 : fastSearch 7 10 [1, 6, 3, 0, 2, 5, 4, 7] = out1314 :=
  of_decide_eq_true checkedBatch1310.2.2.2.2

def out1315 : List Schedule := []

def out1316 : List Schedule := []

def out1318 : List Schedule := []

private theorem checkedBatch1315 :
    (decide (fastSearch 7 10 [1, 0, 6, 3, 5, 2, 4, 7] = out1315) = true) ∧
    (decide (fastSearch 7 10 [1, 6, 3, 0, 2, 5, 7, 4] = out1316) = true) ∧
    (decide (fastNext 7 [1, 0, 3, 6, 2, 5, 4, 7] = [[[1], [0, 3, 6], [2], [5], [4], [7]],
      [[1], [0, 3], [6], [2, 5], [4], [7]],
      [[1], [0], [3, 6], [2, 5], [4], [7]],
      [[1], [0, 3, 6], [2], [5], [4, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [1, 3, 0, 6, 2, 7, 5, 4] = out1318) = true) ∧
    (decide (fastNext 7 [1, 0, 3, 2, 6, 4, 5, 7] = [[[1], [0, 3], [2, 6], [4], [5], [7]],
      [[1], [0, 3], [2], [6], [4, 5], [7]],
      [[1], [0], [3], [2, 6], [4, 5], [7]],
      [[1], [0, 3], [2, 6], [4, 5, 7]]]) = true) := by decide +kernel

theorem checked1315 : fastSearch 7 10 [1, 0, 6, 3, 5, 2, 4, 7] = out1315 :=
  of_decide_eq_true checkedBatch1315.1

theorem checked1316 : fastSearch 7 10 [1, 6, 3, 0, 2, 5, 7, 4] = out1316 :=
  of_decide_eq_true checkedBatch1315.2.1

theorem next1317 : fastNext 7 [1, 0, 3, 6, 2, 5, 4, 7] = [[[1], [0, 3, 6], [2], [5], [4], [7]], [[1], [0, 3], [6], [2, 5], [4], [7]], [[1], [0], [3, 6], [2, 5], [4], [7]], [[1], [0, 3, 6], [2], [5], [4, 7]]] :=
  of_decide_eq_true checkedBatch1315.2.2.1

theorem checked1318 : fastSearch 7 11 [1, 3, 0, 6, 2, 7, 5, 4] = out1318 :=
  of_decide_eq_true checkedBatch1315.2.2.2.1

theorem next1319 : fastNext 7 [1, 0, 3, 2, 6, 4, 5, 7] = [[[1], [0, 3], [2, 6], [4], [5], [7]], [[1], [0, 3], [2], [6], [4, 5], [7]], [[1], [0], [3], [2, 6], [4, 5], [7]], [[1], [0, 3], [2, 6], [4, 5, 7]]] :=
  of_decide_eq_true checkedBatch1315.2.2.2.2

end MarkedDeterminantCoverage7
