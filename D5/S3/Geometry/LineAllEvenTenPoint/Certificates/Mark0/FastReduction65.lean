/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction65
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction65.checked1300
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1300 : List Schedule := []

def out1301 : List Schedule := []

def out1302 : List Schedule := []

def out1303 : List Schedule := []

private theorem checkedBatch1300 :
    (decide (fastSearch 0 9 [0, 4, 2, 7, 1, 6, 5, 3] = out1300) = true) ∧
    (decide (fastSearch 0 9 [4, 0, 2, 7, 1, 6, 5, 3] = out1301) = true) ∧
    (decide (fastSearch 0 9 [4, 0, 2, 7, 6, 5, 3, 1] = out1302) = true) ∧
    (decide (fastSearch 0 9 [4, 0, 7, 2, 6, 5, 3, 1] = out1303) = true) ∧
    (decide (fastNext 0 [0, 4, 2, 7, 1, 3, 5, 6] = [[[0], [4], [2, 7], [1, 3], [5], [6]],
      [[0], [4], [2, 7], [1], [3, 5], [6]],
      [[0], [4], [2], [7], [1, 3, 5], [6]],
      [[0, 4], [2], [7], [1, 3, 5], [6]],
      [[0], [4], [2, 7], [1], [3], [5, 6]],
      [[0], [4], [2], [7], [1, 3], [5, 6]],
      [[0, 4], [2, 7], [1, 3], [5, 6]],
      [[0], [4], [2], [7], [1], [3, 5, 6]],
      [[0, 4], [2], [7], [1], [3, 5, 6]],
      [[0, 4], [2], [7], [1, 3, 5, 6]],
      [[0, 4], [2, 7], [1, 3, 5, 6]]]) = true) := by decide +kernel

theorem checked1300 : fastSearch 0 9 [0, 4, 2, 7, 1, 6, 5, 3] = out1300 :=
  of_decide_eq_true checkedBatch1300.1

theorem checked1301 : fastSearch 0 9 [4, 0, 2, 7, 1, 6, 5, 3] = out1301 :=
  of_decide_eq_true checkedBatch1300.2.1

theorem checked1302 : fastSearch 0 9 [4, 0, 2, 7, 6, 5, 3, 1] = out1302 :=
  of_decide_eq_true checkedBatch1300.2.2.1

theorem checked1303 : fastSearch 0 9 [4, 0, 7, 2, 6, 5, 3, 1] = out1303 :=
  of_decide_eq_true checkedBatch1300.2.2.2.1

theorem next1304 : fastNext 0 [0, 4, 2, 7, 1, 3, 5, 6] = [[[0], [4], [2, 7], [1, 3], [5], [6]], [[0], [4], [2, 7], [1], [3, 5], [6]], [[0], [4], [2], [7], [1, 3, 5], [6]], [[0, 4], [2], [7], [1, 3, 5], [6]], [[0], [4], [2, 7], [1], [3], [5, 6]], [[0], [4], [2], [7], [1, 3], [5, 6]], [[0, 4], [2, 7], [1, 3], [5, 6]], [[0], [4], [2], [7], [1], [3, 5, 6]], [[0, 4], [2], [7], [1], [3, 5, 6]], [[0, 4], [2], [7], [1, 3, 5, 6]], [[0, 4], [2, 7], [1, 3, 5, 6]]] :=
  of_decide_eq_true checkedBatch1300.2.2.2.2

def out1305 : List Schedule := []

def out1306 : List Schedule := []

def out1307 : List Schedule := []

def out1308 : List Schedule := []

def out1309 : List Schedule := []

private theorem checkedBatch1305 :
    (decide (fastSearch 0 9 [0, 7, 4, 2, 1, 5, 3, 6] = out1305) = true) ∧
    (decide (fastSearch 0 9 [0, 4, 2, 7, 5, 1, 3, 6] = out1306) = true) ∧
    (decide (fastSearch 0 9 [0, 2, 7, 4, 5, 1, 3, 6] = out1307) = true) ∧
    (decide (fastSearch 0 9 [7, 4, 2, 0, 5, 1, 3, 6] = out1308) = true) ∧
    (decide (fastSearch 0 9 [0, 4, 2, 7, 1, 5, 6, 3] = out1309) = true) := by decide +kernel

theorem checked1305 : fastSearch 0 9 [0, 7, 4, 2, 1, 5, 3, 6] = out1305 :=
  of_decide_eq_true checkedBatch1305.1

theorem checked1306 : fastSearch 0 9 [0, 4, 2, 7, 5, 1, 3, 6] = out1306 :=
  of_decide_eq_true checkedBatch1305.2.1

theorem checked1307 : fastSearch 0 9 [0, 2, 7, 4, 5, 1, 3, 6] = out1307 :=
  of_decide_eq_true checkedBatch1305.2.2.1

theorem checked1308 : fastSearch 0 9 [7, 4, 2, 0, 5, 1, 3, 6] = out1308 :=
  of_decide_eq_true checkedBatch1305.2.2.2.1

theorem checked1309 : fastSearch 0 9 [0, 4, 2, 7, 1, 5, 6, 3] = out1309 :=
  of_decide_eq_true checkedBatch1305.2.2.2.2

def out1310 : List Schedule := []

def out1311 : List Schedule := []

def out1312 : List Schedule := []

def out1313 : List Schedule := []

def out1314 : List Schedule := []

private theorem checkedBatch1310 :
    (decide (fastSearch 0 9 [0, 2, 7, 4, 1, 5, 6, 3] = out1310) = true) ∧
    (decide (fastSearch 0 9 [7, 4, 2, 0, 1, 5, 6, 3] = out1311) = true) ∧
    (decide (fastSearch 0 9 [0, 2, 4, 7, 5, 1, 6, 3] = out1312) = true) ∧
    (decide (fastSearch 0 9 [4, 2, 0, 7, 5, 1, 6, 3] = out1313) = true) ∧
    (decide (fastSearch 0 9 [2, 0, 7, 4, 5, 1, 6, 3] = out1314) = true) := by decide +kernel

theorem checked1310 : fastSearch 0 9 [0, 2, 7, 4, 1, 5, 6, 3] = out1310 :=
  of_decide_eq_true checkedBatch1310.1

theorem checked1311 : fastSearch 0 9 [7, 4, 2, 0, 1, 5, 6, 3] = out1311 :=
  of_decide_eq_true checkedBatch1310.2.1

theorem checked1312 : fastSearch 0 9 [0, 2, 4, 7, 5, 1, 6, 3] = out1312 :=
  of_decide_eq_true checkedBatch1310.2.2.1

theorem checked1313 : fastSearch 0 9 [4, 2, 0, 7, 5, 1, 6, 3] = out1313 :=
  of_decide_eq_true checkedBatch1310.2.2.2.1

theorem checked1314 : fastSearch 0 9 [2, 0, 7, 4, 5, 1, 6, 3] = out1314 :=
  of_decide_eq_true checkedBatch1310.2.2.2.2

def out1315 : List Schedule := []

def out1316 : List Schedule := []

def out1318 : List Schedule := []

def out1319 : List Schedule := []

private theorem checkedBatch1315 :
    (decide (fastSearch 0 9 [0, 7, 4, 2, 5, 1, 6, 3] = out1315) = true) ∧
    (decide (fastSearch 0 9 [7, 4, 2, 0, 5, 1, 6, 3] = out1316) = true) ∧
    (decide (fastNext 0 [0, 2, 4, 7, 1, 5, 3, 6] = [[[0], [2, 4, 7], [1], [5], [3], [6]],
      [[0], [2, 4], [7], [1, 5], [3], [6]],
      [[0], [2], [4, 7], [1, 5], [3], [6]],
      [[0, 2, 4, 7], [1, 5], [3], [6]],
      [[0], [2, 4], [7], [1], [5], [3, 6]],
      [[0], [2], [4, 7], [1], [5], [3, 6]],
      [[0, 2, 4, 7], [1], [5], [3, 6]],
      [[0], [2], [4], [7], [1, 5], [3, 6]],
      [[0, 2, 4], [7], [1, 5], [3, 6]],
      [[0, 2], [4, 7], [1, 5], [3, 6]],
      [[0], [2, 4, 7], [1, 5], [3, 6]],
      [[0, 2, 4, 7], [1, 5], [3, 6]]]) = true) ∧
    (decide (fastSearch 0 10 [4, 2, 0, 7, 1, 5, 3, 6] = out1318) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 2, 1, 7, 3, 6, 5] = out1319) = true) := by decide +kernel

theorem checked1315 : fastSearch 0 9 [0, 7, 4, 2, 5, 1, 6, 3] = out1315 :=
  of_decide_eq_true checkedBatch1315.1

theorem checked1316 : fastSearch 0 9 [7, 4, 2, 0, 5, 1, 6, 3] = out1316 :=
  of_decide_eq_true checkedBatch1315.2.1

theorem next1317 : fastNext 0 [0, 2, 4, 7, 1, 5, 3, 6] = [[[0], [2, 4, 7], [1], [5], [3], [6]], [[0], [2, 4], [7], [1, 5], [3], [6]], [[0], [2], [4, 7], [1, 5], [3], [6]], [[0, 2, 4, 7], [1, 5], [3], [6]], [[0], [2, 4], [7], [1], [5], [3, 6]], [[0], [2], [4, 7], [1], [5], [3, 6]], [[0, 2, 4, 7], [1], [5], [3, 6]], [[0], [2], [4], [7], [1, 5], [3, 6]], [[0, 2, 4], [7], [1, 5], [3, 6]], [[0, 2], [4, 7], [1, 5], [3, 6]], [[0], [2, 4, 7], [1, 5], [3, 6]], [[0, 2, 4, 7], [1, 5], [3, 6]]] :=
  of_decide_eq_true checkedBatch1315.2.2.1

theorem checked1318 : fastSearch 0 10 [4, 2, 0, 7, 1, 5, 3, 6] = out1318 :=
  of_decide_eq_true checkedBatch1315.2.2.2.1

theorem checked1319 : fastSearch 0 10 [0, 4, 2, 1, 7, 3, 6, 5] = out1319 :=
  of_decide_eq_true checkedBatch1315.2.2.2.2

end MarkedDeterminantCoverage0
