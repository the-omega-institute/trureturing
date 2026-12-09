/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/Paths/Part02
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/Paths/Part02.checked255
   digest: Combine exact sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.Paths.Part01

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0

attribute [local irreducible] fastSearch

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out255 : List Schedule := [] ++ (out248.map ([[0, 3], [2, 5], [7], [4], [1], [6]] :: ·) ++
  out249.map ([[0, 3], [2], [5, 7], [4], [1], [6]] :: ·) ++
  out250.map ([[0], [3], [2, 5, 7], [4], [1], [6]] :: ·) ++
  out251.map ([[0, 3], [2], [5], [7], [4], [1, 6]] :: ·) ++
  out252.map ([[0], [3], [2, 5], [7], [4], [1, 6]] :: ·) ++
  out253.map ([[0], [3], [2], [5, 7], [4], [1, 6]] :: ·) ++
  out254.map ([[0, 3], [2, 5, 7], [4], [1, 6]] :: ·) ++ [])

theorem checked255 : fastSearch 4 11 [0, 3, 2, 5, 7, 4, 1, 6] = out255 := by
  rewrite [fastSearch_step, next255]
  have terminal : [0, 3, 2, 5, 7, 4, 1, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [2, 5], [7], [4], [1], [6]] = [3, 0, 5, 2, 7, 4, 1, 6] := rfl
  have step1 : afterEvent [[0, 3], [2], [5, 7], [4], [1], [6]] = [3, 0, 2, 7, 5, 4, 1, 6] := rfl
  have step2 : afterEvent [[0], [3], [2, 5, 7], [4], [1], [6]] = [0, 3, 7, 5, 2, 4, 1, 6] := rfl
  have step3 : afterEvent [[0, 3], [2], [5], [7], [4], [1, 6]] = [3, 0, 2, 5, 7, 4, 6, 1] := rfl
  have step4 : afterEvent [[0], [3], [2, 5], [7], [4], [1, 6]] = [0, 3, 5, 2, 7, 4, 6, 1] := rfl
  have step5 : afterEvent [[0], [3], [2], [5, 7], [4], [1, 6]] = [0, 3, 2, 7, 5, 4, 6, 1] := rfl
  have step6 : afterEvent [[0, 3], [2, 5, 7], [4], [1, 6]] = [3, 0, 7, 5, 2, 4, 6, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked248, checked249, checked250, checked251, checked252, checked253, checked254, out255, List.append_assoc]

def out257 : List Schedule := [] ++ (out241.map ([[0, 3], [2, 5], [1], [4], [7], [6]] :: ·) ++
  out255.map ([[0], [3], [2], [5], [1, 4, 7], [6]] :: ·) ++
  out256.map ([[0, 3], [2, 5], [1, 4, 7], [6]] :: ·) ++ [])

theorem checked257 : fastSearch 4 12 [0, 3, 2, 5, 1, 4, 7, 6] = out257 := by
  rewrite [fastSearch_step, next257]
  have terminal : [0, 3, 2, 5, 1, 4, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [2, 5], [1], [4], [7], [6]] = [3, 0, 5, 2, 1, 4, 7, 6] := rfl
  have step1 : afterEvent [[0], [3], [2], [5], [1, 4, 7], [6]] = [0, 3, 2, 5, 7, 4, 1, 6] := rfl
  have step2 : afterEvent [[0, 3], [2, 5], [1, 4, 7], [6]] = [3, 0, 5, 2, 7, 4, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked241, checked255, checked256, out257, List.append_assoc]

def out260 : List Schedule := [] ++ (out242.map ([[3], [0, 2, 5], [1], [7], [6], [4]] :: ·) ++
  out258.map ([[3], [0, 2], [5], [1, 7], [6], [4]] :: ·) ++
  out259.map ([[3], [0], [2, 5], [1, 7], [6], [4]] :: ·) ++ [])

theorem checked260 : fastSearch 4 12 [3, 0, 2, 5, 1, 7, 6, 4] = out260 := by
  rewrite [fastSearch_step, next260]
  have terminal : [3, 0, 2, 5, 1, 7, 6, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [0, 2, 5], [1], [7], [6], [4]] = [3, 5, 2, 0, 1, 7, 6, 4] := rfl
  have step1 : afterEvent [[3], [0, 2], [5], [1, 7], [6], [4]] = [3, 2, 0, 5, 7, 1, 6, 4] := rfl
  have step2 : afterEvent [[3], [0], [2, 5], [1, 7], [6], [4]] = [3, 0, 5, 2, 7, 1, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked242, checked258, checked259, out260, List.append_assoc]

def out261 : List Schedule := [] ++ (out246.map ([[0, 3], [2], [1, 5], [4], [6], [7]] :: ·) ++
  out247.map ([[0, 3], [2], [1], [5], [4], [6, 7]] :: ·) ++
  out257.map ([[0], [3], [2], [1, 5], [4], [6, 7]] :: ·) ++
  out260.map ([[0, 3], [2], [1, 5], [4, 6, 7]] :: ·) ++ [])

theorem checked261 : fastSearch 4 13 [0, 3, 2, 1, 5, 4, 6, 7] = out261 := by
  rewrite [fastSearch_step, next261]
  have terminal : [0, 3, 2, 1, 5, 4, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [2], [1, 5], [4], [6], [7]] = [3, 0, 2, 5, 1, 4, 6, 7] := rfl
  have step1 : afterEvent [[0, 3], [2], [1], [5], [4], [6, 7]] = [3, 0, 2, 1, 5, 4, 7, 6] := rfl
  have step2 : afterEvent [[0], [3], [2], [1, 5], [4], [6, 7]] = [0, 3, 2, 5, 1, 4, 7, 6] := rfl
  have step3 : afterEvent [[0, 3], [2], [1, 5], [4, 6, 7]] = [3, 0, 2, 5, 1, 7, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked246, checked247, checked257, checked260, out261, List.append_assoc]

def out273 : List Schedule := [] ++ (out263.map ([[1, 5], [0, 2], [4], [6], [3], [7]] :: ·) ++
  out264.map ([[1], [5], [0], [2, 4, 6], [3], [7]] :: ·) ++
  out265.map ([[1, 5], [0, 2, 4, 6], [3], [7]] :: ·) ++
  out266.map ([[1, 5], [0], [2], [4], [6], [3, 7]] :: ·) ++
  out267.map ([[1], [5], [0, 2], [4], [6], [3, 7]] :: ·) ++
  out268.map ([[1, 5], [0, 2, 4], [6], [3, 7]] :: ·) ++
  out269.map ([[1, 5], [0, 2], [4, 6], [3, 7]] :: ·) ++
  out270.map ([[1, 5], [0], [2, 4, 6], [3, 7]] :: ·) ++
  out271.map ([[1], [5], [0, 2, 4, 6], [3, 7]] :: ·) ++
  out272.map ([[1, 5], [0, 2, 4, 6], [3, 7]] :: ·) ++ [])

theorem checked273 : fastSearch 4 11 [1, 5, 0, 2, 4, 6, 3, 7] = out273 := by
  rewrite [fastSearch_step, next273]
  have terminal : [1, 5, 0, 2, 4, 6, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 5], [0, 2], [4], [6], [3], [7]] = [5, 1, 2, 0, 4, 6, 3, 7] := rfl
  have step1 : afterEvent [[1], [5], [0], [2, 4, 6], [3], [7]] = [1, 5, 0, 6, 4, 2, 3, 7] := rfl
  have step2 : afterEvent [[1, 5], [0, 2, 4, 6], [3], [7]] = [5, 1, 6, 4, 2, 0, 3, 7] := rfl
  have step3 : afterEvent [[1, 5], [0], [2], [4], [6], [3, 7]] = [5, 1, 0, 2, 4, 6, 7, 3] := rfl
  have step4 : afterEvent [[1], [5], [0, 2], [4], [6], [3, 7]] = [1, 5, 2, 0, 4, 6, 7, 3] := rfl
  have step5 : afterEvent [[1, 5], [0, 2, 4], [6], [3, 7]] = [5, 1, 4, 2, 0, 6, 7, 3] := rfl
  have step6 : afterEvent [[1, 5], [0, 2], [4, 6], [3, 7]] = [5, 1, 2, 0, 6, 4, 7, 3] := rfl
  have step7 : afterEvent [[1, 5], [0], [2, 4, 6], [3, 7]] = [5, 1, 0, 6, 4, 2, 7, 3] := rfl
  have step8 : afterEvent [[1], [5], [0, 2, 4, 6], [3, 7]] = [1, 5, 6, 4, 2, 0, 7, 3] := rfl
  have step9 : afterEvent [[1, 5], [0, 2, 4, 6], [3, 7]] = [5, 1, 6, 4, 2, 0, 7, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked263, checked264, checked265, checked266, checked267, checked268, checked269, checked270, checked271, checked272, out273, List.append_assoc]

def out278 : List Schedule := [] ++ (out274.map ([[1, 5], [0, 2], [4], [3], [7], [6]] :: ·) ++
  out275.map ([[1, 5], [0], [2], [4], [3, 7], [6]] :: ·) ++
  out276.map ([[1], [5], [0, 2], [4], [3, 7], [6]] :: ·) ++
  out277.map ([[1, 5], [0, 2, 4], [3, 7], [6]] :: ·) ++ [])

theorem checked278 : fastSearch 4 11 [1, 5, 0, 2, 4, 3, 7, 6] = out278 := by
  rewrite [fastSearch_step, next278]
  have terminal : [1, 5, 0, 2, 4, 3, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 5], [0, 2], [4], [3], [7], [6]] = [5, 1, 2, 0, 4, 3, 7, 6] := rfl
  have step1 : afterEvent [[1, 5], [0], [2], [4], [3, 7], [6]] = [5, 1, 0, 2, 4, 7, 3, 6] := rfl
  have step2 : afterEvent [[1], [5], [0, 2], [4], [3, 7], [6]] = [1, 5, 2, 0, 4, 7, 3, 6] := rfl
  have step3 : afterEvent [[1, 5], [0, 2, 4], [3, 7], [6]] = [5, 1, 4, 2, 0, 7, 3, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked274, checked275, checked276, checked277, out278, List.append_assoc]

def out281 : List Schedule := [] ++ (out273.map ([[1], [0, 5], [2], [4], [3, 6], [7]] :: ·) ++
  out278.map ([[1], [0, 5], [2], [4], [3], [6, 7]] :: ·) ++
  out279.map ([[1], [0], [5], [2], [4], [3, 6, 7]] :: ·) ++
  out280.map ([[1], [0], [5], [2, 4], [3, 6, 7]] :: ·) ++ [])

theorem checked281 : fastSearch 4 12 [1, 0, 5, 2, 4, 3, 6, 7] = out281 := by
  rewrite [fastSearch_step, next281]
  have terminal : [1, 0, 5, 2, 4, 3, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 5], [2], [4], [3, 6], [7]] = [1, 5, 0, 2, 4, 6, 3, 7] := rfl
  have step1 : afterEvent [[1], [0, 5], [2], [4], [3], [6, 7]] = [1, 5, 0, 2, 4, 3, 7, 6] := rfl
  have step2 : afterEvent [[1], [0], [5], [2], [4], [3, 6, 7]] = [1, 0, 5, 2, 4, 7, 6, 3] := rfl
  have step3 : afterEvent [[1], [0], [5], [2, 4], [3, 6, 7]] = [1, 0, 5, 4, 2, 7, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked273, checked278, checked279, checked280, out281, List.append_assoc]

def out285 : List Schedule := [] ++ (out282.map ([[5], [0], [2], [1, 4, 6], [3], [7]] :: ·) ++
  out283.map ([[5], [0, 2], [1], [4], [6], [3, 7]] :: ·) ++
  out284.map ([[5], [0, 2], [1, 4, 6], [3, 7]] :: ·) ++ [])

theorem checked285 : fastSearch 4 11 [5, 0, 2, 1, 4, 6, 3, 7] = out285 := by
  rewrite [fastSearch_step, next285]
  have terminal : [5, 0, 2, 1, 4, 6, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[5], [0], [2], [1, 4, 6], [3], [7]] = [5, 0, 2, 6, 4, 1, 3, 7] := rfl
  have step1 : afterEvent [[5], [0, 2], [1], [4], [6], [3, 7]] = [5, 2, 0, 1, 4, 6, 7, 3] := rfl
  have step2 : afterEvent [[5], [0, 2], [1, 4, 6], [3, 7]] = [5, 2, 0, 6, 4, 1, 7, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked282, checked283, checked284, out285, List.append_assoc]

def out289 : List Schedule := [] ++ (out285.map ([[0, 5], [2], [1], [4], [3, 6], [7]] :: ·) ++
  out286.map ([[0, 5], [2], [1], [4], [3], [6, 7]] :: ·) ++
  out287.map ([[0], [5], [2], [1], [4], [3, 6, 7]] :: ·) ++
  out288.map ([[0], [5], [2], [1, 4], [3, 6, 7]] :: ·) ++ [])

theorem checked289 : fastSearch 4 12 [0, 5, 2, 1, 4, 3, 6, 7] = out289 := by
  rewrite [fastSearch_step, next289]
  have terminal : [0, 5, 2, 1, 4, 3, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 5], [2], [1], [4], [3, 6], [7]] = [5, 0, 2, 1, 4, 6, 3, 7] := rfl
  have step1 : afterEvent [[0, 5], [2], [1], [4], [3], [6, 7]] = [5, 0, 2, 1, 4, 3, 7, 6] := rfl
  have step2 : afterEvent [[0], [5], [2], [1], [4], [3, 6, 7]] = [0, 5, 2, 1, 4, 7, 6, 3] := rfl
  have step3 : afterEvent [[0], [5], [2], [1, 4], [3, 6, 7]] = [0, 5, 2, 4, 1, 7, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked285, checked286, checked287, checked288, out289, List.append_assoc]

def out293 : List Schedule := [] ++ (out290.map ([[1], [5], [2], [0, 4, 6], [3], [7]] :: ·) ++
  out291.map ([[1, 5], [2], [0], [4], [6], [3, 7]] :: ·) ++
  out292.map ([[1, 5], [2], [0, 4, 6], [3, 7]] :: ·) ++ [])

theorem checked293 : fastSearch 4 11 [1, 5, 2, 0, 4, 6, 3, 7] = out293 := by
  rewrite [fastSearch_step, next293]
  have terminal : [1, 5, 2, 0, 4, 6, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [5], [2], [0, 4, 6], [3], [7]] = [1, 5, 2, 6, 4, 0, 3, 7] := rfl
  have step1 : afterEvent [[1, 5], [2], [0], [4], [6], [3, 7]] = [5, 1, 2, 0, 4, 6, 7, 3] := rfl
  have step2 : afterEvent [[1, 5], [2], [0, 4, 6], [3, 7]] = [5, 1, 2, 6, 4, 0, 7, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked290, checked291, checked292, out293, List.append_assoc]

def out299 : List Schedule := [] ++ (out295.map ([[1, 2], [0, 5], [4], [6], [7], [3]] :: ·) ++
  out296.map ([[1, 2], [0], [5], [4], [6, 7], [3]] :: ·) ++
  out297.map ([[1], [2], [0, 5], [4], [6, 7], [3]] :: ·) ++
  out298.map ([[1, 2], [0, 5], [4, 6, 7], [3]] :: ·) ++ [])

theorem checked299 : fastSearch 4 11 [1, 2, 0, 5, 4, 6, 7, 3] = out299 := by
  rewrite [fastSearch_step, next299]
  have terminal : [1, 2, 0, 5, 4, 6, 7, 3] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2], [0, 5], [4], [6], [7], [3]] = [2, 1, 5, 0, 4, 6, 7, 3] := rfl
  have step1 : afterEvent [[1, 2], [0], [5], [4], [6, 7], [3]] = [2, 1, 0, 5, 4, 7, 6, 3] := rfl
  have step2 : afterEvent [[1], [2], [0, 5], [4], [6, 7], [3]] = [1, 2, 5, 0, 4, 7, 6, 3] := rfl
  have step3 : afterEvent [[1, 2], [0, 5], [4, 6, 7], [3]] = [2, 1, 5, 0, 7, 6, 4, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked295, checked296, checked297, checked298, out299, List.append_assoc]

def out303 : List Schedule := [] ++ (out300.map ([[1], [0], [5], [2, 4, 6], [7], [3]] :: ·) ++
  out301.map ([[1], [0, 5], [2], [4], [6, 7], [3]] :: ·) ++
  out302.map ([[1], [0, 5], [2, 4, 6, 7], [3]] :: ·) ++ [])

theorem checked303 : fastSearch 4 11 [1, 0, 5, 2, 4, 6, 7, 3] = out303 := by
  rewrite [fastSearch_step, next303]
  have terminal : [1, 0, 5, 2, 4, 6, 7, 3] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0], [5], [2, 4, 6], [7], [3]] = [1, 0, 5, 6, 4, 2, 7, 3] := rfl
  have step1 : afterEvent [[1], [0, 5], [2], [4], [6, 7], [3]] = [1, 5, 0, 2, 4, 7, 6, 3] := rfl
  have step2 : afterEvent [[1], [0, 5], [2, 4, 6, 7], [3]] = [1, 5, 0, 7, 6, 4, 2, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked300, checked301, checked302, out303, List.append_assoc]

def out304 : List Schedule := [] ++ (out293.map ([[1], [0, 2, 5], [4], [6], [3], [7]] :: ·) ++
  out294.map ([[1], [0, 2, 5], [4, 6], [3], [7]] :: ·) ++
  out299.map ([[1], [0, 2], [5], [4], [6], [3, 7]] :: ·) ++
  out303.map ([[1], [0], [2, 5], [4], [6], [3, 7]] :: ·) ++ [])

theorem checked304 : fastSearch 4 12 [1, 0, 2, 5, 4, 6, 3, 7] = out304 := by
  rewrite [fastSearch_step, next304]
  have terminal : [1, 0, 2, 5, 4, 6, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 5], [4], [6], [3], [7]] = [1, 5, 2, 0, 4, 6, 3, 7] := rfl
  have step1 : afterEvent [[1], [0, 2, 5], [4, 6], [3], [7]] = [1, 5, 2, 0, 6, 4, 3, 7] := rfl
  have step2 : afterEvent [[1], [0, 2], [5], [4], [6], [3, 7]] = [1, 2, 0, 5, 4, 6, 7, 3] := rfl
  have step3 : afterEvent [[1], [0], [2, 5], [4], [6], [3, 7]] = [1, 0, 5, 2, 4, 6, 7, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked293, checked294, checked299, checked303, out304, List.append_assoc]

def out312 : List Schedule := [] ++ (out305.map ([[2], [0, 5, 6], [4], [1], [3], [7]] :: ·) ++
  out306.map ([[2], [0, 5], [6], [4], [1, 3], [7]] :: ·) ++
  out307.map ([[2], [0], [5, 6], [4], [1, 3], [7]] :: ·) ++
  out308.map ([[2], [0, 5], [6], [4], [1], [3, 7]] :: ·) ++
  out309.map ([[2], [0], [5, 6], [4], [1], [3, 7]] :: ·) ++
  out310.map ([[2], [0], [5], [6], [4], [1, 3, 7]] :: ·) ++
  out311.map ([[2], [0, 5, 6], [4], [1, 3, 7]] :: ·) ++ [])

theorem checked312 : fastSearch 4 10 [2, 0, 5, 6, 4, 1, 3, 7] = out312 := by
  rewrite [fastSearch_step, next312]
  have terminal : [2, 0, 5, 6, 4, 1, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 5, 6], [4], [1], [3], [7]] = [2, 6, 5, 0, 4, 1, 3, 7] := rfl
  have step1 : afterEvent [[2], [0, 5], [6], [4], [1, 3], [7]] = [2, 5, 0, 6, 4, 3, 1, 7] := rfl
  have step2 : afterEvent [[2], [0], [5, 6], [4], [1, 3], [7]] = [2, 0, 6, 5, 4, 3, 1, 7] := rfl
  have step3 : afterEvent [[2], [0, 5], [6], [4], [1], [3, 7]] = [2, 5, 0, 6, 4, 1, 7, 3] := rfl
  have step4 : afterEvent [[2], [0], [5, 6], [4], [1], [3, 7]] = [2, 0, 6, 5, 4, 1, 7, 3] := rfl
  have step5 : afterEvent [[2], [0], [5], [6], [4], [1, 3, 7]] = [2, 0, 5, 6, 4, 7, 3, 1] := rfl
  have step6 : afterEvent [[2], [0, 5, 6], [4], [1, 3, 7]] = [2, 6, 5, 0, 4, 7, 3, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked305, checked306, checked307, checked308, checked309, checked310, checked311, out312, List.append_assoc]

def out322 : List Schedule := [] ++ (out313.map ([[2, 5], [0, 1], [4], [6], [7], [3]] :: ·) ++
  out308.map ([[2], [5], [0], [1, 4, 6], [7], [3]] :: ·) ++
  out314.map ([[2, 5], [0, 1, 4, 6], [7], [3]] :: ·) ++
  out315.map ([[2, 5], [0], [1], [4], [6, 7], [3]] :: ·) ++
  out316.map ([[2], [5], [0, 1], [4], [6, 7], [3]] :: ·) ++
  out317.map ([[2, 5], [0, 1, 4], [6, 7], [3]] :: ·) ++
  out318.map ([[2, 5], [0, 1], [4, 6, 7], [3]] :: ·) ++
  out319.map ([[2, 5], [0], [1, 4, 6, 7], [3]] :: ·) ++
  out320.map ([[2], [5], [0, 1, 4, 6, 7], [3]] :: ·) ++
  out321.map ([[2, 5], [0, 1, 4, 6, 7], [3]] :: ·) ++ [])

theorem checked322 : fastSearch 4 10 [2, 5, 0, 1, 4, 6, 7, 3] = out322 := by
  rewrite [fastSearch_step, next322]
  have terminal : [2, 5, 0, 1, 4, 6, 7, 3] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2, 5], [0, 1], [4], [6], [7], [3]] = [5, 2, 1, 0, 4, 6, 7, 3] := rfl
  have step1 : afterEvent [[2], [5], [0], [1, 4, 6], [7], [3]] = [2, 5, 0, 6, 4, 1, 7, 3] := rfl
  have step2 : afterEvent [[2, 5], [0, 1, 4, 6], [7], [3]] = [5, 2, 6, 4, 1, 0, 7, 3] := rfl
  have step3 : afterEvent [[2, 5], [0], [1], [4], [6, 7], [3]] = [5, 2, 0, 1, 4, 7, 6, 3] := rfl
  have step4 : afterEvent [[2], [5], [0, 1], [4], [6, 7], [3]] = [2, 5, 1, 0, 4, 7, 6, 3] := rfl
  have step5 : afterEvent [[2, 5], [0, 1, 4], [6, 7], [3]] = [5, 2, 4, 1, 0, 7, 6, 3] := rfl
  have step6 : afterEvent [[2, 5], [0, 1], [4, 6, 7], [3]] = [5, 2, 1, 0, 7, 6, 4, 3] := rfl
  have step7 : afterEvent [[2, 5], [0], [1, 4, 6, 7], [3]] = [5, 2, 0, 7, 6, 4, 1, 3] := rfl
  have step8 : afterEvent [[2], [5], [0, 1, 4, 6, 7], [3]] = [2, 5, 7, 6, 4, 1, 0, 3] := rfl
  have step9 : afterEvent [[2, 5], [0, 1, 4, 6, 7], [3]] = [5, 2, 7, 6, 4, 1, 0, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked313, checked308, checked314, checked315, checked316, checked317, checked318, checked319, checked320, checked321, out322, List.append_assoc]

def out324 : List Schedule := [] ++ (out312.map ([[2], [0], [5], [1, 4, 6], [3], [7]] :: ·) ++
  out322.map ([[2], [0, 5], [1], [4], [6], [3, 7]] :: ·) ++
  out323.map ([[2], [0, 5], [1, 4, 6], [3, 7]] :: ·) ++ [])

theorem checked324 : fastSearch 4 11 [2, 0, 5, 1, 4, 6, 3, 7] = out324 := by
  rewrite [fastSearch_step, next324]
  have terminal : [2, 0, 5, 1, 4, 6, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0], [5], [1, 4, 6], [3], [7]] = [2, 0, 5, 6, 4, 1, 3, 7] := rfl
  have step1 : afterEvent [[2], [0, 5], [1], [4], [6], [3, 7]] = [2, 5, 0, 1, 4, 6, 7, 3] := rfl
  have step2 : afterEvent [[2], [0, 5], [1, 4, 6], [3, 7]] = [2, 5, 0, 6, 4, 1, 7, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked312, checked322, checked323, out324, List.append_assoc]

def out335 : List Schedule := [] ++ (out283.map ([[0, 2, 5], [1], [4], [6], [7], [3]] :: ·) ++
  out326.map ([[0, 2, 5], [1, 4], [6], [7], [3]] :: ·) ++
  out327.map ([[0, 2, 5], [1], [4, 6], [7], [3]] :: ·) ++
  out328.map ([[0], [2], [5], [1, 4, 6], [7], [3]] :: ·) ++
  out284.map ([[0, 2, 5], [1, 4, 6], [7], [3]] :: ·) ++
  out329.map ([[0, 2], [5], [1], [4], [6, 7], [3]] :: ·) ++
  out330.map ([[0], [2, 5], [1], [4], [6, 7], [3]] :: ·) ++
  out331.map ([[0, 2, 5], [1], [4, 6, 7], [3]] :: ·) ++
  out332.map ([[0, 2], [5], [1, 4, 6, 7], [3]] :: ·) ++
  out333.map ([[0], [2, 5], [1, 4, 6, 7], [3]] :: ·) ++
  out334.map ([[0, 2, 5], [1, 4, 6, 7], [3]] :: ·) ++ [])

theorem checked335 : fastSearch 4 11 [0, 2, 5, 1, 4, 6, 7, 3] = out335 := by
  rewrite [fastSearch_step, next335]
  have terminal : [0, 2, 5, 1, 4, 6, 7, 3] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 5], [1], [4], [6], [7], [3]] = [5, 2, 0, 1, 4, 6, 7, 3] := rfl
  have step1 : afterEvent [[0, 2, 5], [1, 4], [6], [7], [3]] = [5, 2, 0, 4, 1, 6, 7, 3] := rfl
  have step2 : afterEvent [[0, 2, 5], [1], [4, 6], [7], [3]] = [5, 2, 0, 1, 6, 4, 7, 3] := rfl
  have step3 : afterEvent [[0], [2], [5], [1, 4, 6], [7], [3]] = [0, 2, 5, 6, 4, 1, 7, 3] := rfl
  have step4 : afterEvent [[0, 2, 5], [1, 4, 6], [7], [3]] = [5, 2, 0, 6, 4, 1, 7, 3] := rfl
  have step5 : afterEvent [[0, 2], [5], [1], [4], [6, 7], [3]] = [2, 0, 5, 1, 4, 7, 6, 3] := rfl
  have step6 : afterEvent [[0], [2, 5], [1], [4], [6, 7], [3]] = [0, 5, 2, 1, 4, 7, 6, 3] := rfl
  have step7 : afterEvent [[0, 2, 5], [1], [4, 6, 7], [3]] = [5, 2, 0, 1, 7, 6, 4, 3] := rfl
  have step8 : afterEvent [[0, 2], [5], [1, 4, 6, 7], [3]] = [2, 0, 5, 7, 6, 4, 1, 3] := rfl
  have step9 : afterEvent [[0], [2, 5], [1, 4, 6, 7], [3]] = [0, 5, 2, 7, 6, 4, 1, 3] := rfl
  have step10 : afterEvent [[0, 2, 5], [1, 4, 6, 7], [3]] = [5, 2, 0, 7, 6, 4, 1, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked283, checked326, checked327, checked328, checked284, checked329, checked330, checked331, checked332, checked333, checked334, out335, List.append_assoc]

def out337 : List Schedule := [] ++ (out324.map ([[0, 2], [1, 5], [4], [6], [3], [7]] :: ·) ++
  out325.map ([[0, 2], [1], [5], [4], [6], [3, 7]] :: ·) ++
  out335.map ([[0], [2], [1, 5], [4], [6], [3, 7]] :: ·) ++
  out336.map ([[0, 2], [1, 5], [4, 6], [3, 7]] :: ·) ++ [])

theorem checked337 : fastSearch 4 12 [0, 2, 1, 5, 4, 6, 3, 7] = out337 := by
  rewrite [fastSearch_step, next337]
  have terminal : [0, 2, 1, 5, 4, 6, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2], [1, 5], [4], [6], [3], [7]] = [2, 0, 5, 1, 4, 6, 3, 7] := rfl
  have step1 : afterEvent [[0, 2], [1], [5], [4], [6], [3, 7]] = [2, 0, 1, 5, 4, 6, 7, 3] := rfl
  have step2 : afterEvent [[0], [2], [1, 5], [4], [6], [3, 7]] = [0, 2, 5, 1, 4, 6, 7, 3] := rfl
  have step3 : afterEvent [[0, 2], [1, 5], [4, 6], [3, 7]] = [2, 0, 5, 1, 6, 4, 7, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked324, checked325, checked335, checked336, out337, List.append_assoc]

def out349 : List Schedule := [] ++ (out346.map ([[0, 5], [1, 6], [4], [2], [7], [3]] :: ·) ++
  out347.map ([[0, 5], [1], [6], [4], [2, 7], [3]] :: ·) ++
  out348.map ([[0], [5], [1, 6], [4], [2, 7], [3]] :: ·) ++ [])

theorem checked349 : fastSearch 4 10 [0, 5, 1, 6, 4, 2, 7, 3] = out349 := by
  rewrite [fastSearch_step, next349]
  have terminal : [0, 5, 1, 6, 4, 2, 7, 3] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 5], [1, 6], [4], [2], [7], [3]] = [5, 0, 6, 1, 4, 2, 7, 3] := rfl
  have step1 : afterEvent [[0, 5], [1], [6], [4], [2, 7], [3]] = [5, 0, 1, 6, 4, 7, 2, 3] := rfl
  have step2 : afterEvent [[0], [5], [1, 6], [4], [2, 7], [3]] = [0, 5, 6, 1, 4, 7, 2, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked346, checked347, checked348, out349, List.append_assoc]

def out356 : List Schedule := [] ++ (out341.map ([[0, 1, 5], [6], [4], [2], [3], [7]] :: ·) ++
  out342.map ([[0, 1], [5, 6], [4], [2], [3], [7]] :: ·) ++
  out343.map ([[0], [1, 5, 6], [4], [2], [3], [7]] :: ·) ++
  out51.map ([[0, 1], [5], [6], [4], [2, 3], [7]] :: ·) ++
  out344.map ([[0], [1, 5], [6], [4], [2, 3], [7]] :: ·) ++
  out345.map ([[0], [1], [5, 6], [4], [2, 3], [7]] :: ·) ++
  out300.map ([[0, 1], [5], [6], [4], [2], [3, 7]] :: ·) ++
  out349.map ([[0], [1, 5], [6], [4], [2], [3, 7]] :: ·) ++
  out350.map ([[0], [1], [5, 6], [4], [2], [3, 7]] :: ·) ++
  out351.map ([[0], [1], [5], [6], [4], [2, 3, 7]] :: ·) ++
  out352.map ([[0, 1, 5], [6], [4], [2, 3, 7]] :: ·) ++
  out353.map ([[0, 1], [5, 6], [4], [2, 3, 7]] :: ·) ++
  out354.map ([[0], [1, 5, 6], [4], [2, 3, 7]] :: ·) ++
  out355.map ([[0, 1, 5, 6], [4], [2, 3, 7]] :: ·) ++ [])

theorem checked356 : fastSearch 4 11 [0, 1, 5, 6, 4, 2, 3, 7] = out356 := by
  rewrite [fastSearch_step, next356]
  have terminal : [0, 1, 5, 6, 4, 2, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 5], [6], [4], [2], [3], [7]] = [5, 1, 0, 6, 4, 2, 3, 7] := rfl
  have step1 : afterEvent [[0, 1], [5, 6], [4], [2], [3], [7]] = [1, 0, 6, 5, 4, 2, 3, 7] := rfl
  have step2 : afterEvent [[0], [1, 5, 6], [4], [2], [3], [7]] = [0, 6, 5, 1, 4, 2, 3, 7] := rfl
  have step3 : afterEvent [[0, 1], [5], [6], [4], [2, 3], [7]] = [1, 0, 5, 6, 4, 3, 2, 7] := rfl
  have step4 : afterEvent [[0], [1, 5], [6], [4], [2, 3], [7]] = [0, 5, 1, 6, 4, 3, 2, 7] := rfl
  have step5 : afterEvent [[0], [1], [5, 6], [4], [2, 3], [7]] = [0, 1, 6, 5, 4, 3, 2, 7] := rfl
  have step6 : afterEvent [[0, 1], [5], [6], [4], [2], [3, 7]] = [1, 0, 5, 6, 4, 2, 7, 3] := rfl
  have step7 : afterEvent [[0], [1, 5], [6], [4], [2], [3, 7]] = [0, 5, 1, 6, 4, 2, 7, 3] := rfl
  have step8 : afterEvent [[0], [1], [5, 6], [4], [2], [3, 7]] = [0, 1, 6, 5, 4, 2, 7, 3] := rfl
  have step9 : afterEvent [[0], [1], [5], [6], [4], [2, 3, 7]] = [0, 1, 5, 6, 4, 7, 3, 2] := rfl
  have step10 : afterEvent [[0, 1, 5], [6], [4], [2, 3, 7]] = [5, 1, 0, 6, 4, 7, 3, 2] := rfl
  have step11 : afterEvent [[0, 1], [5, 6], [4], [2, 3, 7]] = [1, 0, 6, 5, 4, 7, 3, 2] := rfl
  have step12 : afterEvent [[0], [1, 5, 6], [4], [2, 3, 7]] = [0, 6, 5, 1, 4, 7, 3, 2] := rfl
  have step13 : afterEvent [[0, 1, 5, 6], [4], [2, 3, 7]] = [6, 5, 1, 0, 4, 7, 3, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]
  simp only [checked341, checked342, checked343, checked51, checked344, checked345, checked300, checked349, checked350, checked351, checked352, checked353, checked354, checked355, out356, List.append_assoc]

def out366 : List Schedule := [] ++ (out358.map ([[0, 5], [1, 2], [4], [6], [7], [3]] :: ·) ++
  out349.map ([[0], [5], [1], [2, 4, 6], [7], [3]] :: ·) ++
  out359.map ([[0, 5], [1, 2, 4, 6], [7], [3]] :: ·) ++
  out360.map ([[0, 5], [1], [2], [4], [6, 7], [3]] :: ·) ++
  out330.map ([[0], [5], [1, 2], [4], [6, 7], [3]] :: ·) ++
  out361.map ([[0, 5], [1, 2, 4], [6, 7], [3]] :: ·) ++
  out362.map ([[0, 5], [1, 2], [4, 6, 7], [3]] :: ·) ++
  out363.map ([[0, 5], [1], [2, 4, 6, 7], [3]] :: ·) ++
  out364.map ([[0], [5], [1, 2, 4, 6, 7], [3]] :: ·) ++
  out365.map ([[0, 5], [1, 2, 4, 6, 7], [3]] :: ·) ++ [])

theorem checked366 : fastSearch 4 11 [0, 5, 1, 2, 4, 6, 7, 3] = out366 := by
  rewrite [fastSearch_step, next366]
  have terminal : [0, 5, 1, 2, 4, 6, 7, 3] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 5], [1, 2], [4], [6], [7], [3]] = [5, 0, 2, 1, 4, 6, 7, 3] := rfl
  have step1 : afterEvent [[0], [5], [1], [2, 4, 6], [7], [3]] = [0, 5, 1, 6, 4, 2, 7, 3] := rfl
  have step2 : afterEvent [[0, 5], [1, 2, 4, 6], [7], [3]] = [5, 0, 6, 4, 2, 1, 7, 3] := rfl
  have step3 : afterEvent [[0, 5], [1], [2], [4], [6, 7], [3]] = [5, 0, 1, 2, 4, 7, 6, 3] := rfl
  have step4 : afterEvent [[0], [5], [1, 2], [4], [6, 7], [3]] = [0, 5, 2, 1, 4, 7, 6, 3] := rfl
  have step5 : afterEvent [[0, 5], [1, 2, 4], [6, 7], [3]] = [5, 0, 4, 2, 1, 7, 6, 3] := rfl
  have step6 : afterEvent [[0, 5], [1, 2], [4, 6, 7], [3]] = [5, 0, 2, 1, 7, 6, 4, 3] := rfl
  have step7 : afterEvent [[0, 5], [1], [2, 4, 6, 7], [3]] = [5, 0, 1, 7, 6, 4, 2, 3] := rfl
  have step8 : afterEvent [[0], [5], [1, 2, 4, 6, 7], [3]] = [0, 5, 7, 6, 4, 2, 1, 3] := rfl
  have step9 : afterEvent [[0, 5], [1, 2, 4, 6, 7], [3]] = [5, 0, 7, 6, 4, 2, 1, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked358, checked349, checked359, checked360, checked330, checked361, checked362, checked363, checked364, checked365, out366, List.append_assoc]

def out371 : List Schedule := [] ++ (out368.map ([[0, 5], [1, 6], [4], [2], [7], [3]] :: ·) ++
  out369.map ([[0, 5], [1], [6], [4], [2, 7], [3]] :: ·) ++
  out370.map ([[0], [5], [1, 6], [4], [2, 7], [3]] :: ·) ++ [])

theorem checked371 : fastSearch 4 11 [0, 5, 1, 6, 4, 2, 7, 3] = out371 := by
  rewrite [fastSearch_step, next371]
  have terminal : [0, 5, 1, 6, 4, 2, 7, 3] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 5], [1, 6], [4], [2], [7], [3]] = [5, 0, 6, 1, 4, 2, 7, 3] := rfl
  have step1 : afterEvent [[0, 5], [1], [6], [4], [2, 7], [3]] = [5, 0, 1, 6, 4, 7, 2, 3] := rfl
  have step2 : afterEvent [[0], [5], [1, 6], [4], [2, 7], [3]] = [0, 5, 6, 1, 4, 7, 2, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked368, checked369, checked370, out371, List.append_assoc]

def out373 : List Schedule := [] ++ (out338.map ([[0, 1, 5], [2], [4], [6], [3], [7]] :: ·) ++
  out339.map ([[0, 1, 5], [2, 4], [6], [3], [7]] :: ·) ++
  out340.map ([[0, 1, 5], [2], [4, 6], [3], [7]] :: ·) ++
  out356.map ([[0], [1], [5], [2, 4, 6], [3], [7]] :: ·) ++
  out357.map ([[0, 1, 5], [2, 4, 6], [3], [7]] :: ·) ++
  out303.map ([[0, 1], [5], [2], [4], [6], [3, 7]] :: ·) ++
  out366.map ([[0], [1, 5], [2], [4], [6], [3, 7]] :: ·) ++
  out367.map ([[0, 1], [5], [2, 4, 6], [3, 7]] :: ·) ++
  out371.map ([[0], [1, 5], [2, 4, 6], [3, 7]] :: ·) ++
  out372.map ([[0, 1, 5], [2, 4, 6], [3, 7]] :: ·) ++ [])

theorem checked373 : fastSearch 4 12 [0, 1, 5, 2, 4, 6, 3, 7] = out373 := by
  rewrite [fastSearch_step, next373]
  have terminal : [0, 1, 5, 2, 4, 6, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 5], [2], [4], [6], [3], [7]] = [5, 1, 0, 2, 4, 6, 3, 7] := rfl
  have step1 : afterEvent [[0, 1, 5], [2, 4], [6], [3], [7]] = [5, 1, 0, 4, 2, 6, 3, 7] := rfl
  have step2 : afterEvent [[0, 1, 5], [2], [4, 6], [3], [7]] = [5, 1, 0, 2, 6, 4, 3, 7] := rfl
  have step3 : afterEvent [[0], [1], [5], [2, 4, 6], [3], [7]] = [0, 1, 5, 6, 4, 2, 3, 7] := rfl
  have step4 : afterEvent [[0, 1, 5], [2, 4, 6], [3], [7]] = [5, 1, 0, 6, 4, 2, 3, 7] := rfl
  have step5 : afterEvent [[0, 1], [5], [2], [4], [6], [3, 7]] = [1, 0, 5, 2, 4, 6, 7, 3] := rfl
  have step6 : afterEvent [[0], [1, 5], [2], [4], [6], [3, 7]] = [0, 5, 1, 2, 4, 6, 7, 3] := rfl
  have step7 : afterEvent [[0, 1], [5], [2, 4, 6], [3, 7]] = [1, 0, 5, 6, 4, 2, 7, 3] := rfl
  have step8 : afterEvent [[0], [1, 5], [2, 4, 6], [3, 7]] = [0, 5, 1, 6, 4, 2, 7, 3] := rfl
  have step9 : afterEvent [[0, 1, 5], [2, 4, 6], [3, 7]] = [5, 1, 0, 6, 4, 2, 7, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked338, checked339, checked340, checked356, checked357, checked303, checked366, checked367, checked371, checked372, out373, List.append_assoc]

def out377 : List Schedule := [] ++ (out375.map ([[1, 2], [0, 5], [4], [7], [3], [6]] :: ·) ++
  out296.map ([[1, 2], [0], [5], [4], [7], [3, 6]] :: ·) ++
  out297.map ([[1], [2], [0, 5], [4], [7], [3, 6]] :: ·) ++
  out376.map ([[1, 2], [0, 5], [4, 7], [3, 6]] :: ·) ++ [])

theorem checked377 : fastSearch 4 11 [1, 2, 0, 5, 4, 7, 3, 6] = out377 := by
  rewrite [fastSearch_step, next377]
  have terminal : [1, 2, 0, 5, 4, 7, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2], [0, 5], [4], [7], [3], [6]] = [2, 1, 5, 0, 4, 7, 3, 6] := rfl
  have step1 : afterEvent [[1, 2], [0], [5], [4], [7], [3, 6]] = [2, 1, 0, 5, 4, 7, 6, 3] := rfl
  have step2 : afterEvent [[1], [2], [0, 5], [4], [7], [3, 6]] = [1, 2, 5, 0, 4, 7, 6, 3] := rfl
  have step3 : afterEvent [[1, 2], [0, 5], [4, 7], [3, 6]] = [2, 1, 5, 0, 7, 4, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked375, checked296, checked297, checked376, out377, List.append_assoc]

def out380 : List Schedule := [] ++ (out378.map ([[1], [0], [5], [2, 4, 7], [3], [6]] :: ·) ++
  out301.map ([[1], [0, 5], [2], [4], [7], [3, 6]] :: ·) ++
  out379.map ([[1], [0, 5], [2, 4, 7], [3, 6]] :: ·) ++ [])

theorem checked380 : fastSearch 4 11 [1, 0, 5, 2, 4, 7, 3, 6] = out380 := by
  rewrite [fastSearch_step, next380]
  have terminal : [1, 0, 5, 2, 4, 7, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0], [5], [2, 4, 7], [3], [6]] = [1, 0, 5, 7, 4, 2, 3, 6] := rfl
  have step1 : afterEvent [[1], [0, 5], [2], [4], [7], [3, 6]] = [1, 5, 0, 2, 4, 7, 6, 3] := rfl
  have step2 : afterEvent [[1], [0, 5], [2, 4, 7], [3, 6]] = [1, 5, 0, 7, 4, 2, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked378, checked301, checked379, out380, List.append_assoc]

def out381 : List Schedule := [] ++ (out374.map ([[1], [0, 2, 5], [4], [3], [7], [6]] :: ·) ++
  out377.map ([[1], [0, 2], [5], [4], [3, 7], [6]] :: ·) ++
  out380.map ([[1], [0], [2, 5], [4], [3, 7], [6]] :: ·) ++ [])

theorem checked381 : fastSearch 4 12 [1, 0, 2, 5, 4, 3, 7, 6] = out381 := by
  rewrite [fastSearch_step, next381]
  have terminal : [1, 0, 2, 5, 4, 3, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 5], [4], [3], [7], [6]] = [1, 5, 2, 0, 4, 3, 7, 6] := rfl
  have step1 : afterEvent [[1], [0, 2], [5], [4], [3, 7], [6]] = [1, 2, 0, 5, 4, 7, 3, 6] := rfl
  have step2 : afterEvent [[1], [0], [2, 5], [4], [3, 7], [6]] = [1, 0, 5, 2, 4, 7, 3, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked374, checked377, checked380, out381, List.append_assoc]

def out389 : List Schedule := [] ++ (out382.map ([[2, 5], [0, 1], [4], [7], [3], [6]] :: ·) ++
  out383.map ([[2], [5], [0], [1, 4, 7], [3], [6]] :: ·) ++
  out384.map ([[2, 5], [0, 1, 4, 7], [3], [6]] :: ·) ++
  out315.map ([[2, 5], [0], [1], [4], [7], [3, 6]] :: ·) ++
  out316.map ([[2], [5], [0, 1], [4], [7], [3, 6]] :: ·) ++
  out317.map ([[2, 5], [0, 1, 4], [7], [3, 6]] :: ·) ++
  out385.map ([[2, 5], [0, 1], [4, 7], [3, 6]] :: ·) ++
  out386.map ([[2, 5], [0], [1, 4, 7], [3, 6]] :: ·) ++
  out387.map ([[2], [5], [0, 1, 4, 7], [3, 6]] :: ·) ++
  out388.map ([[2, 5], [0, 1, 4, 7], [3, 6]] :: ·) ++ [])

theorem checked389 : fastSearch 4 10 [2, 5, 0, 1, 4, 7, 3, 6] = out389 := by
  rewrite [fastSearch_step, next389]
  have terminal : [2, 5, 0, 1, 4, 7, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2, 5], [0, 1], [4], [7], [3], [6]] = [5, 2, 1, 0, 4, 7, 3, 6] := rfl
  have step1 : afterEvent [[2], [5], [0], [1, 4, 7], [3], [6]] = [2, 5, 0, 7, 4, 1, 3, 6] := rfl
  have step2 : afterEvent [[2, 5], [0, 1, 4, 7], [3], [6]] = [5, 2, 7, 4, 1, 0, 3, 6] := rfl
  have step3 : afterEvent [[2, 5], [0], [1], [4], [7], [3, 6]] = [5, 2, 0, 1, 4, 7, 6, 3] := rfl
  have step4 : afterEvent [[2], [5], [0, 1], [4], [7], [3, 6]] = [2, 5, 1, 0, 4, 7, 6, 3] := rfl
  have step5 : afterEvent [[2, 5], [0, 1, 4], [7], [3, 6]] = [5, 2, 4, 1, 0, 7, 6, 3] := rfl
  have step6 : afterEvent [[2, 5], [0, 1], [4, 7], [3, 6]] = [5, 2, 1, 0, 7, 4, 6, 3] := rfl
  have step7 : afterEvent [[2, 5], [0], [1, 4, 7], [3, 6]] = [5, 2, 0, 7, 4, 1, 6, 3] := rfl
  have step8 : afterEvent [[2], [5], [0, 1, 4, 7], [3, 6]] = [2, 5, 7, 4, 1, 0, 6, 3] := rfl
  have step9 : afterEvent [[2, 5], [0, 1, 4, 7], [3, 6]] = [5, 2, 7, 4, 1, 0, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked382, checked383, checked384, checked315, checked316, checked317, checked385, checked386, checked387, checked388, out389, List.append_assoc]

def out390 : List Schedule := [] ++ (out389.map ([[2], [0, 5], [1], [4], [3, 7], [6]] :: ·) ++ [])

theorem checked390 : fastSearch 4 11 [2, 0, 5, 1, 4, 3, 7, 6] = out390 := by
  rewrite [fastSearch_step, next390]
  have terminal : [2, 0, 5, 1, 4, 3, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 5], [1], [4], [3, 7], [6]] = [2, 5, 0, 1, 4, 7, 3, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0]
  simp only [checked389, out390, List.append_assoc]

def out409 : List Schedule := [] ++ (out395.map ([[0, 2, 5], [7], [4], [1], [3], [6]] :: ·) ++
  out396.map ([[0, 2], [5, 7], [4], [1], [3], [6]] :: ·) ++
  out397.map ([[0], [2, 5, 7], [4], [1], [3], [6]] :: ·) ++
  out398.map ([[0, 2], [5], [7], [4], [1, 3], [6]] :: ·) ++
  out399.map ([[0], [2, 5], [7], [4], [1, 3], [6]] :: ·) ++
  out400.map ([[0], [2], [5, 7], [4], [1, 3], [6]] :: ·) ++
  out401.map ([[0, 2], [5], [7], [4], [1], [3, 6]] :: ·) ++
  out402.map ([[0], [2, 5], [7], [4], [1], [3, 6]] :: ·) ++
  out403.map ([[0], [2], [5, 7], [4], [1], [3, 6]] :: ·) ++
  out404.map ([[0], [2], [5], [7], [4], [1, 3, 6]] :: ·) ++
  out405.map ([[0, 2, 5], [7], [4], [1, 3, 6]] :: ·) ++
  out406.map ([[0, 2], [5, 7], [4], [1, 3, 6]] :: ·) ++
  out407.map ([[0], [2, 5, 7], [4], [1, 3, 6]] :: ·) ++
  out408.map ([[0, 2, 5, 7], [4], [1, 3, 6]] :: ·) ++ [])

theorem checked409 : fastSearch 4 10 [0, 2, 5, 7, 4, 1, 3, 6] = out409 := by
  rewrite [fastSearch_step, next409]
  have terminal : [0, 2, 5, 7, 4, 1, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 5], [7], [4], [1], [3], [6]] = [5, 2, 0, 7, 4, 1, 3, 6] := rfl
  have step1 : afterEvent [[0, 2], [5, 7], [4], [1], [3], [6]] = [2, 0, 7, 5, 4, 1, 3, 6] := rfl
  have step2 : afterEvent [[0], [2, 5, 7], [4], [1], [3], [6]] = [0, 7, 5, 2, 4, 1, 3, 6] := rfl
  have step3 : afterEvent [[0, 2], [5], [7], [4], [1, 3], [6]] = [2, 0, 5, 7, 4, 3, 1, 6] := rfl
  have step4 : afterEvent [[0], [2, 5], [7], [4], [1, 3], [6]] = [0, 5, 2, 7, 4, 3, 1, 6] := rfl
  have step5 : afterEvent [[0], [2], [5, 7], [4], [1, 3], [6]] = [0, 2, 7, 5, 4, 3, 1, 6] := rfl
  have step6 : afterEvent [[0, 2], [5], [7], [4], [1], [3, 6]] = [2, 0, 5, 7, 4, 1, 6, 3] := rfl
  have step7 : afterEvent [[0], [2, 5], [7], [4], [1], [3, 6]] = [0, 5, 2, 7, 4, 1, 6, 3] := rfl
  have step8 : afterEvent [[0], [2], [5, 7], [4], [1], [3, 6]] = [0, 2, 7, 5, 4, 1, 6, 3] := rfl
  have step9 : afterEvent [[0], [2], [5], [7], [4], [1, 3, 6]] = [0, 2, 5, 7, 4, 6, 3, 1] := rfl
  have step10 : afterEvent [[0, 2, 5], [7], [4], [1, 3, 6]] = [5, 2, 0, 7, 4, 6, 3, 1] := rfl
  have step11 : afterEvent [[0, 2], [5, 7], [4], [1, 3, 6]] = [2, 0, 7, 5, 4, 6, 3, 1] := rfl
  have step12 : afterEvent [[0], [2, 5, 7], [4], [1, 3, 6]] = [0, 7, 5, 2, 4, 6, 3, 1] := rfl
  have step13 : afterEvent [[0, 2, 5, 7], [4], [1, 3, 6]] = [7, 5, 2, 0, 4, 6, 3, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]
  simp only [checked395, checked396, checked397, checked398, checked399, checked400, checked401, checked402, checked403, checked404, checked405, checked406, checked407, checked408, out409, List.append_assoc]

def out414 : List Schedule := [] ++ (out392.map ([[0, 2, 5], [1], [4], [7], [3], [6]] :: ·) ++
  out393.map ([[0, 2, 5], [1, 4], [7], [3], [6]] :: ·) ++
  out394.map ([[0, 2, 5], [1], [4, 7], [3], [6]] :: ·) ++
  out409.map ([[0], [2], [5], [1, 4, 7], [3], [6]] :: ·) ++
  out410.map ([[0, 2, 5], [1, 4, 7], [3], [6]] :: ·) ++
  out329.map ([[0, 2], [5], [1], [4], [7], [3, 6]] :: ·) ++
  out330.map ([[0], [2, 5], [1], [4], [7], [3, 6]] :: ·) ++
  out411.map ([[0, 2], [5], [1, 4, 7], [3, 6]] :: ·) ++
  out412.map ([[0], [2, 5], [1, 4, 7], [3, 6]] :: ·) ++
  out413.map ([[0, 2, 5], [1, 4, 7], [3, 6]] :: ·) ++ [])

theorem checked414 : fastSearch 4 11 [0, 2, 5, 1, 4, 7, 3, 6] = out414 := by
  rewrite [fastSearch_step, next414]
  have terminal : [0, 2, 5, 1, 4, 7, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 5], [1], [4], [7], [3], [6]] = [5, 2, 0, 1, 4, 7, 3, 6] := rfl
  have step1 : afterEvent [[0, 2, 5], [1, 4], [7], [3], [6]] = [5, 2, 0, 4, 1, 7, 3, 6] := rfl
  have step2 : afterEvent [[0, 2, 5], [1], [4, 7], [3], [6]] = [5, 2, 0, 1, 7, 4, 3, 6] := rfl
  have step3 : afterEvent [[0], [2], [5], [1, 4, 7], [3], [6]] = [0, 2, 5, 7, 4, 1, 3, 6] := rfl
  have step4 : afterEvent [[0, 2, 5], [1, 4, 7], [3], [6]] = [5, 2, 0, 7, 4, 1, 3, 6] := rfl
  have step5 : afterEvent [[0, 2], [5], [1], [4], [7], [3, 6]] = [2, 0, 5, 1, 4, 7, 6, 3] := rfl
  have step6 : afterEvent [[0], [2, 5], [1], [4], [7], [3, 6]] = [0, 5, 2, 1, 4, 7, 6, 3] := rfl
  have step7 : afterEvent [[0, 2], [5], [1, 4, 7], [3, 6]] = [2, 0, 5, 7, 4, 1, 6, 3] := rfl
  have step8 : afterEvent [[0], [2, 5], [1, 4, 7], [3, 6]] = [0, 5, 2, 7, 4, 1, 6, 3] := rfl
  have step9 : afterEvent [[0, 2, 5], [1, 4, 7], [3, 6]] = [5, 2, 0, 7, 4, 1, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked392, checked393, checked394, checked409, checked410, checked329, checked330, checked411, checked412, checked413, out414, List.append_assoc]

def out415 : List Schedule := [] ++ (out390.map ([[0, 2], [1, 5], [4], [3], [7], [6]] :: ·) ++
  out391.map ([[0, 2], [1], [5], [4], [3, 7], [6]] :: ·) ++
  out414.map ([[0], [2], [1, 5], [4], [3, 7], [6]] :: ·) ++ [])

theorem checked415 : fastSearch 4 12 [0, 2, 1, 5, 4, 3, 7, 6] = out415 := by
  rewrite [fastSearch_step, next415]
  have terminal : [0, 2, 1, 5, 4, 3, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2], [1, 5], [4], [3], [7], [6]] = [2, 0, 5, 1, 4, 3, 7, 6] := rfl
  have step1 : afterEvent [[0, 2], [1], [5], [4], [3, 7], [6]] = [2, 0, 1, 5, 4, 7, 3, 6] := rfl
  have step2 : afterEvent [[0], [2], [1, 5], [4], [3, 7], [6]] = [0, 2, 5, 1, 4, 7, 3, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked390, checked391, checked414, out415, List.append_assoc]

def out425 : List Schedule := [] ++ (out418.map ([[0, 5], [1, 2], [4], [7], [3], [6]] :: ·) ++
  out419.map ([[0], [5], [1], [2, 4, 7], [3], [6]] :: ·) ++
  out420.map ([[0, 5], [1, 2, 4, 7], [3], [6]] :: ·) ++
  out360.map ([[0, 5], [1], [2], [4], [7], [3, 6]] :: ·) ++
  out330.map ([[0], [5], [1, 2], [4], [7], [3, 6]] :: ·) ++
  out361.map ([[0, 5], [1, 2, 4], [7], [3, 6]] :: ·) ++
  out421.map ([[0, 5], [1, 2], [4, 7], [3, 6]] :: ·) ++
  out422.map ([[0, 5], [1], [2, 4, 7], [3, 6]] :: ·) ++
  out423.map ([[0], [5], [1, 2, 4, 7], [3, 6]] :: ·) ++
  out424.map ([[0, 5], [1, 2, 4, 7], [3, 6]] :: ·) ++ [])

theorem checked425 : fastSearch 4 11 [0, 5, 1, 2, 4, 7, 3, 6] = out425 := by
  rewrite [fastSearch_step, next425]
  have terminal : [0, 5, 1, 2, 4, 7, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 5], [1, 2], [4], [7], [3], [6]] = [5, 0, 2, 1, 4, 7, 3, 6] := rfl
  have step1 : afterEvent [[0], [5], [1], [2, 4, 7], [3], [6]] = [0, 5, 1, 7, 4, 2, 3, 6] := rfl
  have step2 : afterEvent [[0, 5], [1, 2, 4, 7], [3], [6]] = [5, 0, 7, 4, 2, 1, 3, 6] := rfl
  have step3 : afterEvent [[0, 5], [1], [2], [4], [7], [3, 6]] = [5, 0, 1, 2, 4, 7, 6, 3] := rfl
  have step4 : afterEvent [[0], [5], [1, 2], [4], [7], [3, 6]] = [0, 5, 2, 1, 4, 7, 6, 3] := rfl
  have step5 : afterEvent [[0, 5], [1, 2, 4], [7], [3, 6]] = [5, 0, 4, 2, 1, 7, 6, 3] := rfl
  have step6 : afterEvent [[0, 5], [1, 2], [4, 7], [3, 6]] = [5, 0, 2, 1, 7, 4, 6, 3] := rfl
  have step7 : afterEvent [[0, 5], [1], [2, 4, 7], [3, 6]] = [5, 0, 1, 7, 4, 2, 6, 3] := rfl
  have step8 : afterEvent [[0], [5], [1, 2, 4, 7], [3, 6]] = [0, 5, 7, 4, 2, 1, 6, 3] := rfl
  have step9 : afterEvent [[0, 5], [1, 2, 4, 7], [3, 6]] = [5, 0, 7, 4, 2, 1, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked418, checked419, checked420, checked360, checked330, checked361, checked421, checked422, checked423, checked424, out425, List.append_assoc]

def out426 : List Schedule := [] ++ (out416.map ([[0, 1, 5], [2], [4], [3], [7], [6]] :: ·) ++
  out417.map ([[0, 1, 5], [2, 4], [3], [7], [6]] :: ·) ++
  out380.map ([[0, 1], [5], [2], [4], [3, 7], [6]] :: ·) ++
  out425.map ([[0], [1, 5], [2], [4], [3, 7], [6]] :: ·) ++ [])

theorem checked426 : fastSearch 4 12 [0, 1, 5, 2, 4, 3, 7, 6] = out426 := by
  rewrite [fastSearch_step, next426]
  have terminal : [0, 1, 5, 2, 4, 3, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 5], [2], [4], [3], [7], [6]] = [5, 1, 0, 2, 4, 3, 7, 6] := rfl
  have step1 : afterEvent [[0, 1, 5], [2, 4], [3], [7], [6]] = [5, 1, 0, 4, 2, 3, 7, 6] := rfl
  have step2 : afterEvent [[0, 1], [5], [2], [4], [3, 7], [6]] = [1, 0, 5, 2, 4, 7, 3, 6] := rfl
  have step3 : afterEvent [[0], [1, 5], [2], [4], [3, 7], [6]] = [0, 5, 1, 2, 4, 7, 3, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked416, checked417, checked380, checked425, out426, List.append_assoc]

def out432 : List Schedule := [] ++ (out6.map ([[0, 1, 2], [5], [4], [3], [6], [7]] :: ·) ++
  out281.map ([[0, 1], [2, 5], [4], [3], [6], [7]] :: ·) ++
  out289.map ([[0], [1, 2, 5], [4], [3], [6], [7]] :: ·) ++
  out304.map ([[0, 1], [2], [5], [4], [3, 6], [7]] :: ·) ++
  out337.map ([[0], [1, 2], [5], [4], [3, 6], [7]] :: ·) ++
  out373.map ([[0], [1], [2, 5], [4], [3, 6], [7]] :: ·) ++
  out381.map ([[0, 1], [2], [5], [4], [3], [6, 7]] :: ·) ++
  out415.map ([[0], [1, 2], [5], [4], [3], [6, 7]] :: ·) ++
  out426.map ([[0], [1], [2, 5], [4], [3], [6, 7]] :: ·) ++
  out427.map ([[0], [1], [2], [5], [4], [3, 6, 7]] :: ·) ++
  out428.map ([[0, 1, 2], [5], [4], [3, 6, 7]] :: ·) ++
  out429.map ([[0, 1], [2, 5], [4], [3, 6, 7]] :: ·) ++
  out430.map ([[0], [1, 2, 5], [4], [3, 6, 7]] :: ·) ++
  out431.map ([[0, 1, 2, 5], [4], [3, 6, 7]] :: ·) ++ [])

theorem checked432 : fastSearch 4 13 [0, 1, 2, 5, 4, 3, 6, 7] = out432 := by
  rewrite [fastSearch_step, next432]
  have terminal : [0, 1, 2, 5, 4, 3, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 2], [5], [4], [3], [6], [7]] = [2, 1, 0, 5, 4, 3, 6, 7] := rfl
  have step1 : afterEvent [[0, 1], [2, 5], [4], [3], [6], [7]] = [1, 0, 5, 2, 4, 3, 6, 7] := rfl
  have step2 : afterEvent [[0], [1, 2, 5], [4], [3], [6], [7]] = [0, 5, 2, 1, 4, 3, 6, 7] := rfl
  have step3 : afterEvent [[0, 1], [2], [5], [4], [3, 6], [7]] = [1, 0, 2, 5, 4, 6, 3, 7] := rfl
  have step4 : afterEvent [[0], [1, 2], [5], [4], [3, 6], [7]] = [0, 2, 1, 5, 4, 6, 3, 7] := rfl
  have step5 : afterEvent [[0], [1], [2, 5], [4], [3, 6], [7]] = [0, 1, 5, 2, 4, 6, 3, 7] := rfl
  have step6 : afterEvent [[0, 1], [2], [5], [4], [3], [6, 7]] = [1, 0, 2, 5, 4, 3, 7, 6] := rfl
  have step7 : afterEvent [[0], [1, 2], [5], [4], [3], [6, 7]] = [0, 2, 1, 5, 4, 3, 7, 6] := rfl
  have step8 : afterEvent [[0], [1], [2, 5], [4], [3], [6, 7]] = [0, 1, 5, 2, 4, 3, 7, 6] := rfl
  have step9 : afterEvent [[0], [1], [2], [5], [4], [3, 6, 7]] = [0, 1, 2, 5, 4, 7, 6, 3] := rfl
  have step10 : afterEvent [[0, 1, 2], [5], [4], [3, 6, 7]] = [2, 1, 0, 5, 4, 7, 6, 3] := rfl
  have step11 : afterEvent [[0, 1], [2, 5], [4], [3, 6, 7]] = [1, 0, 5, 2, 4, 7, 6, 3] := rfl
  have step12 : afterEvent [[0], [1, 2, 5], [4], [3, 6, 7]] = [0, 5, 2, 1, 4, 7, 6, 3] := rfl
  have step13 : afterEvent [[0, 1, 2, 5], [4], [3, 6, 7]] = [5, 2, 1, 0, 4, 7, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]
  simp only [checked6, checked281, checked289, checked304, checked337, checked373, checked381, checked415, checked426, checked427, checked428, checked429, checked430, checked431, out432, List.append_assoc]

def out436 : List Schedule := [] ++ (out433.map ([[2], [1], [5], [0, 4, 6], [3], [7]] :: ·) ++
  out434.map ([[2], [1, 5], [0], [4], [6], [3, 7]] :: ·) ++
  out435.map ([[2], [1, 5], [0, 4, 6], [3, 7]] :: ·) ++ [])

theorem checked436 : fastSearch 4 12 [2, 1, 5, 0, 4, 6, 3, 7] = out436 := by
  rewrite [fastSearch_step, next436]
  have terminal : [2, 1, 5, 0, 4, 6, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [5], [0, 4, 6], [3], [7]] = [2, 1, 5, 6, 4, 0, 3, 7] := rfl
  have step1 : afterEvent [[2], [1, 5], [0], [4], [6], [3, 7]] = [2, 5, 1, 0, 4, 6, 7, 3] := rfl
  have step2 : afterEvent [[2], [1, 5], [0, 4, 6], [3, 7]] = [2, 5, 1, 6, 4, 0, 7, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked433, checked434, checked435, out436, List.append_assoc]

def out438 : List Schedule := [] ++ (out436.map ([[2], [1], [0, 5], [4], [3, 6], [7]] :: ·) ++
  out437.map ([[2], [1], [0, 5], [4], [3], [6, 7]] :: ·) ++
  out428.map ([[2], [1], [0], [5], [4], [3, 6, 7]] :: ·) ++ [])

theorem checked438 : fastSearch 4 13 [2, 1, 0, 5, 4, 3, 6, 7] = out438 := by
  rewrite [fastSearch_step, next438]
  have terminal : [2, 1, 0, 5, 4, 3, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0, 5], [4], [3, 6], [7]] = [2, 1, 5, 0, 4, 6, 3, 7] := rfl
  have step1 : afterEvent [[2], [1], [0, 5], [4], [3], [6, 7]] = [2, 1, 5, 0, 4, 3, 7, 6] := rfl
  have step2 : afterEvent [[2], [1], [0], [5], [4], [3, 6, 7]] = [2, 1, 0, 5, 4, 7, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked436, checked437, checked428, out438, List.append_assoc]

def out449 : List Schedule := [] ++ (out442.map ([[1, 3], [2, 6], [4], [0], [5], [7]] :: ·) ++
  out443.map ([[1, 3], [2], [6], [4], [0, 5], [7]] :: ·) ++
  out444.map ([[1], [3], [2, 6], [4], [0, 5], [7]] :: ·) ++
  out445.map ([[1, 3], [2], [6], [4], [0], [5, 7]] :: ·) ++
  out446.map ([[1], [3], [2, 6], [4], [0], [5, 7]] :: ·) ++
  out447.map ([[1], [3], [2], [6], [4], [0, 5, 7]] :: ·) ++
  out448.map ([[1, 3], [2, 6], [4], [0, 5, 7]] :: ·) ++ [])

theorem checked449 : fastSearch 4 11 [1, 3, 2, 6, 4, 0, 5, 7] = out449 := by
  rewrite [fastSearch_step, next449]
  have terminal : [1, 3, 2, 6, 4, 0, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [2, 6], [4], [0], [5], [7]] = [3, 1, 6, 2, 4, 0, 5, 7] := rfl
  have step1 : afterEvent [[1, 3], [2], [6], [4], [0, 5], [7]] = [3, 1, 2, 6, 4, 5, 0, 7] := rfl
  have step2 : afterEvent [[1], [3], [2, 6], [4], [0, 5], [7]] = [1, 3, 6, 2, 4, 5, 0, 7] := rfl
  have step3 : afterEvent [[1, 3], [2], [6], [4], [0], [5, 7]] = [3, 1, 2, 6, 4, 0, 7, 5] := rfl
  have step4 : afterEvent [[1], [3], [2, 6], [4], [0], [5, 7]] = [1, 3, 6, 2, 4, 0, 7, 5] := rfl
  have step5 : afterEvent [[1], [3], [2], [6], [4], [0, 5, 7]] = [1, 3, 2, 6, 4, 7, 5, 0] := rfl
  have step6 : afterEvent [[1, 3], [2, 6], [4], [0, 5, 7]] = [3, 1, 6, 2, 4, 7, 5, 0] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked442, checked443, checked444, checked445, checked446, checked447, checked448, out449, List.append_assoc]

def out452 : List Schedule := [] ++ (out449.map ([[1], [3], [2], [0, 4, 6], [5], [7]] :: ·) ++
  out450.map ([[1, 3], [2], [0], [4], [6], [5, 7]] :: ·) ++
  out451.map ([[1, 3], [2], [0, 4, 6], [5, 7]] :: ·) ++ [])

theorem checked452 : fastSearch 4 12 [1, 3, 2, 0, 4, 6, 5, 7] = out452 := by
  rewrite [fastSearch_step, next452]
  have terminal : [1, 3, 2, 0, 4, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [3], [2], [0, 4, 6], [5], [7]] = [1, 3, 2, 6, 4, 0, 5, 7] := rfl
  have step1 : afterEvent [[1, 3], [2], [0], [4], [6], [5, 7]] = [3, 1, 2, 0, 4, 6, 7, 5] := rfl
  have step2 : afterEvent [[1, 3], [2], [0, 4, 6], [5, 7]] = [3, 1, 2, 6, 4, 0, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked449, checked450, checked451, out452, List.append_assoc]

def out457 : List Schedule := [] ++ (out454.map ([[1, 3], [2, 6], [0], [4], [7], [5]] :: ·) ++
  out455.map ([[1], [3], [2], [6], [0, 4, 7], [5]] :: ·) ++
  out456.map ([[1, 3], [2, 6], [0, 4, 7], [5]] :: ·) ++ [])

theorem checked457 : fastSearch 4 11 [1, 3, 2, 6, 0, 4, 7, 5] = out457 := by
  rewrite [fastSearch_step, next457]
  have terminal : [1, 3, 2, 6, 0, 4, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [2, 6], [0], [4], [7], [5]] = [3, 1, 6, 2, 0, 4, 7, 5] := rfl
  have step1 : afterEvent [[1], [3], [2], [6], [0, 4, 7], [5]] = [1, 3, 2, 6, 7, 4, 0, 5] := rfl
  have step2 : afterEvent [[1, 3], [2, 6], [0, 4, 7], [5]] = [3, 1, 6, 2, 7, 4, 0, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked454, checked455, checked456, out457, List.append_assoc]

def out459 : List Schedule := [] ++ (out453.map ([[1, 3], [2], [0, 6], [4], [5], [7]] :: ·) ++
  out118.map ([[1, 3], [2], [0], [6], [4], [5, 7]] :: ·) ++
  out457.map ([[1], [3], [2], [0, 6], [4], [5, 7]] :: ·) ++
  out458.map ([[1, 3], [2], [0, 6], [4, 5, 7]] :: ·) ++ [])

theorem checked459 : fastSearch 4 12 [1, 3, 2, 0, 6, 4, 5, 7] = out459 := by
  rewrite [fastSearch_step, next459]
  have terminal : [1, 3, 2, 0, 6, 4, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [2], [0, 6], [4], [5], [7]] = [3, 1, 2, 6, 0, 4, 5, 7] := rfl
  have step1 : afterEvent [[1, 3], [2], [0], [6], [4], [5, 7]] = [3, 1, 2, 0, 6, 4, 7, 5] := rfl
  have step2 : afterEvent [[1], [3], [2], [0, 6], [4], [5, 7]] = [1, 3, 2, 6, 0, 4, 7, 5] := rfl
  have step3 : afterEvent [[1, 3], [2], [0, 6], [4, 5, 7]] = [3, 1, 2, 6, 0, 7, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked453, checked118, checked457, checked458, out459, List.append_assoc]

def out465 : List Schedule := [] ++ (out461.map ([[1, 2], [0, 6], [4], [5], [3], [7]] :: ·) ++
  out462.map ([[1, 2], [0], [6], [4], [5], [3, 7]] :: ·) ++
  out463.map ([[1], [2], [0, 6], [4], [5], [3, 7]] :: ·) ++
  out464.map ([[1, 2], [0, 6], [4, 5], [3, 7]] :: ·) ++ [])

theorem checked465 : fastSearch 4 11 [1, 2, 0, 6, 4, 5, 3, 7] = out465 := by
  rewrite [fastSearch_step, next465]
  have terminal : [1, 2, 0, 6, 4, 5, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2], [0, 6], [4], [5], [3], [7]] = [2, 1, 6, 0, 4, 5, 3, 7] := rfl
  have step1 : afterEvent [[1, 2], [0], [6], [4], [5], [3, 7]] = [2, 1, 0, 6, 4, 5, 7, 3] := rfl
  have step2 : afterEvent [[1], [2], [0, 6], [4], [5], [3, 7]] = [1, 2, 6, 0, 4, 5, 7, 3] := rfl
  have step3 : afterEvent [[1, 2], [0, 6], [4, 5], [3, 7]] = [2, 1, 6, 0, 5, 4, 7, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked461, checked462, checked463, checked464, out465, List.append_assoc]

def out468 : List Schedule := [] ++ (out342.map ([[1], [0], [6], [2, 4, 5], [3], [7]] :: ·) ++
  out466.map ([[1], [0, 6], [2], [4], [5], [3, 7]] :: ·) ++
  out467.map ([[1], [0, 6], [2, 4, 5], [3, 7]] :: ·) ++ [])

theorem checked468 : fastSearch 4 11 [1, 0, 6, 2, 4, 5, 3, 7] = out468 := by
  rewrite [fastSearch_step, next468]
  have terminal : [1, 0, 6, 2, 4, 5, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0], [6], [2, 4, 5], [3], [7]] = [1, 0, 6, 5, 4, 2, 3, 7] := rfl
  have step1 : afterEvent [[1], [0, 6], [2], [4], [5], [3, 7]] = [1, 6, 0, 2, 4, 5, 7, 3] := rfl
  have step2 : afterEvent [[1], [0, 6], [2, 4, 5], [3, 7]] = [1, 6, 0, 5, 4, 2, 7, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked342, checked466, checked467, out468, List.append_assoc]

end MarkedDeterminantCoverage4
