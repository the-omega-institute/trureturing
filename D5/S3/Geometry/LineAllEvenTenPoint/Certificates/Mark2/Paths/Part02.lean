/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/Paths/Part02
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/Paths/Part02.checked252
   digest: Combine exact sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.Paths.Part01

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0

attribute [local irreducible] fastSearch

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out252 : List Schedule := [] ++ (out245.map ([[1, 4], [2], [0, 6], [3], [5], [7]] :: ·) ++
  out246.map ([[1, 4], [2], [0], [6], [3, 5], [7]] :: ·) ++
  out247.map ([[1], [4], [2], [0, 6], [3, 5], [7]] :: ·) ++
  out248.map ([[1, 4], [2], [0], [6], [3], [5, 7]] :: ·) ++
  out249.map ([[1], [4], [2], [0, 6], [3], [5, 7]] :: ·) ++
  out250.map ([[1], [4], [2], [0], [6], [3, 5, 7]] :: ·) ++
  out251.map ([[1, 4], [2], [0, 6], [3, 5, 7]] :: ·) ++ [])

theorem checked252 : fastSearch 2 11 [1, 4, 2, 0, 6, 3, 5, 7] = out252 := by
  rewrite [fastSearch_step, next252]
  have terminal : [1, 4, 2, 0, 6, 3, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 4], [2], [0, 6], [3], [5], [7]] = [4, 1, 2, 6, 0, 3, 5, 7] := rfl
  have step1 : afterEvent [[1, 4], [2], [0], [6], [3, 5], [7]] = [4, 1, 2, 0, 6, 5, 3, 7] := rfl
  have step2 : afterEvent [[1], [4], [2], [0, 6], [3, 5], [7]] = [1, 4, 2, 6, 0, 5, 3, 7] := rfl
  have step3 : afterEvent [[1, 4], [2], [0], [6], [3], [5, 7]] = [4, 1, 2, 0, 6, 3, 7, 5] := rfl
  have step4 : afterEvent [[1], [4], [2], [0, 6], [3], [5, 7]] = [1, 4, 2, 6, 0, 3, 7, 5] := rfl
  have step5 : afterEvent [[1], [4], [2], [0], [6], [3, 5, 7]] = [1, 4, 2, 0, 6, 7, 5, 3] := rfl
  have step6 : afterEvent [[1, 4], [2], [0, 6], [3, 5, 7]] = [4, 1, 2, 6, 0, 7, 5, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked245, checked246, checked247, checked248, checked249, checked250, checked251, out252, List.append_assoc]

def out263 : List Schedule := [] ++ (out252.map ([[1], [0, 2, 4], [6], [3], [5], [7]] :: ·) ++
  out253.map ([[1], [0], [2], [4, 6], [3, 5], [7]] :: ·) ++
  out254.map ([[1], [0, 2, 4, 6], [3, 5], [7]] :: ·) ++
  out255.map ([[1], [0], [2], [4, 6], [3], [5, 7]] :: ·) ++
  out256.map ([[1], [0, 2, 4, 6], [3], [5, 7]] :: ·) ++
  out257.map ([[1], [0], [2], [4], [6], [3, 5, 7]] :: ·) ++
  out258.map ([[1], [0, 2], [4], [6], [3, 5, 7]] :: ·) ++
  out259.map ([[1], [0], [2, 4], [6], [3, 5, 7]] :: ·) ++
  out260.map ([[1], [0, 2, 4], [6], [3, 5, 7]] :: ·) ++
  out261.map ([[1], [0], [2, 4, 6], [3, 5, 7]] :: ·) ++
  out262.map ([[1], [0, 2, 4, 6], [3, 5, 7]] :: ·) ++ [])

theorem checked263 : fastSearch 2 12 [1, 0, 2, 4, 6, 3, 5, 7] = out263 := by
  rewrite [fastSearch_step, next263]
  have terminal : [1, 0, 2, 4, 6, 3, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 4], [6], [3], [5], [7]] = [1, 4, 2, 0, 6, 3, 5, 7] := rfl
  have step1 : afterEvent [[1], [0], [2], [4, 6], [3, 5], [7]] = [1, 0, 2, 6, 4, 5, 3, 7] := rfl
  have step2 : afterEvent [[1], [0, 2, 4, 6], [3, 5], [7]] = [1, 6, 4, 2, 0, 5, 3, 7] := rfl
  have step3 : afterEvent [[1], [0], [2], [4, 6], [3], [5, 7]] = [1, 0, 2, 6, 4, 3, 7, 5] := rfl
  have step4 : afterEvent [[1], [0, 2, 4, 6], [3], [5, 7]] = [1, 6, 4, 2, 0, 3, 7, 5] := rfl
  have step5 : afterEvent [[1], [0], [2], [4], [6], [3, 5, 7]] = [1, 0, 2, 4, 6, 7, 5, 3] := rfl
  have step6 : afterEvent [[1], [0, 2], [4], [6], [3, 5, 7]] = [1, 2, 0, 4, 6, 7, 5, 3] := rfl
  have step7 : afterEvent [[1], [0], [2, 4], [6], [3, 5, 7]] = [1, 0, 4, 2, 6, 7, 5, 3] := rfl
  have step8 : afterEvent [[1], [0, 2, 4], [6], [3, 5, 7]] = [1, 4, 2, 0, 6, 7, 5, 3] := rfl
  have step9 : afterEvent [[1], [0], [2, 4, 6], [3, 5, 7]] = [1, 0, 6, 4, 2, 7, 5, 3] := rfl
  have step10 : afterEvent [[1], [0, 2, 4, 6], [3, 5, 7]] = [1, 6, 4, 2, 0, 7, 5, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked252, checked253, checked254, checked255, checked256, checked257, checked258, checked259, checked260, checked261, checked262, out263, List.append_assoc]

def out279 : List Schedule := [] ++ (out269.map ([[0], [1, 2, 6], [4], [7], [3], [5]] :: ·) ++
  out270.map ([[0, 1], [2], [6], [4, 7], [3], [5]] :: ·) ++
  out271.map ([[0, 1, 2, 6], [4, 7], [3], [5]] :: ·) ++
  out272.map ([[0, 1], [2], [6], [4], [7], [3, 5]] :: ·) ++
  out273.map ([[0, 1, 2, 6], [4], [7], [3, 5]] :: ·) ++
  out274.map ([[0], [1], [2], [6], [4, 7], [3, 5]] :: ·) ++
  out275.map ([[0, 1, 2], [6], [4, 7], [3, 5]] :: ·) ++
  out276.map ([[0, 1], [2, 6], [4, 7], [3, 5]] :: ·) ++
  out277.map ([[0], [1, 2, 6], [4, 7], [3, 5]] :: ·) ++
  out278.map ([[0, 1, 2, 6], [4, 7], [3, 5]] :: ·) ++ [])

theorem checked279 : fastSearch 2 11 [0, 1, 2, 6, 4, 7, 3, 5] = out279 := by
  rewrite [fastSearch_step, next279]
  have terminal : [0, 1, 2, 6, 4, 7, 3, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [1, 2, 6], [4], [7], [3], [5]] = [0, 6, 2, 1, 4, 7, 3, 5] := rfl
  have step1 : afterEvent [[0, 1], [2], [6], [4, 7], [3], [5]] = [1, 0, 2, 6, 7, 4, 3, 5] := rfl
  have step2 : afterEvent [[0, 1, 2, 6], [4, 7], [3], [5]] = [6, 2, 1, 0, 7, 4, 3, 5] := rfl
  have step3 : afterEvent [[0, 1], [2], [6], [4], [7], [3, 5]] = [1, 0, 2, 6, 4, 7, 5, 3] := rfl
  have step4 : afterEvent [[0, 1, 2, 6], [4], [7], [3, 5]] = [6, 2, 1, 0, 4, 7, 5, 3] := rfl
  have step5 : afterEvent [[0], [1], [2], [6], [4, 7], [3, 5]] = [0, 1, 2, 6, 7, 4, 5, 3] := rfl
  have step6 : afterEvent [[0, 1, 2], [6], [4, 7], [3, 5]] = [2, 1, 0, 6, 7, 4, 5, 3] := rfl
  have step7 : afterEvent [[0, 1], [2, 6], [4, 7], [3, 5]] = [1, 0, 6, 2, 7, 4, 5, 3] := rfl
  have step8 : afterEvent [[0], [1, 2, 6], [4, 7], [3, 5]] = [0, 6, 2, 1, 7, 4, 5, 3] := rfl
  have step9 : afterEvent [[0, 1, 2, 6], [4, 7], [3, 5]] = [6, 2, 1, 0, 7, 4, 5, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked269, checked270, checked271, checked272, checked273, checked274, checked275, checked276, checked277, checked278, out279, List.append_assoc]

def out284 : List Schedule := [] ++ (out242.map ([[0], [1, 2, 4], [6], [3], [7], [5]] :: ·) ++
  out255.map ([[0, 1], [2], [4, 6], [3], [7], [5]] :: ·) ++
  out266.map ([[0, 1, 2, 4, 6], [3], [7], [5]] :: ·) ++
  out267.map ([[0, 1], [2], [4], [6], [3, 7], [5]] :: ·) ++
  out268.map ([[0, 1, 2, 4], [6], [3, 7], [5]] :: ·) ++
  out279.map ([[0], [1], [2], [4, 6], [3, 7], [5]] :: ·) ++
  out280.map ([[0, 1, 2], [4, 6], [3, 7], [5]] :: ·) ++
  out281.map ([[0, 1], [2, 4, 6], [3, 7], [5]] :: ·) ++
  out282.map ([[0], [1, 2, 4, 6], [3, 7], [5]] :: ·) ++
  out283.map ([[0, 1, 2, 4, 6], [3, 7], [5]] :: ·) ++ [])

theorem checked284 : fastSearch 2 12 [0, 1, 2, 4, 6, 3, 7, 5] = out284 := by
  rewrite [fastSearch_step, next284]
  have terminal : [0, 1, 2, 4, 6, 3, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [1, 2, 4], [6], [3], [7], [5]] = [0, 4, 2, 1, 6, 3, 7, 5] := rfl
  have step1 : afterEvent [[0, 1], [2], [4, 6], [3], [7], [5]] = [1, 0, 2, 6, 4, 3, 7, 5] := rfl
  have step2 : afterEvent [[0, 1, 2, 4, 6], [3], [7], [5]] = [6, 4, 2, 1, 0, 3, 7, 5] := rfl
  have step3 : afterEvent [[0, 1], [2], [4], [6], [3, 7], [5]] = [1, 0, 2, 4, 6, 7, 3, 5] := rfl
  have step4 : afterEvent [[0, 1, 2, 4], [6], [3, 7], [5]] = [4, 2, 1, 0, 6, 7, 3, 5] := rfl
  have step5 : afterEvent [[0], [1], [2], [4, 6], [3, 7], [5]] = [0, 1, 2, 6, 4, 7, 3, 5] := rfl
  have step6 : afterEvent [[0, 1, 2], [4, 6], [3, 7], [5]] = [2, 1, 0, 6, 4, 7, 3, 5] := rfl
  have step7 : afterEvent [[0, 1], [2, 4, 6], [3, 7], [5]] = [1, 0, 6, 4, 2, 7, 3, 5] := rfl
  have step8 : afterEvent [[0], [1, 2, 4, 6], [3, 7], [5]] = [0, 6, 4, 2, 1, 7, 3, 5] := rfl
  have step9 : afterEvent [[0, 1, 2, 4, 6], [3, 7], [5]] = [6, 4, 2, 1, 0, 7, 3, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked242, checked255, checked266, checked267, checked268, checked279, checked280, checked281, checked282, checked283, out284, List.append_assoc]

def out293 : List Schedule := [] ++ (out286.map ([[2], [1, 4], [0, 6], [7], [3], [5]] :: ·) ++
  out287.map ([[2], [1, 4], [0], [6, 7], [3], [5]] :: ·) ++
  out288.map ([[2], [1], [4], [0, 6, 7], [3], [5]] :: ·) ++
  out289.map ([[2], [1, 4], [0], [6], [7], [3, 5]] :: ·) ++
  out290.map ([[2], [1], [4], [0, 6], [7], [3, 5]] :: ·) ++
  out291.map ([[2], [1], [4], [0], [6, 7], [3, 5]] :: ·) ++
  out292.map ([[2], [1, 4], [0, 6, 7], [3, 5]] :: ·) ++ [])

theorem checked293 : fastSearch 2 11 [2, 1, 4, 0, 6, 7, 3, 5] = out293 := by
  rewrite [fastSearch_step, next293]
  have terminal : [2, 1, 4, 0, 6, 7, 3, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 4], [0, 6], [7], [3], [5]] = [2, 4, 1, 6, 0, 7, 3, 5] := rfl
  have step1 : afterEvent [[2], [1, 4], [0], [6, 7], [3], [5]] = [2, 4, 1, 0, 7, 6, 3, 5] := rfl
  have step2 : afterEvent [[2], [1], [4], [0, 6, 7], [3], [5]] = [2, 1, 4, 7, 6, 0, 3, 5] := rfl
  have step3 : afterEvent [[2], [1, 4], [0], [6], [7], [3, 5]] = [2, 4, 1, 0, 6, 7, 5, 3] := rfl
  have step4 : afterEvent [[2], [1], [4], [0, 6], [7], [3, 5]] = [2, 1, 4, 6, 0, 7, 5, 3] := rfl
  have step5 : afterEvent [[2], [1], [4], [0], [6, 7], [3, 5]] = [2, 1, 4, 0, 7, 6, 5, 3] := rfl
  have step6 : afterEvent [[2], [1, 4], [0, 6, 7], [3, 5]] = [2, 4, 1, 7, 6, 0, 5, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked286, checked287, checked288, checked289, checked290, checked291, checked292, out293, List.append_assoc]

def out294 : List Schedule := [] ++ (out285.map ([[2], [1], [0, 4, 6], [3], [7], [5]] :: ·) ++
  out293.map ([[2], [1], [0, 4], [6], [3, 7], [5]] :: ·) ++
  out280.map ([[2], [1], [0], [4, 6], [3, 7], [5]] :: ·) ++ [])

theorem checked294 : fastSearch 2 12 [2, 1, 0, 4, 6, 3, 7, 5] = out294 := by
  rewrite [fastSearch_step, next294]
  have terminal : [2, 1, 0, 4, 6, 3, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0, 4, 6], [3], [7], [5]] = [2, 1, 6, 4, 0, 3, 7, 5] := rfl
  have step1 : afterEvent [[2], [1], [0, 4], [6], [3, 7], [5]] = [2, 1, 4, 0, 6, 7, 3, 5] := rfl
  have step2 : afterEvent [[2], [1], [0], [4, 6], [3, 7], [5]] = [2, 1, 0, 6, 4, 7, 3, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked285, checked293, checked280, out294, List.append_assoc]

def out305 : List Schedule := [] ++ (out295.map ([[1], [4], [0, 2, 6], [7], [3], [5]] :: ·) ++
  out296.map ([[1, 4], [0], [2], [6, 7], [3], [5]] :: ·) ++
  out297.map ([[1, 4], [0, 2, 6, 7], [3], [5]] :: ·) ++
  out298.map ([[1, 4], [0], [2], [6], [7], [3, 5]] :: ·) ++
  out299.map ([[1, 4], [0, 2, 6], [7], [3, 5]] :: ·) ++
  out300.map ([[1], [4], [0], [2], [6, 7], [3, 5]] :: ·) ++
  out301.map ([[1, 4], [0, 2], [6, 7], [3, 5]] :: ·) ++
  out302.map ([[1, 4], [0], [2, 6, 7], [3, 5]] :: ·) ++
  out303.map ([[1], [4], [0, 2, 6, 7], [3, 5]] :: ·) ++
  out304.map ([[1, 4], [0, 2, 6, 7], [3, 5]] :: ·) ++ [])

theorem checked305 : fastSearch 2 11 [1, 4, 0, 2, 6, 7, 3, 5] = out305 := by
  rewrite [fastSearch_step, next305]
  have terminal : [1, 4, 0, 2, 6, 7, 3, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [4], [0, 2, 6], [7], [3], [5]] = [1, 4, 6, 2, 0, 7, 3, 5] := rfl
  have step1 : afterEvent [[1, 4], [0], [2], [6, 7], [3], [5]] = [4, 1, 0, 2, 7, 6, 3, 5] := rfl
  have step2 : afterEvent [[1, 4], [0, 2, 6, 7], [3], [5]] = [4, 1, 7, 6, 2, 0, 3, 5] := rfl
  have step3 : afterEvent [[1, 4], [0], [2], [6], [7], [3, 5]] = [4, 1, 0, 2, 6, 7, 5, 3] := rfl
  have step4 : afterEvent [[1, 4], [0, 2, 6], [7], [3, 5]] = [4, 1, 6, 2, 0, 7, 5, 3] := rfl
  have step5 : afterEvent [[1], [4], [0], [2], [6, 7], [3, 5]] = [1, 4, 0, 2, 7, 6, 5, 3] := rfl
  have step6 : afterEvent [[1, 4], [0, 2], [6, 7], [3, 5]] = [4, 1, 2, 0, 7, 6, 5, 3] := rfl
  have step7 : afterEvent [[1, 4], [0], [2, 6, 7], [3, 5]] = [4, 1, 0, 7, 6, 2, 5, 3] := rfl
  have step8 : afterEvent [[1], [4], [0, 2, 6, 7], [3, 5]] = [1, 4, 7, 6, 2, 0, 5, 3] := rfl
  have step9 : afterEvent [[1, 4], [0, 2, 6, 7], [3, 5]] = [4, 1, 7, 6, 2, 0, 5, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked295, checked296, checked297, checked298, checked299, checked300, checked301, checked302, checked303, checked304, out305, List.append_assoc]

def out306 : List Schedule := [] ++ (out305.map ([[1], [0, 4], [2], [6], [3, 7], [5]] :: ·) ++ [])

theorem checked306 : fastSearch 2 12 [1, 0, 4, 2, 6, 3, 7, 5] = out306 := by
  rewrite [fastSearch_step, next306]
  have terminal : [1, 0, 4, 2, 6, 3, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 4], [2], [6], [3, 7], [5]] = [1, 4, 0, 2, 6, 7, 3, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0]
  simp only [checked305, out306, List.append_assoc]

def out310 : List Schedule := [] ++ (out307.map ([[0, 4], [2], [1, 6], [3], [7], [5]] :: ·) ++
  out308.map ([[0, 4], [2], [1], [6], [3, 7], [5]] :: ·) ++
  out309.map ([[0], [4], [2], [1, 6], [3, 7], [5]] :: ·) ++ [])

theorem checked310 : fastSearch 2 12 [0, 4, 2, 1, 6, 3, 7, 5] = out310 := by
  rewrite [fastSearch_step, next310]
  have terminal : [0, 4, 2, 1, 6, 3, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 4], [2], [1, 6], [3], [7], [5]] = [4, 0, 2, 6, 1, 3, 7, 5] := rfl
  have step1 : afterEvent [[0, 4], [2], [1], [6], [3, 7], [5]] = [4, 0, 2, 1, 6, 7, 3, 5] := rfl
  have step2 : afterEvent [[0], [4], [2], [1, 6], [3, 7], [5]] = [0, 4, 2, 6, 1, 7, 3, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked307, checked308, checked309, out310, List.append_assoc]

def out312 : List Schedule := [] ++ (out244.map ([[0], [1, 2, 4], [3], [6], [5], [7]] :: ·) ++
  out263.map ([[0, 1], [2], [4], [3, 6], [5], [7]] :: ·) ++
  out264.map ([[0, 1, 2, 4], [3, 6], [5], [7]] :: ·) ++
  out214.map ([[0, 1], [2], [4], [3], [6], [5, 7]] :: ·) ++
  out265.map ([[0, 1, 2, 4], [3], [6], [5, 7]] :: ·) ++
  out284.map ([[0], [1], [2], [4], [3, 6], [5, 7]] :: ·) ++
  out294.map ([[0, 1, 2], [4], [3, 6], [5, 7]] :: ·) ++
  out306.map ([[0, 1], [2, 4], [3, 6], [5, 7]] :: ·) ++
  out310.map ([[0], [1, 2, 4], [3, 6], [5, 7]] :: ·) ++
  out311.map ([[0, 1, 2, 4], [3, 6], [5, 7]] :: ·) ++ [])

theorem checked312 : fastSearch 2 13 [0, 1, 2, 4, 3, 6, 5, 7] = out312 := by
  rewrite [fastSearch_step, next312]
  have terminal : [0, 1, 2, 4, 3, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [1, 2, 4], [3], [6], [5], [7]] = [0, 4, 2, 1, 3, 6, 5, 7] := rfl
  have step1 : afterEvent [[0, 1], [2], [4], [3, 6], [5], [7]] = [1, 0, 2, 4, 6, 3, 5, 7] := rfl
  have step2 : afterEvent [[0, 1, 2, 4], [3, 6], [5], [7]] = [4, 2, 1, 0, 6, 3, 5, 7] := rfl
  have step3 : afterEvent [[0, 1], [2], [4], [3], [6], [5, 7]] = [1, 0, 2, 4, 3, 6, 7, 5] := rfl
  have step4 : afterEvent [[0, 1, 2, 4], [3], [6], [5, 7]] = [4, 2, 1, 0, 3, 6, 7, 5] := rfl
  have step5 : afterEvent [[0], [1], [2], [4], [3, 6], [5, 7]] = [0, 1, 2, 4, 6, 3, 7, 5] := rfl
  have step6 : afterEvent [[0, 1, 2], [4], [3, 6], [5, 7]] = [2, 1, 0, 4, 6, 3, 7, 5] := rfl
  have step7 : afterEvent [[0, 1], [2, 4], [3, 6], [5, 7]] = [1, 0, 4, 2, 6, 3, 7, 5] := rfl
  have step8 : afterEvent [[0], [1, 2, 4], [3, 6], [5, 7]] = [0, 4, 2, 1, 6, 3, 7, 5] := rfl
  have step9 : afterEvent [[0, 1, 2, 4], [3, 6], [5, 7]] = [4, 2, 1, 0, 6, 3, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked244, checked263, checked264, checked214, checked265, checked284, checked294, checked306, checked310, checked311, out312, List.append_assoc]

def out324 : List Schedule := [] ++ (out313.map ([[2], [4], [1, 6], [0, 3], [5], [7]] :: ·) ++
  out314.map ([[2], [4], [1, 6], [0], [3, 5], [7]] :: ·) ++
  out315.map ([[2], [4], [1], [6], [0, 3, 5], [7]] :: ·) ++
  out316.map ([[2, 4], [1], [6], [0, 3, 5], [7]] :: ·) ++
  out317.map ([[2], [4], [1, 6], [0], [3], [5, 7]] :: ·) ++
  out318.map ([[2], [4], [1], [6], [0, 3], [5, 7]] :: ·) ++
  out319.map ([[2, 4], [1, 6], [0, 3], [5, 7]] :: ·) ++
  out320.map ([[2], [4], [1], [6], [0], [3, 5, 7]] :: ·) ++
  out321.map ([[2, 4], [1], [6], [0], [3, 5, 7]] :: ·) ++
  out322.map ([[2, 4], [1], [6], [0, 3, 5, 7]] :: ·) ++
  out323.map ([[2, 4], [1, 6], [0, 3, 5, 7]] :: ·) ++ [])

theorem checked324 : fastSearch 2 11 [2, 4, 1, 6, 0, 3, 5, 7] = out324 := by
  rewrite [fastSearch_step, next324]
  have terminal : [2, 4, 1, 6, 0, 3, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [4], [1, 6], [0, 3], [5], [7]] = [2, 4, 6, 1, 3, 0, 5, 7] := rfl
  have step1 : afterEvent [[2], [4], [1, 6], [0], [3, 5], [7]] = [2, 4, 6, 1, 0, 5, 3, 7] := rfl
  have step2 : afterEvent [[2], [4], [1], [6], [0, 3, 5], [7]] = [2, 4, 1, 6, 5, 3, 0, 7] := rfl
  have step3 : afterEvent [[2, 4], [1], [6], [0, 3, 5], [7]] = [4, 2, 1, 6, 5, 3, 0, 7] := rfl
  have step4 : afterEvent [[2], [4], [1, 6], [0], [3], [5, 7]] = [2, 4, 6, 1, 0, 3, 7, 5] := rfl
  have step5 : afterEvent [[2], [4], [1], [6], [0, 3], [5, 7]] = [2, 4, 1, 6, 3, 0, 7, 5] := rfl
  have step6 : afterEvent [[2, 4], [1, 6], [0, 3], [5, 7]] = [4, 2, 6, 1, 3, 0, 7, 5] := rfl
  have step7 : afterEvent [[2], [4], [1], [6], [0], [3, 5, 7]] = [2, 4, 1, 6, 0, 7, 5, 3] := rfl
  have step8 : afterEvent [[2, 4], [1], [6], [0], [3, 5, 7]] = [4, 2, 1, 6, 0, 7, 5, 3] := rfl
  have step9 : afterEvent [[2, 4], [1], [6], [0, 3, 5, 7]] = [4, 2, 1, 6, 7, 5, 3, 0] := rfl
  have step10 : afterEvent [[2, 4], [1, 6], [0, 3, 5, 7]] = [4, 2, 6, 1, 7, 5, 3, 0] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked313, checked314, checked315, checked316, checked317, checked318, checked319, checked320, checked321, checked322, checked323, out324, List.append_assoc]

def out333 : List Schedule := [] ++ (out326.map ([[2], [1, 4, 6], [0], [5], [3], [7]] :: ·) ++
  out327.map ([[2], [1, 4], [6], [0, 5], [3], [7]] :: ·) ++
  out328.map ([[2], [1], [4, 6], [0, 5], [3], [7]] :: ·) ++
  out329.map ([[2], [1, 4], [6], [0], [5], [3, 7]] :: ·) ++
  out330.map ([[2], [1], [4, 6], [0], [5], [3, 7]] :: ·) ++
  out331.map ([[2], [1], [4], [6], [0, 5], [3, 7]] :: ·) ++
  out332.map ([[2], [1, 4, 6], [0, 5], [3, 7]] :: ·) ++ [])

theorem checked333 : fastSearch 2 11 [2, 1, 4, 6, 0, 5, 3, 7] = out333 := by
  rewrite [fastSearch_step, next333]
  have terminal : [2, 1, 4, 6, 0, 5, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 4, 6], [0], [5], [3], [7]] = [2, 6, 4, 1, 0, 5, 3, 7] := rfl
  have step1 : afterEvent [[2], [1, 4], [6], [0, 5], [3], [7]] = [2, 4, 1, 6, 5, 0, 3, 7] := rfl
  have step2 : afterEvent [[2], [1], [4, 6], [0, 5], [3], [7]] = [2, 1, 6, 4, 5, 0, 3, 7] := rfl
  have step3 : afterEvent [[2], [1, 4], [6], [0], [5], [3, 7]] = [2, 4, 1, 6, 0, 5, 7, 3] := rfl
  have step4 : afterEvent [[2], [1], [4, 6], [0], [5], [3, 7]] = [2, 1, 6, 4, 0, 5, 7, 3] := rfl
  have step5 : afterEvent [[2], [1], [4], [6], [0, 5], [3, 7]] = [2, 1, 4, 6, 5, 0, 7, 3] := rfl
  have step6 : afterEvent [[2], [1, 4, 6], [0, 5], [3, 7]] = [2, 6, 4, 1, 5, 0, 7, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked326, checked327, checked328, checked329, checked330, checked331, checked332, out333, List.append_assoc]

def out340 : List Schedule := [] ++ (out335.map ([[2], [1, 4, 6], [0], [3], [7], [5]] :: ·) ++
  out318.map ([[2], [1, 4], [6], [0, 3], [7], [5]] :: ·) ++
  out336.map ([[2], [1], [4, 6], [0, 3], [7], [5]] :: ·) ++
  out286.map ([[2], [1, 4], [6], [0], [3, 7], [5]] :: ·) ++
  out337.map ([[2], [1], [4, 6], [0], [3, 7], [5]] :: ·) ++
  out338.map ([[2], [1], [4], [6], [0, 3, 7], [5]] :: ·) ++
  out339.map ([[2], [1, 4, 6], [0, 3, 7], [5]] :: ·) ++ [])

theorem checked340 : fastSearch 2 11 [2, 1, 4, 6, 0, 3, 7, 5] = out340 := by
  rewrite [fastSearch_step, next340]
  have terminal : [2, 1, 4, 6, 0, 3, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 4, 6], [0], [3], [7], [5]] = [2, 6, 4, 1, 0, 3, 7, 5] := rfl
  have step1 : afterEvent [[2], [1, 4], [6], [0, 3], [7], [5]] = [2, 4, 1, 6, 3, 0, 7, 5] := rfl
  have step2 : afterEvent [[2], [1], [4, 6], [0, 3], [7], [5]] = [2, 1, 6, 4, 3, 0, 7, 5] := rfl
  have step3 : afterEvent [[2], [1, 4], [6], [0], [3, 7], [5]] = [2, 4, 1, 6, 0, 7, 3, 5] := rfl
  have step4 : afterEvent [[2], [1], [4, 6], [0], [3, 7], [5]] = [2, 1, 6, 4, 0, 7, 3, 5] := rfl
  have step5 : afterEvent [[2], [1], [4], [6], [0, 3, 7], [5]] = [2, 1, 4, 6, 7, 3, 0, 5] := rfl
  have step6 : afterEvent [[2], [1, 4, 6], [0, 3, 7], [5]] = [2, 6, 4, 1, 7, 3, 0, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked335, checked318, checked336, checked286, checked337, checked338, checked339, out340, List.append_assoc]

def out343 : List Schedule := [] ++ (out324.map ([[2], [1, 4], [0, 6], [3], [5], [7]] :: ·) ++
  out325.map ([[2], [1, 4], [0], [6], [3, 5], [7]] :: ·) ++
  out333.map ([[2], [1], [4], [0, 6], [3, 5], [7]] :: ·) ++
  out334.map ([[2], [1, 4], [0], [6], [3], [5, 7]] :: ·) ++
  out340.map ([[2], [1], [4], [0, 6], [3], [5, 7]] :: ·) ++
  out341.map ([[2], [1], [4], [0], [6], [3, 5, 7]] :: ·) ++
  out342.map ([[2], [1, 4], [0, 6], [3, 5, 7]] :: ·) ++ [])

theorem checked343 : fastSearch 2 12 [2, 1, 4, 0, 6, 3, 5, 7] = out343 := by
  rewrite [fastSearch_step, next343]
  have terminal : [2, 1, 4, 0, 6, 3, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 4], [0, 6], [3], [5], [7]] = [2, 4, 1, 6, 0, 3, 5, 7] := rfl
  have step1 : afterEvent [[2], [1, 4], [0], [6], [3, 5], [7]] = [2, 4, 1, 0, 6, 5, 3, 7] := rfl
  have step2 : afterEvent [[2], [1], [4], [0, 6], [3, 5], [7]] = [2, 1, 4, 6, 0, 5, 3, 7] := rfl
  have step3 : afterEvent [[2], [1, 4], [0], [6], [3], [5, 7]] = [2, 4, 1, 0, 6, 3, 7, 5] := rfl
  have step4 : afterEvent [[2], [1], [4], [0, 6], [3], [5, 7]] = [2, 1, 4, 6, 0, 3, 7, 5] := rfl
  have step5 : afterEvent [[2], [1], [4], [0], [6], [3, 5, 7]] = [2, 1, 4, 0, 6, 7, 5, 3] := rfl
  have step6 : afterEvent [[2], [1, 4], [0, 6], [3, 5, 7]] = [2, 4, 1, 6, 0, 7, 5, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked324, checked325, checked333, checked334, checked340, checked341, checked342, out343, List.append_assoc]

def out349 : List Schedule := [] ++ (out344.map ([[2], [1, 4], [0, 3], [6], [7], [5]] :: ·) ++
  out334.map ([[2], [1, 4], [0], [3, 6], [7], [5]] :: ·) ++
  out345.map ([[2], [1], [4], [0, 3, 6], [7], [5]] :: ·) ++
  out346.map ([[2], [1, 4], [0], [3], [6, 7], [5]] :: ·) ++
  out347.map ([[2], [1], [4], [0, 3], [6, 7], [5]] :: ·) ++
  out348.map ([[2], [1], [4], [0], [3, 6, 7], [5]] :: ·) ++ [])

theorem checked349 : fastSearch 2 12 [2, 1, 4, 0, 3, 6, 7, 5] = out349 := by
  rewrite [fastSearch_step, next349]
  have terminal : [2, 1, 4, 0, 3, 6, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 4], [0, 3], [6], [7], [5]] = [2, 4, 1, 3, 0, 6, 7, 5] := rfl
  have step1 : afterEvent [[2], [1, 4], [0], [3, 6], [7], [5]] = [2, 4, 1, 0, 6, 3, 7, 5] := rfl
  have step2 : afterEvent [[2], [1], [4], [0, 3, 6], [7], [5]] = [2, 1, 4, 6, 3, 0, 7, 5] := rfl
  have step3 : afterEvent [[2], [1, 4], [0], [3], [6, 7], [5]] = [2, 4, 1, 0, 3, 7, 6, 5] := rfl
  have step4 : afterEvent [[2], [1], [4], [0, 3], [6, 7], [5]] = [2, 1, 4, 3, 0, 7, 6, 5] := rfl
  have step5 : afterEvent [[2], [1], [4], [0], [3, 6, 7], [5]] = [2, 1, 4, 0, 7, 6, 3, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5]
  simp only [checked344, checked334, checked345, checked346, checked347, checked348, out349, List.append_assoc]

def out350 : List Schedule := [] ++ (out343.map ([[2], [1], [0, 4], [3, 6], [5], [7]] :: ·) ++
  out349.map ([[2], [1], [0, 4], [3], [6], [5, 7]] :: ·) ++
  out294.map ([[2], [1], [0], [4], [3, 6], [5, 7]] :: ·) ++ [])

theorem checked350 : fastSearch 2 13 [2, 1, 0, 4, 3, 6, 5, 7] = out350 := by
  rewrite [fastSearch_step, next350]
  have terminal : [2, 1, 0, 4, 3, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0, 4], [3, 6], [5], [7]] = [2, 1, 4, 0, 6, 3, 5, 7] := rfl
  have step1 : afterEvent [[2], [1], [0, 4], [3], [6], [5, 7]] = [2, 1, 4, 0, 3, 6, 7, 5] := rfl
  have step2 : afterEvent [[2], [1], [0], [4], [3, 6], [5, 7]] = [2, 1, 0, 4, 6, 3, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked343, checked349, checked294, out350, List.append_assoc]

def out361 : List Schedule := [] ++ (out354.map ([[1, 6], [2], [0, 3], [5], [4], [7]] :: ·) ++
  out355.map ([[1, 6], [2], [0], [3, 5], [4], [7]] :: ·) ++
  out356.map ([[1], [6], [2], [0, 3, 5], [4], [7]] :: ·) ++
  out357.map ([[1, 6], [2], [0], [3], [5], [4, 7]] :: ·) ++
  out358.map ([[1], [6], [2], [0, 3], [5], [4, 7]] :: ·) ++
  out359.map ([[1], [6], [2], [0], [3, 5], [4, 7]] :: ·) ++
  out360.map ([[1, 6], [2], [0, 3, 5], [4, 7]] :: ·) ++ [])

theorem checked361 : fastSearch 2 11 [1, 6, 2, 0, 3, 5, 4, 7] = out361 := by
  rewrite [fastSearch_step, next361]
  have terminal : [1, 6, 2, 0, 3, 5, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 6], [2], [0, 3], [5], [4], [7]] = [6, 1, 2, 3, 0, 5, 4, 7] := rfl
  have step1 : afterEvent [[1, 6], [2], [0], [3, 5], [4], [7]] = [6, 1, 2, 0, 5, 3, 4, 7] := rfl
  have step2 : afterEvent [[1], [6], [2], [0, 3, 5], [4], [7]] = [1, 6, 2, 5, 3, 0, 4, 7] := rfl
  have step3 : afterEvent [[1, 6], [2], [0], [3], [5], [4, 7]] = [6, 1, 2, 0, 3, 5, 7, 4] := rfl
  have step4 : afterEvent [[1], [6], [2], [0, 3], [5], [4, 7]] = [1, 6, 2, 3, 0, 5, 7, 4] := rfl
  have step5 : afterEvent [[1], [6], [2], [0], [3, 5], [4, 7]] = [1, 6, 2, 0, 5, 3, 7, 4] := rfl
  have step6 : afterEvent [[1, 6], [2], [0, 3, 5], [4, 7]] = [6, 1, 2, 5, 3, 0, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked354, checked355, checked356, checked357, checked358, checked359, checked360, out361, List.append_assoc]

def out364 : List Schedule := [] ++ (out361.map ([[1], [0, 2, 6], [3], [5], [4], [7]] :: ·) ++
  out362.map ([[1], [0], [2], [6], [3, 5], [4, 7]] :: ·) ++
  out363.map ([[1], [0, 2, 6], [3, 5], [4, 7]] :: ·) ++ [])

theorem checked364 : fastSearch 2 12 [1, 0, 2, 6, 3, 5, 4, 7] = out364 := by
  rewrite [fastSearch_step, next364]
  have terminal : [1, 0, 2, 6, 3, 5, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 6], [3], [5], [4], [7]] = [1, 6, 2, 0, 3, 5, 4, 7] := rfl
  have step1 : afterEvent [[1], [0], [2], [6], [3, 5], [4, 7]] = [1, 0, 2, 6, 5, 3, 7, 4] := rfl
  have step2 : afterEvent [[1], [0, 2, 6], [3, 5], [4, 7]] = [1, 6, 2, 0, 5, 3, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked361, checked362, checked363, out364, List.append_assoc]

def out378 : List Schedule := [] ++ (out368.map ([[0], [1, 2, 6], [3], [5], [7], [4]] :: ·) ++
  out362.map ([[0, 1], [2], [6], [3, 5], [7], [4]] :: ·) ++
  out369.map ([[0, 1, 2, 6], [3, 5], [7], [4]] :: ·) ++
  out370.map ([[0, 1], [2], [6], [3], [5, 7], [4]] :: ·) ++
  out371.map ([[0, 1, 2, 6], [3], [5, 7], [4]] :: ·) ++
  out372.map ([[0], [1], [2], [6], [3, 5, 7], [4]] :: ·) ++
  out373.map ([[0], [1, 2], [6], [3, 5, 7], [4]] :: ·) ++
  out374.map ([[0, 1, 2], [6], [3, 5, 7], [4]] :: ·) ++
  out375.map ([[0], [1], [2, 6], [3, 5, 7], [4]] :: ·) ++
  out376.map ([[0], [1, 2, 6], [3, 5, 7], [4]] :: ·) ++
  out377.map ([[0, 1, 2, 6], [3, 5, 7], [4]] :: ·) ++ [])

theorem checked378 : fastSearch 2 12 [0, 1, 2, 6, 3, 5, 7, 4] = out378 := by
  rewrite [fastSearch_step, next378]
  have terminal : [0, 1, 2, 6, 3, 5, 7, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [1, 2, 6], [3], [5], [7], [4]] = [0, 6, 2, 1, 3, 5, 7, 4] := rfl
  have step1 : afterEvent [[0, 1], [2], [6], [3, 5], [7], [4]] = [1, 0, 2, 6, 5, 3, 7, 4] := rfl
  have step2 : afterEvent [[0, 1, 2, 6], [3, 5], [7], [4]] = [6, 2, 1, 0, 5, 3, 7, 4] := rfl
  have step3 : afterEvent [[0, 1], [2], [6], [3], [5, 7], [4]] = [1, 0, 2, 6, 3, 7, 5, 4] := rfl
  have step4 : afterEvent [[0, 1, 2, 6], [3], [5, 7], [4]] = [6, 2, 1, 0, 3, 7, 5, 4] := rfl
  have step5 : afterEvent [[0], [1], [2], [6], [3, 5, 7], [4]] = [0, 1, 2, 6, 7, 5, 3, 4] := rfl
  have step6 : afterEvent [[0], [1, 2], [6], [3, 5, 7], [4]] = [0, 2, 1, 6, 7, 5, 3, 4] := rfl
  have step7 : afterEvent [[0, 1, 2], [6], [3, 5, 7], [4]] = [2, 1, 0, 6, 7, 5, 3, 4] := rfl
  have step8 : afterEvent [[0], [1], [2, 6], [3, 5, 7], [4]] = [0, 1, 6, 2, 7, 5, 3, 4] := rfl
  have step9 : afterEvent [[0], [1, 2, 6], [3, 5, 7], [4]] = [0, 6, 2, 1, 7, 5, 3, 4] := rfl
  have step10 : afterEvent [[0, 1, 2, 6], [3, 5, 7], [4]] = [6, 2, 1, 0, 7, 5, 3, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked368, checked362, checked369, checked370, checked371, checked372, checked373, checked374, checked375, checked376, checked377, out378, List.append_assoc]

def out381 : List Schedule := [] ++ (out379.map ([[2], [1], [0, 6], [3, 5], [7], [4]] :: ·) ++
  out380.map ([[2], [1], [0, 6], [3], [5, 7], [4]] :: ·) ++
  out374.map ([[2], [1], [0], [6], [3, 5, 7], [4]] :: ·) ++ [])

theorem checked381 : fastSearch 2 12 [2, 1, 0, 6, 3, 5, 7, 4] = out381 := by
  rewrite [fastSearch_step, next381]
  have terminal : [2, 1, 0, 6, 3, 5, 7, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0, 6], [3, 5], [7], [4]] = [2, 1, 6, 0, 5, 3, 7, 4] := rfl
  have step1 : afterEvent [[2], [1], [0, 6], [3], [5, 7], [4]] = [2, 1, 6, 0, 3, 7, 5, 4] := rfl
  have step2 : afterEvent [[2], [1], [0], [6], [3, 5, 7], [4]] = [2, 1, 0, 6, 7, 5, 3, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked379, checked380, checked374, out381, List.append_assoc]

def out385 : List Schedule := [] ++ (out30.map ([[0], [1, 2, 3], [6], [5], [4], [7]] :: ·) ++
  out364.map ([[0, 1], [2], [3, 6], [5], [4], [7]] :: ·) ++
  out365.map ([[0, 1, 2, 3, 6], [5], [4], [7]] :: ·) ++
  out366.map ([[0, 1], [2], [3], [6], [5], [4, 7]] :: ·) ++
  out367.map ([[0, 1, 2, 3], [6], [5], [4, 7]] :: ·) ++
  out378.map ([[0], [1], [2], [3, 6], [5], [4, 7]] :: ·) ++
  out381.map ([[0, 1, 2], [3, 6], [5], [4, 7]] :: ·) ++
  out382.map ([[0, 1], [2, 3, 6], [5], [4, 7]] :: ·) ++
  out383.map ([[0], [1, 2, 3, 6], [5], [4, 7]] :: ·) ++
  out384.map ([[0, 1, 2, 3, 6], [5], [4, 7]] :: ·) ++ [])

theorem checked385 : fastSearch 2 13 [0, 1, 2, 3, 6, 5, 4, 7] = out385 := by
  rewrite [fastSearch_step, next385]
  have terminal : [0, 1, 2, 3, 6, 5, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [1, 2, 3], [6], [5], [4], [7]] = [0, 3, 2, 1, 6, 5, 4, 7] := rfl
  have step1 : afterEvent [[0, 1], [2], [3, 6], [5], [4], [7]] = [1, 0, 2, 6, 3, 5, 4, 7] := rfl
  have step2 : afterEvent [[0, 1, 2, 3, 6], [5], [4], [7]] = [6, 3, 2, 1, 0, 5, 4, 7] := rfl
  have step3 : afterEvent [[0, 1], [2], [3], [6], [5], [4, 7]] = [1, 0, 2, 3, 6, 5, 7, 4] := rfl
  have step4 : afterEvent [[0, 1, 2, 3], [6], [5], [4, 7]] = [3, 2, 1, 0, 6, 5, 7, 4] := rfl
  have step5 : afterEvent [[0], [1], [2], [3, 6], [5], [4, 7]] = [0, 1, 2, 6, 3, 5, 7, 4] := rfl
  have step6 : afterEvent [[0, 1, 2], [3, 6], [5], [4, 7]] = [2, 1, 0, 6, 3, 5, 7, 4] := rfl
  have step7 : afterEvent [[0, 1], [2, 3, 6], [5], [4, 7]] = [1, 0, 6, 3, 2, 5, 7, 4] := rfl
  have step8 : afterEvent [[0], [1, 2, 3, 6], [5], [4, 7]] = [0, 6, 3, 2, 1, 5, 7, 4] := rfl
  have step9 : afterEvent [[0, 1, 2, 3, 6], [5], [4, 7]] = [6, 3, 2, 1, 0, 5, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked30, checked364, checked365, checked366, checked367, checked378, checked381, checked382, checked383, checked384, out385, List.append_assoc]

def out390 : List Schedule := [] ++ (out387.map ([[2], [0, 6], [3], [1, 5], [4], [7]] :: ·) ++
  out388.map ([[2], [0, 6], [3], [1], [5], [4, 7]] :: ·) ++
  out389.map ([[2], [0], [6], [3], [1, 5], [4, 7]] :: ·) ++ [])

theorem checked390 : fastSearch 2 12 [2, 0, 6, 3, 1, 5, 4, 7] = out390 := by
  rewrite [fastSearch_step, next390]
  have terminal : [2, 0, 6, 3, 1, 5, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 6], [3], [1, 5], [4], [7]] = [2, 6, 0, 3, 5, 1, 4, 7] := rfl
  have step1 : afterEvent [[2], [0, 6], [3], [1], [5], [4, 7]] = [2, 6, 0, 3, 1, 5, 7, 4] := rfl
  have step2 : afterEvent [[2], [0], [6], [3], [1, 5], [4, 7]] = [2, 0, 6, 3, 5, 1, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked387, checked388, checked389, out390, List.append_assoc]

def out395 : List Schedule := [] ++ (out392.map ([[0], [2], [1, 6], [3, 5], [7], [4]] :: ·) ++
  out393.map ([[0], [2], [1, 6], [3], [5, 7], [4]] :: ·) ++
  out373.map ([[0], [2], [1], [6], [3, 5, 7], [4]] :: ·) ++
  out394.map ([[0, 2], [1], [6], [3, 5, 7], [4]] :: ·) ++ [])

theorem checked395 : fastSearch 2 12 [0, 2, 1, 6, 3, 5, 7, 4] = out395 := by
  rewrite [fastSearch_step, next395]
  have terminal : [0, 2, 1, 6, 3, 5, 7, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [2], [1, 6], [3, 5], [7], [4]] = [0, 2, 6, 1, 5, 3, 7, 4] := rfl
  have step1 : afterEvent [[0], [2], [1, 6], [3], [5, 7], [4]] = [0, 2, 6, 1, 3, 7, 5, 4] := rfl
  have step2 : afterEvent [[0], [2], [1], [6], [3, 5, 7], [4]] = [0, 2, 1, 6, 7, 5, 3, 4] := rfl
  have step3 : afterEvent [[0, 2], [1], [6], [3, 5, 7], [4]] = [2, 0, 1, 6, 7, 5, 3, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked392, checked393, checked373, checked394, out395, List.append_assoc]

def out396 : List Schedule := [] ++ (out386.map ([[0], [2], [1, 3, 6], [5], [4], [7]] :: ·) ++
  out390.map ([[0, 2], [1, 3, 6], [5], [4], [7]] :: ·) ++
  out391.map ([[0], [2], [1, 3], [6], [5], [4, 7]] :: ·) ++
  out395.map ([[0], [2], [1], [3, 6], [5], [4, 7]] :: ·) ++ [])

theorem checked396 : fastSearch 2 13 [0, 2, 1, 3, 6, 5, 4, 7] = out396 := by
  rewrite [fastSearch_step, next396]
  have terminal : [0, 2, 1, 3, 6, 5, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [2], [1, 3, 6], [5], [4], [7]] = [0, 2, 6, 3, 1, 5, 4, 7] := rfl
  have step1 : afterEvent [[0, 2], [1, 3, 6], [5], [4], [7]] = [2, 0, 6, 3, 1, 5, 4, 7] := rfl
  have step2 : afterEvent [[0], [2], [1, 3], [6], [5], [4, 7]] = [0, 2, 3, 1, 6, 5, 7, 4] := rfl
  have step3 : afterEvent [[0], [2], [1], [3, 6], [5], [4, 7]] = [0, 2, 1, 6, 3, 5, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked386, checked390, checked391, checked395, out396, List.append_assoc]

def out399 : List Schedule := [] ++ (out397.map ([[2], [1], [0, 3, 6], [5], [4], [7]] :: ·) ++
  out398.map ([[2], [1], [0, 3], [6], [5], [4, 7]] :: ·) ++
  out381.map ([[2], [1], [0], [3, 6], [5], [4, 7]] :: ·) ++ [])

theorem checked399 : fastSearch 2 13 [2, 1, 0, 3, 6, 5, 4, 7] = out399 := by
  rewrite [fastSearch_step, next399]
  have terminal : [2, 1, 0, 3, 6, 5, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0, 3, 6], [5], [4], [7]] = [2, 1, 6, 3, 0, 5, 4, 7] := rfl
  have step1 : afterEvent [[2], [1], [0, 3], [6], [5], [4, 7]] = [2, 1, 3, 0, 6, 5, 7, 4] := rfl
  have step2 : afterEvent [[2], [1], [0], [3, 6], [5], [4, 7]] = [2, 1, 0, 6, 3, 5, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked397, checked398, checked381, out399, List.append_assoc]

def out406 : List Schedule := [] ++ (out403.map ([[0], [3], [1, 2, 6], [5], [7], [4]] :: ·) ++
  out404.map ([[0, 3], [1], [2], [6], [5, 7], [4]] :: ·) ++
  out405.map ([[0, 3], [1, 2, 6], [5, 7], [4]] :: ·) ++ [])

theorem checked406 : fastSearch 2 12 [0, 3, 1, 2, 6, 5, 7, 4] = out406 := by
  rewrite [fastSearch_step, next406]
  have terminal : [0, 3, 1, 2, 6, 5, 7, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [3], [1, 2, 6], [5], [7], [4]] = [0, 3, 6, 2, 1, 5, 7, 4] := rfl
  have step1 : afterEvent [[0, 3], [1], [2], [6], [5, 7], [4]] = [3, 0, 1, 2, 6, 7, 5, 4] := rfl
  have step2 : afterEvent [[0, 3], [1, 2, 6], [5, 7], [4]] = [3, 0, 6, 2, 1, 7, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked403, checked404, checked405, out406, List.append_assoc]

def out407 : List Schedule := [] ++ (out400.map ([[0, 1, 3], [2], [6], [5], [4], [7]] :: ·) ++
  out401.map ([[0, 1, 3], [2, 6], [5], [4], [7]] :: ·) ++
  out402.map ([[0, 1], [3], [2], [6], [5], [4, 7]] :: ·) ++
  out406.map ([[0], [1, 3], [2], [6], [5], [4, 7]] :: ·) ++ [])

theorem checked407 : fastSearch 2 13 [0, 1, 3, 2, 6, 5, 4, 7] = out407 := by
  rewrite [fastSearch_step, next407]
  have terminal : [0, 1, 3, 2, 6, 5, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 3], [2], [6], [5], [4], [7]] = [3, 1, 0, 2, 6, 5, 4, 7] := rfl
  have step1 : afterEvent [[0, 1, 3], [2, 6], [5], [4], [7]] = [3, 1, 0, 6, 2, 5, 4, 7] := rfl
  have step2 : afterEvent [[0, 1], [3], [2], [6], [5], [4, 7]] = [1, 0, 3, 2, 6, 5, 7, 4] := rfl
  have step3 : afterEvent [[0], [1, 3], [2], [6], [5], [4, 7]] = [0, 3, 1, 2, 6, 5, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked400, checked401, checked402, checked406, out407, List.append_assoc]

def out421 : List Schedule := [] ++ (out416.map ([[1, 3], [2], [0, 4], [5], [7], [6]] :: ·) ++
  out91.map ([[1, 3], [2], [0], [4, 5], [7], [6]] :: ·) ++
  out417.map ([[1], [3], [2], [0, 4, 5], [7], [6]] :: ·) ++
  out418.map ([[1, 3], [2], [0], [4], [5, 7], [6]] :: ·) ++
  out419.map ([[1], [3], [2], [0, 4], [5, 7], [6]] :: ·) ++
  out420.map ([[1], [3], [2], [0], [4, 5, 7], [6]] :: ·) ++ [])

theorem checked421 : fastSearch 2 12 [1, 3, 2, 0, 4, 5, 7, 6] = out421 := by
  rewrite [fastSearch_step, next421]
  have terminal : [1, 3, 2, 0, 4, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [2], [0, 4], [5], [7], [6]] = [3, 1, 2, 4, 0, 5, 7, 6] := rfl
  have step1 : afterEvent [[1, 3], [2], [0], [4, 5], [7], [6]] = [3, 1, 2, 0, 5, 4, 7, 6] := rfl
  have step2 : afterEvent [[1], [3], [2], [0, 4, 5], [7], [6]] = [1, 3, 2, 5, 4, 0, 7, 6] := rfl
  have step3 : afterEvent [[1, 3], [2], [0], [4], [5, 7], [6]] = [3, 1, 2, 0, 4, 7, 5, 6] := rfl
  have step4 : afterEvent [[1], [3], [2], [0, 4], [5, 7], [6]] = [1, 3, 2, 4, 0, 7, 5, 6] := rfl
  have step5 : afterEvent [[1], [3], [2], [0], [4, 5, 7], [6]] = [1, 3, 2, 0, 7, 5, 4, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5]
  simp only [checked416, checked91, checked417, checked418, checked419, checked420, out421, List.append_assoc]

def out431 : List Schedule := [] ++ (out424.map ([[1, 4], [2], [0, 3], [7], [5], [6]] :: ·) ++
  out425.map ([[1, 4], [2], [0], [3, 7], [5], [6]] :: ·) ++
  out426.map ([[1], [4], [2], [0, 3, 7], [5], [6]] :: ·) ++
  out427.map ([[1, 4], [2], [0], [3], [7], [5, 6]] :: ·) ++
  out428.map ([[1], [4], [2], [0, 3], [7], [5, 6]] :: ·) ++
  out429.map ([[1], [4], [2], [0], [3, 7], [5, 6]] :: ·) ++
  out430.map ([[1, 4], [2], [0, 3, 7], [5, 6]] :: ·) ++ [])

theorem checked431 : fastSearch 2 11 [1, 4, 2, 0, 3, 7, 5, 6] = out431 := by
  rewrite [fastSearch_step, next431]
  have terminal : [1, 4, 2, 0, 3, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 4], [2], [0, 3], [7], [5], [6]] = [4, 1, 2, 3, 0, 7, 5, 6] := rfl
  have step1 : afterEvent [[1, 4], [2], [0], [3, 7], [5], [6]] = [4, 1, 2, 0, 7, 3, 5, 6] := rfl
  have step2 : afterEvent [[1], [4], [2], [0, 3, 7], [5], [6]] = [1, 4, 2, 7, 3, 0, 5, 6] := rfl
  have step3 : afterEvent [[1, 4], [2], [0], [3], [7], [5, 6]] = [4, 1, 2, 0, 3, 7, 6, 5] := rfl
  have step4 : afterEvent [[1], [4], [2], [0, 3], [7], [5, 6]] = [1, 4, 2, 3, 0, 7, 6, 5] := rfl
  have step5 : afterEvent [[1], [4], [2], [0], [3, 7], [5, 6]] = [1, 4, 2, 0, 7, 3, 6, 5] := rfl
  have step6 : afterEvent [[1, 4], [2], [0, 3, 7], [5, 6]] = [4, 1, 2, 7, 3, 0, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked424, checked425, checked426, checked427, checked428, checked429, checked430, out431, List.append_assoc]

def out434 : List Schedule := [] ++ (out431.map ([[1], [0, 2, 4], [3], [7], [5], [6]] :: ·) ++
  out432.map ([[1], [0], [2], [4], [3, 7], [5, 6]] :: ·) ++
  out433.map ([[1], [0, 2, 4], [3, 7], [5, 6]] :: ·) ++ [])

theorem checked434 : fastSearch 2 12 [1, 0, 2, 4, 3, 7, 5, 6] = out434 := by
  rewrite [fastSearch_step, next434]
  have terminal : [1, 0, 2, 4, 3, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 4], [3], [7], [5], [6]] = [1, 4, 2, 0, 3, 7, 5, 6] := rfl
  have step1 : afterEvent [[1], [0], [2], [4], [3, 7], [5, 6]] = [1, 0, 2, 4, 7, 3, 6, 5] := rfl
  have step2 : afterEvent [[1], [0, 2, 4], [3, 7], [5, 6]] = [1, 4, 2, 0, 7, 3, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked431, checked432, checked433, out434, List.append_assoc]

def out441 : List Schedule := [] ++ (out437.map ([[1], [2], [0, 3, 7], [5], [4], [6]] :: ·) ++
  out438.map ([[1, 2], [0, 3, 7], [5], [4], [6]] :: ·) ++
  out439.map ([[1], [2], [0, 3], [7], [5], [4, 6]] :: ·) ++
  out440.map ([[1], [2], [0], [3, 7], [5], [4, 6]] :: ·) ++ [])

theorem checked441 : fastSearch 2 12 [1, 2, 0, 3, 7, 5, 4, 6] = out441 := by
  rewrite [fastSearch_step, next441]
  have terminal : [1, 2, 0, 3, 7, 5, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [2], [0, 3, 7], [5], [4], [6]] = [1, 2, 7, 3, 0, 5, 4, 6] := rfl
  have step1 : afterEvent [[1, 2], [0, 3, 7], [5], [4], [6]] = [2, 1, 7, 3, 0, 5, 4, 6] := rfl
  have step2 : afterEvent [[1], [2], [0, 3], [7], [5], [4, 6]] = [1, 2, 3, 0, 7, 5, 6, 4] := rfl
  have step3 : afterEvent [[1], [2], [0], [3, 7], [5], [4, 6]] = [1, 2, 0, 7, 3, 5, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked437, checked438, checked439, checked440, out441, List.append_assoc]

def out447 : List Schedule := [] ++ (out421.map ([[1], [0, 2, 3], [4], [5], [7], [6]] :: ·) ++
  out144.map ([[1], [0], [2], [3, 4, 5], [7], [6]] :: ·) ++
  out422.map ([[1], [0, 2], [3, 4, 5], [7], [6]] :: ·) ++
  out423.map ([[1], [0, 2, 3, 4, 5], [7], [6]] :: ·) ++
  out434.map ([[1], [0], [2], [3, 4], [5, 7], [6]] :: ·) ++
  out435.map ([[1], [0, 2, 3, 4], [5, 7], [6]] :: ·) ++
  out436.map ([[1], [0], [2], [3], [4, 5, 7], [6]] :: ·) ++
  out441.map ([[1], [0, 2], [3], [4, 5, 7], [6]] :: ·) ++
  out442.map ([[1], [0], [2, 3], [4, 5, 7], [6]] :: ·) ++
  out443.map ([[1], [0, 2, 3], [4, 5, 7], [6]] :: ·) ++
  out444.map ([[1], [0, 2], [3, 4, 5, 7], [6]] :: ·) ++
  out445.map ([[1], [0], [2, 3, 4, 5, 7], [6]] :: ·) ++
  out446.map ([[1], [0, 2, 3, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked447 : fastSearch 2 13 [1, 0, 2, 3, 4, 5, 7, 6] = out447 := by
  rewrite [fastSearch_step, next447]
  have terminal : [1, 0, 2, 3, 4, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 3], [4], [5], [7], [6]] = [1, 3, 2, 0, 4, 5, 7, 6] := rfl
  have step1 : afterEvent [[1], [0], [2], [3, 4, 5], [7], [6]] = [1, 0, 2, 5, 4, 3, 7, 6] := rfl
  have step2 : afterEvent [[1], [0, 2], [3, 4, 5], [7], [6]] = [1, 2, 0, 5, 4, 3, 7, 6] := rfl
  have step3 : afterEvent [[1], [0, 2, 3, 4, 5], [7], [6]] = [1, 5, 4, 3, 2, 0, 7, 6] := rfl
  have step4 : afterEvent [[1], [0], [2], [3, 4], [5, 7], [6]] = [1, 0, 2, 4, 3, 7, 5, 6] := rfl
  have step5 : afterEvent [[1], [0, 2, 3, 4], [5, 7], [6]] = [1, 4, 3, 2, 0, 7, 5, 6] := rfl
  have step6 : afterEvent [[1], [0], [2], [3], [4, 5, 7], [6]] = [1, 0, 2, 3, 7, 5, 4, 6] := rfl
  have step7 : afterEvent [[1], [0, 2], [3], [4, 5, 7], [6]] = [1, 2, 0, 3, 7, 5, 4, 6] := rfl
  have step8 : afterEvent [[1], [0], [2, 3], [4, 5, 7], [6]] = [1, 0, 3, 2, 7, 5, 4, 6] := rfl
  have step9 : afterEvent [[1], [0, 2, 3], [4, 5, 7], [6]] = [1, 3, 2, 0, 7, 5, 4, 6] := rfl
  have step10 : afterEvent [[1], [0, 2], [3, 4, 5, 7], [6]] = [1, 2, 0, 7, 5, 4, 3, 6] := rfl
  have step11 : afterEvent [[1], [0], [2, 3, 4, 5, 7], [6]] = [1, 0, 7, 5, 4, 3, 2, 6] := rfl
  have step12 : afterEvent [[1], [0, 2, 3, 4, 5, 7], [6]] = [1, 7, 5, 4, 3, 2, 0, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12]
  simp only [checked421, checked144, checked422, checked423, checked434, checked435, checked436, checked441, checked442, checked443, checked444, checked445, checked446, out447, List.append_assoc]

def out455 : List Schedule := [] ++ (out449.map ([[0, 4], [2], [1, 3], [5], [7], [6]] :: ·) ++
  out450.map ([[0, 4], [2], [1], [3, 5], [7], [6]] :: ·) ++
  out451.map ([[0], [4], [2], [1, 3, 5], [7], [6]] :: ·) ++
  out452.map ([[0, 4], [2], [1], [3], [5, 7], [6]] :: ·) ++
  out453.map ([[0], [4], [2], [1, 3], [5, 7], [6]] :: ·) ++
  out454.map ([[0], [4], [2], [1], [3, 5, 7], [6]] :: ·) ++ [])

theorem checked455 : fastSearch 2 12 [0, 4, 2, 1, 3, 5, 7, 6] = out455 := by
  rewrite [fastSearch_step, next455]
  have terminal : [0, 4, 2, 1, 3, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 4], [2], [1, 3], [5], [7], [6]] = [4, 0, 2, 3, 1, 5, 7, 6] := rfl
  have step1 : afterEvent [[0, 4], [2], [1], [3, 5], [7], [6]] = [4, 0, 2, 1, 5, 3, 7, 6] := rfl
  have step2 : afterEvent [[0], [4], [2], [1, 3, 5], [7], [6]] = [0, 4, 2, 5, 3, 1, 7, 6] := rfl
  have step3 : afterEvent [[0, 4], [2], [1], [3], [5, 7], [6]] = [4, 0, 2, 1, 3, 7, 5, 6] := rfl
  have step4 : afterEvent [[0], [4], [2], [1, 3], [5, 7], [6]] = [0, 4, 2, 3, 1, 7, 5, 6] := rfl
  have step5 : afterEvent [[0], [4], [2], [1], [3, 5, 7], [6]] = [0, 4, 2, 1, 7, 5, 3, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5]
  simp only [checked449, checked450, checked451, checked452, checked453, checked454, out455, List.append_assoc]

def out467 : List Schedule := [] ++ (out454.map ([[0], [1, 2, 4], [7], [5], [3], [6]] :: ·) ++
  out458.map ([[0, 1], [2], [4, 7], [5], [3], [6]] :: ·) ++
  out459.map ([[0, 1, 2, 4, 7], [5], [3], [6]] :: ·) ++
  out460.map ([[0, 1], [2], [4], [7], [5], [3, 6]] :: ·) ++
  out461.map ([[0, 1, 2, 4], [7], [5], [3, 6]] :: ·) ++
  out462.map ([[0], [1], [2], [4, 7], [5], [3, 6]] :: ·) ++
  out463.map ([[0, 1, 2], [4, 7], [5], [3, 6]] :: ·) ++
  out464.map ([[0, 1], [2, 4, 7], [5], [3, 6]] :: ·) ++
  out465.map ([[0], [1, 2, 4, 7], [5], [3, 6]] :: ·) ++
  out466.map ([[0, 1, 2, 4, 7], [5], [3, 6]] :: ·) ++ [])

theorem checked467 : fastSearch 2 12 [0, 1, 2, 4, 7, 5, 3, 6] = out467 := by
  rewrite [fastSearch_step, next467]
  have terminal : [0, 1, 2, 4, 7, 5, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [1, 2, 4], [7], [5], [3], [6]] = [0, 4, 2, 1, 7, 5, 3, 6] := rfl
  have step1 : afterEvent [[0, 1], [2], [4, 7], [5], [3], [6]] = [1, 0, 2, 7, 4, 5, 3, 6] := rfl
  have step2 : afterEvent [[0, 1, 2, 4, 7], [5], [3], [6]] = [7, 4, 2, 1, 0, 5, 3, 6] := rfl
  have step3 : afterEvent [[0, 1], [2], [4], [7], [5], [3, 6]] = [1, 0, 2, 4, 7, 5, 6, 3] := rfl
  have step4 : afterEvent [[0, 1, 2, 4], [7], [5], [3, 6]] = [4, 2, 1, 0, 7, 5, 6, 3] := rfl
  have step5 : afterEvent [[0], [1], [2], [4, 7], [5], [3, 6]] = [0, 1, 2, 7, 4, 5, 6, 3] := rfl
  have step6 : afterEvent [[0, 1, 2], [4, 7], [5], [3, 6]] = [2, 1, 0, 7, 4, 5, 6, 3] := rfl
  have step7 : afterEvent [[0, 1], [2, 4, 7], [5], [3, 6]] = [1, 0, 7, 4, 2, 5, 6, 3] := rfl
  have step8 : afterEvent [[0], [1, 2, 4, 7], [5], [3, 6]] = [0, 7, 4, 2, 1, 5, 6, 3] := rfl
  have step9 : afterEvent [[0, 1, 2, 4, 7], [5], [3, 6]] = [7, 4, 2, 1, 0, 5, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked454, checked458, checked459, checked460, checked461, checked462, checked463, checked464, checked465, checked466, out467, List.append_assoc]

def out472 : List Schedule := [] ++ (out468.map ([[0], [2], [1, 4, 7], [5], [3], [6]] :: ·) ++
  out469.map ([[0, 2], [1, 4, 7], [5], [3], [6]] :: ·) ++
  out470.map ([[0], [2], [1, 4], [7], [5], [3, 6]] :: ·) ++
  out471.map ([[0], [2], [1], [4, 7], [5], [3, 6]] :: ·) ++ [])

theorem checked472 : fastSearch 2 12 [0, 2, 1, 4, 7, 5, 3, 6] = out472 := by
  rewrite [fastSearch_step, next472]
  have terminal : [0, 2, 1, 4, 7, 5, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [2], [1, 4, 7], [5], [3], [6]] = [0, 2, 7, 4, 1, 5, 3, 6] := rfl
  have step1 : afterEvent [[0, 2], [1, 4, 7], [5], [3], [6]] = [2, 0, 7, 4, 1, 5, 3, 6] := rfl
  have step2 : afterEvent [[0], [2], [1, 4], [7], [5], [3, 6]] = [0, 2, 4, 1, 7, 5, 6, 3] := rfl
  have step3 : afterEvent [[0], [2], [1], [4, 7], [5], [3, 6]] = [0, 2, 1, 7, 4, 5, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked468, checked469, checked470, checked471, out472, List.append_assoc]

def out478 : List Schedule := [] ++ (out474.map ([[0, 1, 4], [2], [7], [5], [3], [6]] :: ·) ++
  out475.map ([[0, 1, 4], [2, 7], [5], [3], [6]] :: ·) ++
  out476.map ([[0, 1], [4], [2], [7], [5], [3, 6]] :: ·) ++
  out477.map ([[0], [1, 4], [2], [7], [5], [3, 6]] :: ·) ++ [])

theorem checked478 : fastSearch 2 12 [0, 1, 4, 2, 7, 5, 3, 6] = out478 := by
  rewrite [fastSearch_step, next478]
  have terminal : [0, 1, 4, 2, 7, 5, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 4], [2], [7], [5], [3], [6]] = [4, 1, 0, 2, 7, 5, 3, 6] := rfl
  have step1 : afterEvent [[0, 1, 4], [2, 7], [5], [3], [6]] = [4, 1, 0, 7, 2, 5, 3, 6] := rfl
  have step2 : afterEvent [[0, 1], [4], [2], [7], [5], [3, 6]] = [1, 0, 4, 2, 7, 5, 6, 3] := rfl
  have step3 : afterEvent [[0], [1, 4], [2], [7], [5], [3, 6]] = [0, 4, 1, 2, 7, 5, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked474, checked475, checked476, checked477, out478, List.append_assoc]

def out481 : List Schedule := [] ++ (out455.map ([[0], [1, 2, 4], [3], [5], [7], [6]] :: ·) ++
  out74.map ([[0, 1], [2], [4], [3, 5], [7], [6]] :: ·) ++
  out456.map ([[0, 1, 2, 4], [3, 5], [7], [6]] :: ·) ++
  out434.map ([[0, 1], [2], [4], [3], [5, 7], [6]] :: ·) ++
  out457.map ([[0, 1, 2, 4], [3], [5, 7], [6]] :: ·) ++
  out467.map ([[0], [1], [2], [4], [3, 5, 7], [6]] :: ·) ++
  out472.map ([[0], [1, 2], [4], [3, 5, 7], [6]] :: ·) ++
  out473.map ([[0, 1, 2], [4], [3, 5, 7], [6]] :: ·) ++
  out478.map ([[0], [1], [2, 4], [3, 5, 7], [6]] :: ·) ++
  out479.map ([[0], [1, 2, 4], [3, 5, 7], [6]] :: ·) ++
  out480.map ([[0, 1, 2, 4], [3, 5, 7], [6]] :: ·) ++ [])

theorem checked481 : fastSearch 2 13 [0, 1, 2, 4, 3, 5, 7, 6] = out481 := by
  rewrite [fastSearch_step, next481]
  have terminal : [0, 1, 2, 4, 3, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [1, 2, 4], [3], [5], [7], [6]] = [0, 4, 2, 1, 3, 5, 7, 6] := rfl
  have step1 : afterEvent [[0, 1], [2], [4], [3, 5], [7], [6]] = [1, 0, 2, 4, 5, 3, 7, 6] := rfl
  have step2 : afterEvent [[0, 1, 2, 4], [3, 5], [7], [6]] = [4, 2, 1, 0, 5, 3, 7, 6] := rfl
  have step3 : afterEvent [[0, 1], [2], [4], [3], [5, 7], [6]] = [1, 0, 2, 4, 3, 7, 5, 6] := rfl
  have step4 : afterEvent [[0, 1, 2, 4], [3], [5, 7], [6]] = [4, 2, 1, 0, 3, 7, 5, 6] := rfl
  have step5 : afterEvent [[0], [1], [2], [4], [3, 5, 7], [6]] = [0, 1, 2, 4, 7, 5, 3, 6] := rfl
  have step6 : afterEvent [[0], [1, 2], [4], [3, 5, 7], [6]] = [0, 2, 1, 4, 7, 5, 3, 6] := rfl
  have step7 : afterEvent [[0, 1, 2], [4], [3, 5, 7], [6]] = [2, 1, 0, 4, 7, 5, 3, 6] := rfl
  have step8 : afterEvent [[0], [1], [2, 4], [3, 5, 7], [6]] = [0, 1, 4, 2, 7, 5, 3, 6] := rfl
  have step9 : afterEvent [[0], [1, 2, 4], [3, 5, 7], [6]] = [0, 4, 2, 1, 7, 5, 3, 6] := rfl
  have step10 : afterEvent [[0, 1, 2, 4], [3, 5, 7], [6]] = [4, 2, 1, 0, 7, 5, 3, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked455, checked74, checked456, checked434, checked457, checked467, checked472, checked473, checked478, checked479, checked480, out481, List.append_assoc]

def out491 : List Schedule := [] ++ (out484.map ([[2], [1, 4, 5], [0], [7], [3], [6]] :: ·) ++
  out485.map ([[2], [1, 4], [5], [0, 7], [3], [6]] :: ·) ++
  out486.map ([[2], [1], [4, 5], [0, 7], [3], [6]] :: ·) ++
  out487.map ([[2], [1, 4], [5], [0], [7], [3, 6]] :: ·) ++
  out488.map ([[2], [1], [4, 5], [0], [7], [3, 6]] :: ·) ++
  out489.map ([[2], [1], [4], [5], [0, 7], [3, 6]] :: ·) ++
  out490.map ([[2], [1, 4, 5], [0, 7], [3, 6]] :: ·) ++ [])

theorem checked491 : fastSearch 2 11 [2, 1, 4, 5, 0, 7, 3, 6] = out491 := by
  rewrite [fastSearch_step, next491]
  have terminal : [2, 1, 4, 5, 0, 7, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 4, 5], [0], [7], [3], [6]] = [2, 5, 4, 1, 0, 7, 3, 6] := rfl
  have step1 : afterEvent [[2], [1, 4], [5], [0, 7], [3], [6]] = [2, 4, 1, 5, 7, 0, 3, 6] := rfl
  have step2 : afterEvent [[2], [1], [4, 5], [0, 7], [3], [6]] = [2, 1, 5, 4, 7, 0, 3, 6] := rfl
  have step3 : afterEvent [[2], [1, 4], [5], [0], [7], [3, 6]] = [2, 4, 1, 5, 0, 7, 6, 3] := rfl
  have step4 : afterEvent [[2], [1], [4, 5], [0], [7], [3, 6]] = [2, 1, 5, 4, 0, 7, 6, 3] := rfl
  have step5 : afterEvent [[2], [1], [4], [5], [0, 7], [3, 6]] = [2, 1, 4, 5, 7, 0, 6, 3] := rfl
  have step6 : afterEvent [[2], [1, 4, 5], [0, 7], [3, 6]] = [2, 5, 4, 1, 7, 0, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked484, checked485, checked486, checked487, checked488, checked489, checked490, out491, List.append_assoc]

def out492 : List Schedule := [] ++ (out482.map ([[2], [1, 4], [0, 5], [3], [7], [6]] :: ·) ++
  out483.map ([[2], [1, 4], [0], [5], [3, 7], [6]] :: ·) ++
  out491.map ([[2], [1], [4], [0, 5], [3, 7], [6]] :: ·) ++ [])

theorem checked492 : fastSearch 2 12 [2, 1, 4, 0, 5, 3, 7, 6] = out492 := by
  rewrite [fastSearch_step, next492]
  have terminal : [2, 1, 4, 0, 5, 3, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 4], [0, 5], [3], [7], [6]] = [2, 4, 1, 5, 0, 3, 7, 6] := rfl
  have step1 : afterEvent [[2], [1, 4], [0], [5], [3, 7], [6]] = [2, 4, 1, 0, 5, 7, 3, 6] := rfl
  have step2 : afterEvent [[2], [1], [4], [0, 5], [3, 7], [6]] = [2, 1, 4, 5, 0, 7, 3, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked482, checked483, checked491, out492, List.append_assoc]

end MarkedDeterminantCoverage2
