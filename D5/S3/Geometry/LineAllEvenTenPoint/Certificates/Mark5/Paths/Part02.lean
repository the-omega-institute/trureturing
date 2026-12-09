/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/Paths/Part02
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/Paths/Part02.checked258
   digest: Combine exact sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.Paths.Part01

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0

attribute [local irreducible] fastSearch

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out258 : List Schedule := [] ++ (out257.map ([[2], [0, 4], [1], [5], [3, 7], [6]] :: ·) ++ [])

theorem checked258 : fastSearch 5 12 [2, 0, 4, 1, 5, 3, 7, 6] = out258 := by
  rewrite [fastSearch_step, next258]
  have terminal : [2, 0, 4, 1, 5, 3, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 4], [1], [5], [3, 7], [6]] = [2, 4, 0, 1, 5, 7, 3, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0]
  simp only [checked257, out258, List.append_assoc]

def out266 : List Schedule := [] ++ (out259.map ([[2, 4], [0, 1], [7], [3], [6], [5]] :: ·) ++
  out260.map ([[2, 4], [0], [1, 7], [3], [6], [5]] :: ·) ++
  out261.map ([[2], [4], [0, 1, 7], [3], [6], [5]] :: ·) ++
  out262.map ([[2, 4], [0], [1], [7], [3, 6], [5]] :: ·) ++
  out263.map ([[2], [4], [0, 1], [7], [3, 6], [5]] :: ·) ++
  out264.map ([[2], [4], [0], [1, 7], [3, 6], [5]] :: ·) ++
  out265.map ([[2, 4], [0, 1, 7], [3, 6], [5]] :: ·) ++ [])

theorem checked266 : fastSearch 5 11 [2, 4, 0, 1, 7, 3, 6, 5] = out266 := by
  rewrite [fastSearch_step, next266]
  have terminal : [2, 4, 0, 1, 7, 3, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2, 4], [0, 1], [7], [3], [6], [5]] = [4, 2, 1, 0, 7, 3, 6, 5] := rfl
  have step1 : afterEvent [[2, 4], [0], [1, 7], [3], [6], [5]] = [4, 2, 0, 7, 1, 3, 6, 5] := rfl
  have step2 : afterEvent [[2], [4], [0, 1, 7], [3], [6], [5]] = [2, 4, 7, 1, 0, 3, 6, 5] := rfl
  have step3 : afterEvent [[2, 4], [0], [1], [7], [3, 6], [5]] = [4, 2, 0, 1, 7, 6, 3, 5] := rfl
  have step4 : afterEvent [[2], [4], [0, 1], [7], [3, 6], [5]] = [2, 4, 1, 0, 7, 6, 3, 5] := rfl
  have step5 : afterEvent [[2], [4], [0], [1, 7], [3, 6], [5]] = [2, 4, 0, 7, 1, 6, 3, 5] := rfl
  have step6 : afterEvent [[2, 4], [0, 1, 7], [3, 6], [5]] = [4, 2, 7, 1, 0, 6, 3, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked259, checked260, checked261, checked262, checked263, checked264, checked265, out266, List.append_assoc]

def out268 : List Schedule := [] ++ (out207.map ([[2], [0, 4], [1, 3], [7], [6], [5]] :: ·) ++
  out266.map ([[2], [0, 4], [1], [3, 7], [6], [5]] :: ·) ++
  out267.map ([[2], [0], [4], [1, 3, 7], [6], [5]] :: ·) ++ [])

theorem checked268 : fastSearch 5 12 [2, 0, 4, 1, 3, 7, 6, 5] = out268 := by
  rewrite [fastSearch_step, next268]
  have terminal : [2, 0, 4, 1, 3, 7, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 4], [1, 3], [7], [6], [5]] = [2, 4, 0, 3, 1, 7, 6, 5] := rfl
  have step1 : afterEvent [[2], [0, 4], [1], [3, 7], [6], [5]] = [2, 4, 0, 1, 7, 3, 6, 5] := rfl
  have step2 : afterEvent [[2], [0], [4], [1, 3, 7], [6], [5]] = [2, 0, 4, 7, 3, 1, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked207, checked266, checked267, out268, List.append_assoc]

def out272 : List Schedule := [] ++ (out211.map ([[0, 2], [1, 4], [3], [5], [6], [7]] :: ·) ++
  out218.map ([[0], [2], [1], [4], [3, 5, 6], [7]] :: ·) ++
  out222.map ([[0, 2], [1, 4], [3, 5, 6], [7]] :: ·) ++
  out228.map ([[0, 2], [1], [4], [3], [5], [6, 7]] :: ·) ++
  out246.map ([[0], [2], [1, 4], [3], [5], [6, 7]] :: ·) ++
  out258.map ([[0, 2], [1, 4], [3, 5], [6, 7]] :: ·) ++
  out268.map ([[0, 2], [1, 4], [3], [5, 6, 7]] :: ·) ++
  out269.map ([[0, 2], [1], [4], [3, 5, 6, 7]] :: ·) ++
  out270.map ([[0], [2], [1, 4], [3, 5, 6, 7]] :: ·) ++
  out271.map ([[0, 2], [1, 4], [3, 5, 6, 7]] :: ·) ++ [])

theorem checked272 : fastSearch 5 13 [0, 2, 1, 4, 3, 5, 6, 7] = out272 := by
  rewrite [fastSearch_step, next272]
  have terminal : [0, 2, 1, 4, 3, 5, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2], [1, 4], [3], [5], [6], [7]] = [2, 0, 4, 1, 3, 5, 6, 7] := rfl
  have step1 : afterEvent [[0], [2], [1], [4], [3, 5, 6], [7]] = [0, 2, 1, 4, 6, 5, 3, 7] := rfl
  have step2 : afterEvent [[0, 2], [1, 4], [3, 5, 6], [7]] = [2, 0, 4, 1, 6, 5, 3, 7] := rfl
  have step3 : afterEvent [[0, 2], [1], [4], [3], [5], [6, 7]] = [2, 0, 1, 4, 3, 5, 7, 6] := rfl
  have step4 : afterEvent [[0], [2], [1, 4], [3], [5], [6, 7]] = [0, 2, 4, 1, 3, 5, 7, 6] := rfl
  have step5 : afterEvent [[0, 2], [1, 4], [3, 5], [6, 7]] = [2, 0, 4, 1, 5, 3, 7, 6] := rfl
  have step6 : afterEvent [[0, 2], [1, 4], [3], [5, 6, 7]] = [2, 0, 4, 1, 3, 7, 6, 5] := rfl
  have step7 : afterEvent [[0, 2], [1], [4], [3, 5, 6, 7]] = [2, 0, 1, 4, 7, 6, 5, 3] := rfl
  have step8 : afterEvent [[0], [2], [1, 4], [3, 5, 6, 7]] = [0, 2, 4, 1, 7, 6, 5, 3] := rfl
  have step9 : afterEvent [[0, 2], [1, 4], [3, 5, 6, 7]] = [2, 0, 4, 1, 7, 6, 5, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked211, checked218, checked222, checked228, checked246, checked258, checked268, checked269, checked270, checked271, out272, List.append_assoc]

def out283 : List Schedule := [] ++ (out276.map ([[0, 1, 4], [3], [6], [5], [2], [7]] :: ·) ++
  out277.map ([[0, 1], [4], [3, 6], [5], [2], [7]] :: ·) ++
  out278.map ([[0], [1, 4], [3, 6], [5], [2], [7]] :: ·) ++
  out279.map ([[0, 1], [4], [3], [6], [5], [2, 7]] :: ·) ++
  out280.map ([[0], [1, 4], [3], [6], [5], [2, 7]] :: ·) ++
  out281.map ([[0], [1], [4], [3, 6], [5], [2, 7]] :: ·) ++
  out282.map ([[0, 1, 4], [3, 6], [5], [2, 7]] :: ·) ++ [])

theorem checked283 : fastSearch 5 12 [0, 1, 4, 3, 6, 5, 2, 7] = out283 := by
  rewrite [fastSearch_step, next283]
  have terminal : [0, 1, 4, 3, 6, 5, 2, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 4], [3], [6], [5], [2], [7]] = [4, 1, 0, 3, 6, 5, 2, 7] := rfl
  have step1 : afterEvent [[0, 1], [4], [3, 6], [5], [2], [7]] = [1, 0, 4, 6, 3, 5, 2, 7] := rfl
  have step2 : afterEvent [[0], [1, 4], [3, 6], [5], [2], [7]] = [0, 4, 1, 6, 3, 5, 2, 7] := rfl
  have step3 : afterEvent [[0, 1], [4], [3], [6], [5], [2, 7]] = [1, 0, 4, 3, 6, 5, 7, 2] := rfl
  have step4 : afterEvent [[0], [1, 4], [3], [6], [5], [2, 7]] = [0, 4, 1, 3, 6, 5, 7, 2] := rfl
  have step5 : afterEvent [[0], [1], [4], [3, 6], [5], [2, 7]] = [0, 1, 4, 6, 3, 5, 7, 2] := rfl
  have step6 : afterEvent [[0, 1, 4], [3, 6], [5], [2, 7]] = [4, 1, 0, 6, 3, 5, 7, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked276, checked277, checked278, checked279, checked280, checked281, checked282, out283, List.append_assoc]

def out289 : List Schedule := [] ++ (out286.map ([[0, 4], [1, 3], [2], [5], [7], [6]] :: ·) ++
  out287.map ([[0], [4], [1], [3], [2, 5, 7], [6]] :: ·) ++
  out288.map ([[0, 4], [1, 3], [2, 5, 7], [6]] :: ·) ++ [])

theorem checked289 : fastSearch 5 12 [0, 4, 1, 3, 2, 5, 7, 6] = out289 := by
  rewrite [fastSearch_step, next289]
  have terminal : [0, 4, 1, 3, 2, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 4], [1, 3], [2], [5], [7], [6]] = [4, 0, 3, 1, 2, 5, 7, 6] := rfl
  have step1 : afterEvent [[0], [4], [1], [3], [2, 5, 7], [6]] = [0, 4, 1, 3, 7, 5, 2, 6] := rfl
  have step2 : afterEvent [[0, 4], [1, 3], [2, 5, 7], [6]] = [4, 0, 3, 1, 7, 5, 2, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked286, checked287, checked288, out289, List.append_assoc]

def out294 : List Schedule := [] ++ (out273.map ([[0, 1, 4], [3], [2], [5], [6], [7]] :: ·) ++
  out274.map ([[0, 1, 4], [3], [2, 5], [6], [7]] :: ·) ++
  out275.map ([[0, 1, 4], [3], [2], [5, 6], [7]] :: ·) ++
  out283.map ([[0], [1], [4], [3], [2, 5, 6], [7]] :: ·) ++
  out284.map ([[0, 1, 4], [3], [2, 5, 6], [7]] :: ·) ++
  out285.map ([[0, 1], [4], [3], [2], [5], [6, 7]] :: ·) ++
  out289.map ([[0], [1, 4], [3], [2], [5], [6, 7]] :: ·) ++
  out290.map ([[0, 1, 4], [3], [2], [5, 6, 7]] :: ·) ++
  out291.map ([[0, 1], [4], [3], [2, 5, 6, 7]] :: ·) ++
  out292.map ([[0], [1, 4], [3], [2, 5, 6, 7]] :: ·) ++
  out293.map ([[0, 1, 4], [3], [2, 5, 6, 7]] :: ·) ++ [])

theorem checked294 : fastSearch 5 13 [0, 1, 4, 3, 2, 5, 6, 7] = out294 := by
  rewrite [fastSearch_step, next294]
  have terminal : [0, 1, 4, 3, 2, 5, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 4], [3], [2], [5], [6], [7]] = [4, 1, 0, 3, 2, 5, 6, 7] := rfl
  have step1 : afterEvent [[0, 1, 4], [3], [2, 5], [6], [7]] = [4, 1, 0, 3, 5, 2, 6, 7] := rfl
  have step2 : afterEvent [[0, 1, 4], [3], [2], [5, 6], [7]] = [4, 1, 0, 3, 2, 6, 5, 7] := rfl
  have step3 : afterEvent [[0], [1], [4], [3], [2, 5, 6], [7]] = [0, 1, 4, 3, 6, 5, 2, 7] := rfl
  have step4 : afterEvent [[0, 1, 4], [3], [2, 5, 6], [7]] = [4, 1, 0, 3, 6, 5, 2, 7] := rfl
  have step5 : afterEvent [[0, 1], [4], [3], [2], [5], [6, 7]] = [1, 0, 4, 3, 2, 5, 7, 6] := rfl
  have step6 : afterEvent [[0], [1, 4], [3], [2], [5], [6, 7]] = [0, 4, 1, 3, 2, 5, 7, 6] := rfl
  have step7 : afterEvent [[0, 1, 4], [3], [2], [5, 6, 7]] = [4, 1, 0, 3, 2, 7, 6, 5] := rfl
  have step8 : afterEvent [[0, 1], [4], [3], [2, 5, 6, 7]] = [1, 0, 4, 3, 7, 6, 5, 2] := rfl
  have step9 : afterEvent [[0], [1, 4], [3], [2, 5, 6, 7]] = [0, 4, 1, 3, 7, 6, 5, 2] := rfl
  have step10 : afterEvent [[0, 1, 4], [3], [2, 5, 6, 7]] = [4, 1, 0, 3, 7, 6, 5, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked273, checked274, checked275, checked283, checked284, checked285, checked289, checked290, checked291, checked292, checked293, out294, List.append_assoc]

def out299 : List Schedule := [] ++ (out296.map ([[2], [1], [3], [0, 5, 6], [4], [7]] :: ·) ++
  out297.map ([[2], [1, 3], [0], [5], [6], [4, 7]] :: ·) ++
  out298.map ([[2], [1, 3], [0, 5, 6], [4, 7]] :: ·) ++ [])

theorem checked299 : fastSearch 5 12 [2, 1, 3, 0, 5, 6, 4, 7] = out299 := by
  rewrite [fastSearch_step, next299]
  have terminal : [2, 1, 3, 0, 5, 6, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [3], [0, 5, 6], [4], [7]] = [2, 1, 3, 6, 5, 0, 4, 7] := rfl
  have step1 : afterEvent [[2], [1, 3], [0], [5], [6], [4, 7]] = [2, 3, 1, 0, 5, 6, 7, 4] := rfl
  have step2 : afterEvent [[2], [1, 3], [0, 5, 6], [4, 7]] = [2, 3, 1, 6, 5, 0, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked296, checked297, checked298, out299, List.append_assoc]

def out304 : List Schedule := [] ++ (out299.map ([[2], [1], [0, 3], [5], [4, 6], [7]] :: ·) ++
  out300.map ([[2], [1], [0, 3], [5], [4], [6, 7]] :: ·) ++
  out301.map ([[2], [1], [0], [3], [5], [4, 6, 7]] :: ·) ++
  out302.map ([[2], [1], [0], [3, 5], [4, 6, 7]] :: ·) ++
  out303.map ([[2], [1], [0, 3, 5], [4, 6, 7]] :: ·) ++ [])

theorem checked304 : fastSearch 5 13 [2, 1, 0, 3, 5, 4, 6, 7] = out304 := by
  rewrite [fastSearch_step, next304]
  have terminal : [2, 1, 0, 3, 5, 4, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0, 3], [5], [4, 6], [7]] = [2, 1, 3, 0, 5, 6, 4, 7] := rfl
  have step1 : afterEvent [[2], [1], [0, 3], [5], [4], [6, 7]] = [2, 1, 3, 0, 5, 4, 7, 6] := rfl
  have step2 : afterEvent [[2], [1], [0], [3], [5], [4, 6, 7]] = [2, 1, 0, 3, 5, 7, 6, 4] := rfl
  have step3 : afterEvent [[2], [1], [0], [3, 5], [4, 6, 7]] = [2, 1, 0, 5, 3, 7, 6, 4] := rfl
  have step4 : afterEvent [[2], [1], [0, 3, 5], [4, 6, 7]] = [2, 1, 5, 3, 0, 7, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4]
  simp only [checked299, checked300, checked301, checked302, checked303, out304, List.append_assoc]

def out308 : List Schedule := [] ++ (out305.map ([[3], [0], [2], [1, 5, 6], [4], [7]] :: ·) ++
  out306.map ([[3], [0, 2], [1], [5], [6], [4, 7]] :: ·) ++
  out307.map ([[3], [0, 2], [1, 5, 6], [4, 7]] :: ·) ++ [])

theorem checked308 : fastSearch 5 12 [3, 0, 2, 1, 5, 6, 4, 7] = out308 := by
  rewrite [fastSearch_step, next308]
  have terminal : [3, 0, 2, 1, 5, 6, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [0], [2], [1, 5, 6], [4], [7]] = [3, 0, 2, 6, 5, 1, 4, 7] := rfl
  have step1 : afterEvent [[3], [0, 2], [1], [5], [6], [4, 7]] = [3, 2, 0, 1, 5, 6, 7, 4] := rfl
  have step2 : afterEvent [[3], [0, 2], [1, 5, 6], [4, 7]] = [3, 2, 0, 6, 5, 1, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked305, checked306, checked307, out308, List.append_assoc]

def out312 : List Schedule := [] ++ (out308.map ([[0, 3], [2], [1], [5], [4, 6], [7]] :: ·) ++
  out309.map ([[0, 3], [2], [1], [5], [4], [6, 7]] :: ·) ++
  out310.map ([[0], [3], [2], [1], [5], [4, 6, 7]] :: ·) ++
  out311.map ([[0], [3], [2], [1, 5], [4, 6, 7]] :: ·) ++ [])

theorem checked312 : fastSearch 5 13 [0, 3, 2, 1, 5, 4, 6, 7] = out312 := by
  rewrite [fastSearch_step, next312]
  have terminal : [0, 3, 2, 1, 5, 4, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [2], [1], [5], [4, 6], [7]] = [3, 0, 2, 1, 5, 6, 4, 7] := rfl
  have step1 : afterEvent [[0, 3], [2], [1], [5], [4], [6, 7]] = [3, 0, 2, 1, 5, 4, 7, 6] := rfl
  have step2 : afterEvent [[0], [3], [2], [1], [5], [4, 6, 7]] = [0, 3, 2, 1, 5, 7, 6, 4] := rfl
  have step3 : afterEvent [[0], [3], [2], [1, 5], [4, 6, 7]] = [0, 3, 2, 5, 1, 7, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked308, checked309, checked310, checked311, out312, List.append_assoc]

def out323 : List Schedule := [] ++ (out320.map ([[2], [1, 4], [3], [0, 6], [7], [5]] :: ·) ++
  out321.map ([[2], [1, 4], [3], [0], [6, 7], [5]] :: ·) ++
  out322.map ([[2], [1], [4], [3], [0, 6, 7], [5]] :: ·) ++ [])

theorem checked323 : fastSearch 5 12 [2, 1, 4, 3, 0, 6, 7, 5] = out323 := by
  rewrite [fastSearch_step, next323]
  have terminal : [2, 1, 4, 3, 0, 6, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 4], [3], [0, 6], [7], [5]] = [2, 4, 1, 3, 6, 0, 7, 5] := rfl
  have step1 : afterEvent [[2], [1, 4], [3], [0], [6, 7], [5]] = [2, 4, 1, 3, 0, 7, 6, 5] := rfl
  have step2 : afterEvent [[2], [1], [4], [3], [0, 6, 7], [5]] = [2, 1, 4, 3, 7, 6, 0, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked320, checked321, checked322, out323, List.append_assoc]

def out326 : List Schedule := [] ++ (out1.map ([[2], [1], [0, 3, 4], [6], [5], [7]] :: ·) ++
  out318.map ([[2], [1], [0, 3], [4, 6], [5], [7]] :: ·) ++
  out319.map ([[2], [1], [0], [3, 4, 6], [5], [7]] :: ·) ++
  out323.map ([[2], [1], [0, 3, 4], [6], [5, 7]] :: ·) ++
  out324.map ([[2], [1], [0], [3, 4, 6], [5, 7]] :: ·) ++
  out325.map ([[2], [1], [0, 3, 4, 6], [5, 7]] :: ·) ++ [])

theorem checked326 : fastSearch 5 13 [2, 1, 0, 3, 4, 6, 5, 7] = out326 := by
  rewrite [fastSearch_step, next326]
  have terminal : [2, 1, 0, 3, 4, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0, 3, 4], [6], [5], [7]] = [2, 1, 4, 3, 0, 6, 5, 7] := rfl
  have step1 : afterEvent [[2], [1], [0, 3], [4, 6], [5], [7]] = [2, 1, 3, 0, 6, 4, 5, 7] := rfl
  have step2 : afterEvent [[2], [1], [0], [3, 4, 6], [5], [7]] = [2, 1, 0, 6, 4, 3, 5, 7] := rfl
  have step3 : afterEvent [[2], [1], [0, 3, 4], [6], [5, 7]] = [2, 1, 4, 3, 0, 6, 7, 5] := rfl
  have step4 : afterEvent [[2], [1], [0], [3, 4, 6], [5, 7]] = [2, 1, 0, 6, 4, 3, 7, 5] := rfl
  have step5 : afterEvent [[2], [1], [0, 3, 4, 6], [5, 7]] = [2, 1, 6, 4, 3, 0, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5]
  simp only [checked1, checked318, checked319, checked323, checked324, checked325, out326, List.append_assoc]

def out330 : List Schedule := [] ++ (out103.map ([[3], [0, 2, 4], [1], [6], [5], [7]] :: ·) ++
  out327.map ([[3], [0, 2], [4], [1, 6], [5], [7]] :: ·) ++
  out328.map ([[3], [0], [2, 4], [1, 6], [5], [7]] :: ·) ++
  out329.map ([[3], [0, 2, 4], [1], [6], [5, 7]] :: ·) ++ [])

theorem checked330 : fastSearch 5 12 [3, 0, 2, 4, 1, 6, 5, 7] = out330 := by
  rewrite [fastSearch_step, next330]
  have terminal : [3, 0, 2, 4, 1, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [0, 2, 4], [1], [6], [5], [7]] = [3, 4, 2, 0, 1, 6, 5, 7] := rfl
  have step1 : afterEvent [[3], [0, 2], [4], [1, 6], [5], [7]] = [3, 2, 0, 4, 6, 1, 5, 7] := rfl
  have step2 : afterEvent [[3], [0], [2, 4], [1, 6], [5], [7]] = [3, 0, 4, 2, 6, 1, 5, 7] := rfl
  have step3 : afterEvent [[3], [0, 2, 4], [1], [6], [5, 7]] = [3, 4, 2, 0, 1, 6, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked103, checked327, checked328, checked329, out330, List.append_assoc]

def out336 : List Schedule := [] ++ (out333.map ([[0, 3], [2, 6], [4], [1], [7], [5]] :: ·) ++
  out334.map ([[0, 3], [2], [6], [4], [1, 7], [5]] :: ·) ++
  out335.map ([[0], [3], [2, 6], [4], [1, 7], [5]] :: ·) ++ [])

theorem checked336 : fastSearch 5 12 [0, 3, 2, 6, 4, 1, 7, 5] = out336 := by
  rewrite [fastSearch_step, next336]
  have terminal : [0, 3, 2, 6, 4, 1, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [2, 6], [4], [1], [7], [5]] = [3, 0, 6, 2, 4, 1, 7, 5] := rfl
  have step1 : afterEvent [[0, 3], [2], [6], [4], [1, 7], [5]] = [3, 0, 2, 6, 4, 7, 1, 5] := rfl
  have step2 : afterEvent [[0], [3], [2, 6], [4], [1, 7], [5]] = [0, 3, 6, 2, 4, 7, 1, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked333, checked334, checked335, out336, List.append_assoc]

def out337 : List Schedule := [] ++ (out330.map ([[0, 3], [2], [1, 4], [6], [5], [7]] :: ·) ++
  out331.map ([[0, 3], [2], [1], [4, 6], [5], [7]] :: ·) ++
  out332.map ([[0], [3], [2], [1, 4, 6], [5], [7]] :: ·) ++
  out336.map ([[0], [3], [2], [1, 4, 6], [5, 7]] :: ·) ++ [])

theorem checked337 : fastSearch 5 13 [0, 3, 2, 1, 4, 6, 5, 7] = out337 := by
  rewrite [fastSearch_step, next337]
  have terminal : [0, 3, 2, 1, 4, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [2], [1, 4], [6], [5], [7]] = [3, 0, 2, 4, 1, 6, 5, 7] := rfl
  have step1 : afterEvent [[0, 3], [2], [1], [4, 6], [5], [7]] = [3, 0, 2, 1, 6, 4, 5, 7] := rfl
  have step2 : afterEvent [[0], [3], [2], [1, 4, 6], [5], [7]] = [0, 3, 2, 6, 4, 1, 5, 7] := rfl
  have step3 : afterEvent [[0], [3], [2], [1, 4, 6], [5, 7]] = [0, 3, 2, 6, 4, 1, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked330, checked331, checked332, checked336, out337, List.append_assoc]

def out350 : List Schedule := [] ++ (out340.map ([[0, 4], [1, 3], [6], [2], [5], [7]] :: ·) ++
  out341.map ([[0, 4], [1], [3, 6], [2], [5], [7]] :: ·) ++
  out342.map ([[0], [4], [1, 3, 6], [2], [5], [7]] :: ·) ++
  out343.map ([[0], [4], [1, 3, 6], [2, 5], [7]] :: ·) ++
  out344.map ([[0], [4], [1, 3, 6], [2], [5, 7]] :: ·) ++
  out345.map ([[0], [4], [1], [3], [6], [2, 5, 7]] :: ·) ++
  out346.map ([[0, 4], [1, 3], [6], [2, 5, 7]] :: ·) ++
  out347.map ([[0, 4], [1], [3, 6], [2, 5, 7]] :: ·) ++
  out348.map ([[0], [4], [1, 3, 6], [2, 5, 7]] :: ·) ++
  out349.map ([[0, 4], [1, 3, 6], [2, 5, 7]] :: ·) ++ [])

theorem checked350 : fastSearch 5 12 [0, 4, 1, 3, 6, 2, 5, 7] = out350 := by
  rewrite [fastSearch_step, next350]
  have terminal : [0, 4, 1, 3, 6, 2, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 4], [1, 3], [6], [2], [5], [7]] = [4, 0, 3, 1, 6, 2, 5, 7] := rfl
  have step1 : afterEvent [[0, 4], [1], [3, 6], [2], [5], [7]] = [4, 0, 1, 6, 3, 2, 5, 7] := rfl
  have step2 : afterEvent [[0], [4], [1, 3, 6], [2], [5], [7]] = [0, 4, 6, 3, 1, 2, 5, 7] := rfl
  have step3 : afterEvent [[0], [4], [1, 3, 6], [2, 5], [7]] = [0, 4, 6, 3, 1, 5, 2, 7] := rfl
  have step4 : afterEvent [[0], [4], [1, 3, 6], [2], [5, 7]] = [0, 4, 6, 3, 1, 2, 7, 5] := rfl
  have step5 : afterEvent [[0], [4], [1], [3], [6], [2, 5, 7]] = [0, 4, 1, 3, 6, 7, 5, 2] := rfl
  have step6 : afterEvent [[0, 4], [1, 3], [6], [2, 5, 7]] = [4, 0, 3, 1, 6, 7, 5, 2] := rfl
  have step7 : afterEvent [[0, 4], [1], [3, 6], [2, 5, 7]] = [4, 0, 1, 6, 3, 7, 5, 2] := rfl
  have step8 : afterEvent [[0], [4], [1, 3, 6], [2, 5, 7]] = [0, 4, 6, 3, 1, 7, 5, 2] := rfl
  have step9 : afterEvent [[0, 4], [1, 3, 6], [2, 5, 7]] = [4, 0, 6, 3, 1, 7, 5, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked340, checked341, checked342, checked343, checked344, checked345, checked346, checked347, checked348, checked349, out350, List.append_assoc]

def out352 : List Schedule := [] ++ (out275.map ([[0, 1, 4], [3], [2], [6], [5], [7]] :: ·) ++
  out339.map ([[0, 1], [4], [3], [2, 6], [5], [7]] :: ·) ++
  out350.map ([[0], [1, 4], [3], [2, 6], [5], [7]] :: ·) ++
  out351.map ([[0, 1, 4], [3], [2], [6], [5, 7]] :: ·) ++ [])

theorem checked352 : fastSearch 5 13 [0, 1, 4, 3, 2, 6, 5, 7] = out352 := by
  rewrite [fastSearch_step, next352]
  have terminal : [0, 1, 4, 3, 2, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 4], [3], [2], [6], [5], [7]] = [4, 1, 0, 3, 2, 6, 5, 7] := rfl
  have step1 : afterEvent [[0, 1], [4], [3], [2, 6], [5], [7]] = [1, 0, 4, 3, 6, 2, 5, 7] := rfl
  have step2 : afterEvent [[0], [1, 4], [3], [2, 6], [5], [7]] = [0, 4, 1, 3, 6, 2, 5, 7] := rfl
  have step3 : afterEvent [[0, 1, 4], [3], [2], [6], [5, 7]] = [4, 1, 0, 3, 2, 6, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked275, checked339, checked350, checked351, out352, List.append_assoc]

def out359 : List Schedule := [] ++ (out355.map ([[1], [0, 2, 6], [3], [5], [4], [7]] :: ·) ++
  out356.map ([[1], [0, 2, 6], [3, 5], [4], [7]] :: ·) ++
  out357.map ([[1], [0, 2], [6], [3], [5], [4, 7]] :: ·) ++
  out358.map ([[1], [0], [2, 6], [3], [5], [4, 7]] :: ·) ++ [])

theorem checked359 : fastSearch 5 12 [1, 0, 2, 6, 3, 5, 4, 7] = out359 := by
  rewrite [fastSearch_step, next359]
  have terminal : [1, 0, 2, 6, 3, 5, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 6], [3], [5], [4], [7]] = [1, 6, 2, 0, 3, 5, 4, 7] := rfl
  have step1 : afterEvent [[1], [0, 2, 6], [3, 5], [4], [7]] = [1, 6, 2, 0, 5, 3, 4, 7] := rfl
  have step2 : afterEvent [[1], [0, 2], [6], [3], [5], [4, 7]] = [1, 2, 0, 6, 3, 5, 7, 4] := rfl
  have step3 : afterEvent [[1], [0], [2, 6], [3], [5], [4, 7]] = [1, 0, 6, 2, 3, 5, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked355, checked356, checked357, checked358, out359, List.append_assoc]

def out364 : List Schedule := [] ++ (out360.map ([[0, 2], [1, 6], [3], [5], [4], [7]] :: ·) ++
  out361.map ([[0, 2], [1], [6], [3], [5], [4, 7]] :: ·) ++
  out362.map ([[0], [2], [1, 6], [3], [5], [4, 7]] :: ·) ++
  out363.map ([[0, 2], [1, 6], [3, 5], [4, 7]] :: ·) ++ [])

theorem checked364 : fastSearch 5 12 [0, 2, 1, 6, 3, 5, 4, 7] = out364 := by
  rewrite [fastSearch_step, next364]
  have terminal : [0, 2, 1, 6, 3, 5, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2], [1, 6], [3], [5], [4], [7]] = [2, 0, 6, 1, 3, 5, 4, 7] := rfl
  have step1 : afterEvent [[0, 2], [1], [6], [3], [5], [4, 7]] = [2, 0, 1, 6, 3, 5, 7, 4] := rfl
  have step2 : afterEvent [[0], [2], [1, 6], [3], [5], [4, 7]] = [0, 2, 6, 1, 3, 5, 7, 4] := rfl
  have step3 : afterEvent [[0, 2], [1, 6], [3, 5], [4, 7]] = [2, 0, 6, 1, 5, 3, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked360, checked361, checked362, checked363, out364, List.append_assoc]

def out371 : List Schedule := [] ++ (out368.map ([[0, 2], [1, 3], [6], [5], [7], [4]] :: ·) ++
  out361.map ([[0, 2], [1], [3, 6], [5], [7], [4]] :: ·) ++
  out369.map ([[0], [2], [1, 3, 6], [5], [7], [4]] :: ·) ++
  out370.map ([[0], [2], [1, 3, 6], [5, 7], [4]] :: ·) ++ [])

theorem checked371 : fastSearch 5 12 [0, 2, 1, 3, 6, 5, 7, 4] = out371 := by
  rewrite [fastSearch_step, next371]
  have terminal : [0, 2, 1, 3, 6, 5, 7, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2], [1, 3], [6], [5], [7], [4]] = [2, 0, 3, 1, 6, 5, 7, 4] := rfl
  have step1 : afterEvent [[0, 2], [1], [3, 6], [5], [7], [4]] = [2, 0, 1, 6, 3, 5, 7, 4] := rfl
  have step2 : afterEvent [[0], [2], [1, 3, 6], [5], [7], [4]] = [0, 2, 6, 3, 1, 5, 7, 4] := rfl
  have step3 : afterEvent [[0], [2], [1, 3, 6], [5, 7], [4]] = [0, 2, 6, 3, 1, 7, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked368, checked361, checked369, checked370, out371, List.append_assoc]

def out375 : List Schedule := [] ++ (out372.map ([[0, 1, 3], [2], [6], [5], [7], [4]] :: ·) ++
  out61.map ([[0, 1], [3], [2, 6], [5], [7], [4]] :: ·) ++
  out373.map ([[0], [1, 3], [2, 6], [5], [7], [4]] :: ·) ++
  out374.map ([[0, 1, 3], [2], [6], [5, 7], [4]] :: ·) ++ [])

theorem checked375 : fastSearch 5 12 [0, 1, 3, 2, 6, 5, 7, 4] = out375 := by
  rewrite [fastSearch_step, next375]
  have terminal : [0, 1, 3, 2, 6, 5, 7, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 3], [2], [6], [5], [7], [4]] = [3, 1, 0, 2, 6, 5, 7, 4] := rfl
  have step1 : afterEvent [[0, 1], [3], [2, 6], [5], [7], [4]] = [1, 0, 3, 6, 2, 5, 7, 4] := rfl
  have step2 : afterEvent [[0], [1, 3], [2, 6], [5], [7], [4]] = [0, 3, 1, 6, 2, 5, 7, 4] := rfl
  have step3 : afterEvent [[0, 1, 3], [2], [6], [5, 7], [4]] = [3, 1, 0, 2, 6, 7, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked372, checked61, checked373, checked374, out375, List.append_assoc]

def out389 : List Schedule := [] ++ (out376.map ([[0, 1, 2], [6], [3], [5], [7], [4]] :: ·) ++
  out358.map ([[0, 1], [2, 6], [3], [5], [7], [4]] :: ·) ++
  out377.map ([[0], [1, 2, 6], [3], [5], [7], [4]] :: ·) ++
  out378.map ([[0, 1, 2], [6], [3, 5], [7], [4]] :: ·) ++
  out379.map ([[0], [1, 2, 6], [3, 5], [7], [4]] :: ·) ++
  out380.map ([[0, 1, 2, 6], [3, 5], [7], [4]] :: ·) ++
  out381.map ([[0, 1, 2], [6], [3], [5, 7], [4]] :: ·) ++
  out382.map ([[0], [1, 2, 6], [3], [5, 7], [4]] :: ·) ++
  out383.map ([[0, 1, 2, 6], [3], [5, 7], [4]] :: ·) ++
  out384.map ([[0], [1], [2], [6], [3, 5, 7], [4]] :: ·) ++
  out385.map ([[0, 1, 2], [6], [3, 5, 7], [4]] :: ·) ++
  out386.map ([[0, 1], [2, 6], [3, 5, 7], [4]] :: ·) ++
  out387.map ([[0], [1, 2, 6], [3, 5, 7], [4]] :: ·) ++
  out388.map ([[0, 1, 2, 6], [3, 5, 7], [4]] :: ·) ++ [])

theorem checked389 : fastSearch 5 12 [0, 1, 2, 6, 3, 5, 7, 4] = out389 := by
  rewrite [fastSearch_step, next389]
  have terminal : [0, 1, 2, 6, 3, 5, 7, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 2], [6], [3], [5], [7], [4]] = [2, 1, 0, 6, 3, 5, 7, 4] := rfl
  have step1 : afterEvent [[0, 1], [2, 6], [3], [5], [7], [4]] = [1, 0, 6, 2, 3, 5, 7, 4] := rfl
  have step2 : afterEvent [[0], [1, 2, 6], [3], [5], [7], [4]] = [0, 6, 2, 1, 3, 5, 7, 4] := rfl
  have step3 : afterEvent [[0, 1, 2], [6], [3, 5], [7], [4]] = [2, 1, 0, 6, 5, 3, 7, 4] := rfl
  have step4 : afterEvent [[0], [1, 2, 6], [3, 5], [7], [4]] = [0, 6, 2, 1, 5, 3, 7, 4] := rfl
  have step5 : afterEvent [[0, 1, 2, 6], [3, 5], [7], [4]] = [6, 2, 1, 0, 5, 3, 7, 4] := rfl
  have step6 : afterEvent [[0, 1, 2], [6], [3], [5, 7], [4]] = [2, 1, 0, 6, 3, 7, 5, 4] := rfl
  have step7 : afterEvent [[0], [1, 2, 6], [3], [5, 7], [4]] = [0, 6, 2, 1, 3, 7, 5, 4] := rfl
  have step8 : afterEvent [[0, 1, 2, 6], [3], [5, 7], [4]] = [6, 2, 1, 0, 3, 7, 5, 4] := rfl
  have step9 : afterEvent [[0], [1], [2], [6], [3, 5, 7], [4]] = [0, 1, 2, 6, 7, 5, 3, 4] := rfl
  have step10 : afterEvent [[0, 1, 2], [6], [3, 5, 7], [4]] = [2, 1, 0, 6, 7, 5, 3, 4] := rfl
  have step11 : afterEvent [[0, 1], [2, 6], [3, 5, 7], [4]] = [1, 0, 6, 2, 7, 5, 3, 4] := rfl
  have step12 : afterEvent [[0], [1, 2, 6], [3, 5, 7], [4]] = [0, 6, 2, 1, 7, 5, 3, 4] := rfl
  have step13 : afterEvent [[0, 1, 2, 6], [3, 5, 7], [4]] = [6, 2, 1, 0, 7, 5, 3, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]
  simp only [checked376, checked358, checked377, checked378, checked379, checked380, checked381, checked382, checked383, checked384, checked385, checked386, checked387, checked388, out389, List.append_assoc]

def out392 : List Schedule := [] ++ (out2.map ([[0, 1, 2], [3], [6], [5], [4], [7]] :: ·) ++
  out62.map ([[0, 1], [2, 3], [6], [5], [4], [7]] :: ·) ++
  out113.map ([[0], [1, 2, 3], [6], [5], [4], [7]] :: ·) ++
  out359.map ([[0, 1], [2], [3, 6], [5], [4], [7]] :: ·) ++
  out364.map ([[0], [1, 2], [3, 6], [5], [4], [7]] :: ·) ++
  out365.map ([[0], [1], [2, 3, 6], [5], [4], [7]] :: ·) ++
  out366.map ([[0, 1, 2, 3, 6], [5], [4], [7]] :: ·) ++
  out367.map ([[0, 1], [2], [3], [6], [5], [4, 7]] :: ·) ++
  out371.map ([[0], [1, 2], [3], [6], [5], [4, 7]] :: ·) ++
  out375.map ([[0], [1], [2, 3], [6], [5], [4, 7]] :: ·) ++
  out389.map ([[0], [1], [2], [3, 6], [5], [4, 7]] :: ·) ++
  out390.map ([[0, 1, 2], [3, 6], [5], [4, 7]] :: ·) ++
  out391.map ([[0, 1], [2, 3, 6], [5], [4, 7]] :: ·) ++ [])

theorem checked392 : fastSearch 5 13 [0, 1, 2, 3, 6, 5, 4, 7] = out392 := by
  rewrite [fastSearch_step, next392]
  have terminal : [0, 1, 2, 3, 6, 5, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 2], [3], [6], [5], [4], [7]] = [2, 1, 0, 3, 6, 5, 4, 7] := rfl
  have step1 : afterEvent [[0, 1], [2, 3], [6], [5], [4], [7]] = [1, 0, 3, 2, 6, 5, 4, 7] := rfl
  have step2 : afterEvent [[0], [1, 2, 3], [6], [5], [4], [7]] = [0, 3, 2, 1, 6, 5, 4, 7] := rfl
  have step3 : afterEvent [[0, 1], [2], [3, 6], [5], [4], [7]] = [1, 0, 2, 6, 3, 5, 4, 7] := rfl
  have step4 : afterEvent [[0], [1, 2], [3, 6], [5], [4], [7]] = [0, 2, 1, 6, 3, 5, 4, 7] := rfl
  have step5 : afterEvent [[0], [1], [2, 3, 6], [5], [4], [7]] = [0, 1, 6, 3, 2, 5, 4, 7] := rfl
  have step6 : afterEvent [[0, 1, 2, 3, 6], [5], [4], [7]] = [6, 3, 2, 1, 0, 5, 4, 7] := rfl
  have step7 : afterEvent [[0, 1], [2], [3], [6], [5], [4, 7]] = [1, 0, 2, 3, 6, 5, 7, 4] := rfl
  have step8 : afterEvent [[0], [1, 2], [3], [6], [5], [4, 7]] = [0, 2, 1, 3, 6, 5, 7, 4] := rfl
  have step9 : afterEvent [[0], [1], [2, 3], [6], [5], [4, 7]] = [0, 1, 3, 2, 6, 5, 7, 4] := rfl
  have step10 : afterEvent [[0], [1], [2], [3, 6], [5], [4, 7]] = [0, 1, 2, 6, 3, 5, 7, 4] := rfl
  have step11 : afterEvent [[0, 1, 2], [3, 6], [5], [4, 7]] = [2, 1, 0, 6, 3, 5, 7, 4] := rfl
  have step12 : afterEvent [[0, 1], [2, 3, 6], [5], [4, 7]] = [1, 0, 6, 3, 2, 5, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12]
  simp only [checked2, checked62, checked113, checked359, checked364, checked365, checked366, checked367, checked371, checked375, checked389, checked390, checked391, out392, List.append_assoc]

def out397 : List Schedule := [] ++ (out394.map ([[1], [0, 3], [2, 6], [5], [4], [7]] :: ·) ++
  out395.map ([[1], [0, 3], [2], [6], [5], [4, 7]] :: ·) ++
  out396.map ([[1], [0], [3], [2, 6], [5], [4, 7]] :: ·) ++ [])

theorem checked397 : fastSearch 5 13 [1, 0, 3, 2, 6, 5, 4, 7] = out397 := by
  rewrite [fastSearch_step, next397]
  have terminal : [1, 0, 3, 2, 6, 5, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 3], [2, 6], [5], [4], [7]] = [1, 3, 0, 6, 2, 5, 4, 7] := rfl
  have step1 : afterEvent [[1], [0, 3], [2], [6], [5], [4, 7]] = [1, 3, 0, 2, 6, 5, 7, 4] := rfl
  have step2 : afterEvent [[1], [0], [3], [2, 6], [5], [4, 7]] = [1, 0, 3, 6, 2, 5, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked394, checked395, checked396, out397, List.append_assoc]

def out414 : List Schedule := [] ++ (out410.map ([[1, 3], [2], [0, 4], [7], [5], [6]] :: ·) ++
  out411.map ([[1, 3], [2], [0], [4, 7], [5], [6]] :: ·) ++
  out412.map ([[1], [3], [2], [0, 4, 7], [5], [6]] :: ·) ++
  out413.map ([[1], [3], [2], [0, 4, 7], [5, 6]] :: ·) ++ [])

theorem checked414 : fastSearch 5 12 [1, 3, 2, 0, 4, 7, 5, 6] = out414 := by
  rewrite [fastSearch_step, next414]
  have terminal : [1, 3, 2, 0, 4, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [2], [0, 4], [7], [5], [6]] = [3, 1, 2, 4, 0, 7, 5, 6] := rfl
  have step1 : afterEvent [[1, 3], [2], [0], [4, 7], [5], [6]] = [3, 1, 2, 0, 7, 4, 5, 6] := rfl
  have step2 : afterEvent [[1], [3], [2], [0, 4, 7], [5], [6]] = [1, 3, 2, 7, 4, 0, 5, 6] := rfl
  have step3 : afterEvent [[1], [3], [2], [0, 4, 7], [5, 6]] = [1, 3, 2, 7, 4, 0, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked410, checked411, checked412, checked413, out414, List.append_assoc]

def out423 : List Schedule := [] ++ (out417.map ([[1], [0, 2, 3], [7], [5], [4], [6]] :: ·) ++
  out418.map ([[1], [0, 2], [3, 7], [5], [4], [6]] :: ·) ++
  out419.map ([[1], [0], [2, 3, 7], [5], [4], [6]] :: ·) ++
  out420.map ([[1], [0, 2], [3], [7], [5], [4, 6]] :: ·) ++
  out421.map ([[1], [0], [2, 3], [7], [5], [4, 6]] :: ·) ++
  out422.map ([[1], [0], [2], [3, 7], [5], [4, 6]] :: ·) ++ [])

theorem checked423 : fastSearch 5 12 [1, 0, 2, 3, 7, 5, 4, 6] = out423 := by
  rewrite [fastSearch_step, next423]
  have terminal : [1, 0, 2, 3, 7, 5, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 3], [7], [5], [4], [6]] = [1, 3, 2, 0, 7, 5, 4, 6] := rfl
  have step1 : afterEvent [[1], [0, 2], [3, 7], [5], [4], [6]] = [1, 2, 0, 7, 3, 5, 4, 6] := rfl
  have step2 : afterEvent [[1], [0], [2, 3, 7], [5], [4], [6]] = [1, 0, 7, 3, 2, 5, 4, 6] := rfl
  have step3 : afterEvent [[1], [0, 2], [3], [7], [5], [4, 6]] = [1, 2, 0, 3, 7, 5, 6, 4] := rfl
  have step4 : afterEvent [[1], [0], [2, 3], [7], [5], [4, 6]] = [1, 0, 3, 2, 7, 5, 6, 4] := rfl
  have step5 : afterEvent [[1], [0], [2], [3, 7], [5], [4, 6]] = [1, 0, 2, 7, 3, 5, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5]
  simp only [checked417, checked418, checked419, checked420, checked421, checked422, out423, List.append_assoc]

def out428 : List Schedule := [] ++ (out407.map ([[1], [0, 2, 3], [4], [5], [7], [6]] :: ·) ++
  out172.map ([[1], [0, 2], [3, 4], [5], [7], [6]] :: ·) ++
  out285.map ([[1], [0], [2, 3, 4], [5], [7], [6]] :: ·) ++
  out408.map ([[1], [0, 2, 3], [4, 5], [7], [6]] :: ·) ++
  out409.map ([[1], [0, 2, 3, 4, 5], [7], [6]] :: ·) ++
  out414.map ([[1], [0, 2, 3], [4], [5, 7], [6]] :: ·) ++
  out415.map ([[1], [0], [2, 3, 4], [5, 7], [6]] :: ·) ++
  out416.map ([[1], [0, 2, 3, 4], [5, 7], [6]] :: ·) ++
  out423.map ([[1], [0], [2], [3], [4, 5, 7], [6]] :: ·) ++
  out424.map ([[1], [0, 2, 3], [4, 5, 7], [6]] :: ·) ++
  out425.map ([[1], [0, 2], [3, 4, 5, 7], [6]] :: ·) ++
  out426.map ([[1], [0], [2, 3, 4, 5, 7], [6]] :: ·) ++
  out427.map ([[1], [0, 2, 3, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked428 : fastSearch 5 13 [1, 0, 2, 3, 4, 5, 7, 6] = out428 := by
  rewrite [fastSearch_step, next428]
  have terminal : [1, 0, 2, 3, 4, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 3], [4], [5], [7], [6]] = [1, 3, 2, 0, 4, 5, 7, 6] := rfl
  have step1 : afterEvent [[1], [0, 2], [3, 4], [5], [7], [6]] = [1, 2, 0, 4, 3, 5, 7, 6] := rfl
  have step2 : afterEvent [[1], [0], [2, 3, 4], [5], [7], [6]] = [1, 0, 4, 3, 2, 5, 7, 6] := rfl
  have step3 : afterEvent [[1], [0, 2, 3], [4, 5], [7], [6]] = [1, 3, 2, 0, 5, 4, 7, 6] := rfl
  have step4 : afterEvent [[1], [0, 2, 3, 4, 5], [7], [6]] = [1, 5, 4, 3, 2, 0, 7, 6] := rfl
  have step5 : afterEvent [[1], [0, 2, 3], [4], [5, 7], [6]] = [1, 3, 2, 0, 4, 7, 5, 6] := rfl
  have step6 : afterEvent [[1], [0], [2, 3, 4], [5, 7], [6]] = [1, 0, 4, 3, 2, 7, 5, 6] := rfl
  have step7 : afterEvent [[1], [0, 2, 3, 4], [5, 7], [6]] = [1, 4, 3, 2, 0, 7, 5, 6] := rfl
  have step8 : afterEvent [[1], [0], [2], [3], [4, 5, 7], [6]] = [1, 0, 2, 3, 7, 5, 4, 6] := rfl
  have step9 : afterEvent [[1], [0, 2, 3], [4, 5, 7], [6]] = [1, 3, 2, 0, 7, 5, 4, 6] := rfl
  have step10 : afterEvent [[1], [0, 2], [3, 4, 5, 7], [6]] = [1, 2, 0, 7, 5, 4, 3, 6] := rfl
  have step11 : afterEvent [[1], [0], [2, 3, 4, 5, 7], [6]] = [1, 0, 7, 5, 4, 3, 2, 6] := rfl
  have step12 : afterEvent [[1], [0, 2, 3, 4, 5, 7], [6]] = [1, 7, 5, 4, 3, 2, 0, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12]
  simp only [checked407, checked172, checked285, checked408, checked409, checked414, checked415, checked416, checked423, checked424, checked425, checked426, checked427, out428, List.append_assoc]

def out437 : List Schedule := [] ++ (out430.map ([[2, 3], [0, 4], [7], [5], [1], [6]] :: ·) ++
  out431.map ([[2, 3], [0], [4, 7], [5], [1], [6]] :: ·) ++
  out432.map ([[2], [3], [0, 4, 7], [5], [1], [6]] :: ·) ++
  out433.map ([[2, 3], [0], [4], [7], [5], [1, 6]] :: ·) ++
  out434.map ([[2], [3], [0, 4], [7], [5], [1, 6]] :: ·) ++
  out435.map ([[2], [3], [0], [4, 7], [5], [1, 6]] :: ·) ++
  out436.map ([[2, 3], [0, 4, 7], [5], [1, 6]] :: ·) ++ [])

theorem checked437 : fastSearch 5 10 [2, 3, 0, 4, 7, 5, 1, 6] = out437 := by
  rewrite [fastSearch_step, next437]
  have terminal : [2, 3, 0, 4, 7, 5, 1, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2, 3], [0, 4], [7], [5], [1], [6]] = [3, 2, 4, 0, 7, 5, 1, 6] := rfl
  have step1 : afterEvent [[2, 3], [0], [4, 7], [5], [1], [6]] = [3, 2, 0, 7, 4, 5, 1, 6] := rfl
  have step2 : afterEvent [[2], [3], [0, 4, 7], [5], [1], [6]] = [2, 3, 7, 4, 0, 5, 1, 6] := rfl
  have step3 : afterEvent [[2, 3], [0], [4], [7], [5], [1, 6]] = [3, 2, 0, 4, 7, 5, 6, 1] := rfl
  have step4 : afterEvent [[2], [3], [0, 4], [7], [5], [1, 6]] = [2, 3, 4, 0, 7, 5, 6, 1] := rfl
  have step5 : afterEvent [[2], [3], [0], [4, 7], [5], [1, 6]] = [2, 3, 0, 7, 4, 5, 6, 1] := rfl
  have step6 : afterEvent [[2, 3], [0, 4, 7], [5], [1, 6]] = [3, 2, 7, 4, 0, 5, 6, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked430, checked431, checked432, checked433, checked434, checked435, checked436, out437, List.append_assoc]

def out439 : List Schedule := [] ++ (out429.map ([[2, 3], [0, 4], [1], [5], [7], [6]] :: ·) ++
  out437.map ([[2], [3], [0], [4], [1, 5, 7], [6]] :: ·) ++
  out438.map ([[2, 3], [0, 4], [1, 5, 7], [6]] :: ·) ++ [])

theorem checked439 : fastSearch 5 11 [2, 3, 0, 4, 1, 5, 7, 6] = out439 := by
  rewrite [fastSearch_step, next439]
  have terminal : [2, 3, 0, 4, 1, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2, 3], [0, 4], [1], [5], [7], [6]] = [3, 2, 4, 0, 1, 5, 7, 6] := rfl
  have step1 : afterEvent [[2], [3], [0], [4], [1, 5, 7], [6]] = [2, 3, 0, 4, 7, 5, 1, 6] := rfl
  have step2 : afterEvent [[2, 3], [0, 4], [1, 5, 7], [6]] = [3, 2, 4, 0, 7, 5, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked429, checked437, checked438, out439, List.append_assoc]

def out442 : List Schedule := [] ++ (out439.map ([[2], [0, 3], [1, 4], [5], [7], [6]] :: ·) ++
  out440.map ([[2], [0], [3], [1], [4, 5, 7], [6]] :: ·) ++
  out441.map ([[2], [0, 3], [1, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked442 : fastSearch 5 12 [2, 0, 3, 1, 4, 5, 7, 6] = out442 := by
  rewrite [fastSearch_step, next442]
  have terminal : [2, 0, 3, 1, 4, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 3], [1, 4], [5], [7], [6]] = [2, 3, 0, 4, 1, 5, 7, 6] := rfl
  have step1 : afterEvent [[2], [0], [3], [1], [4, 5, 7], [6]] = [2, 0, 3, 1, 7, 5, 4, 6] := rfl
  have step2 : afterEvent [[2], [0, 3], [1, 4, 5, 7], [6]] = [2, 3, 0, 7, 5, 4, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked439, checked440, checked441, out442, List.append_assoc]

def out453 : List Schedule := [] ++ (out446.map ([[0, 2, 4], [3], [7], [5], [1], [6]] :: ·) ++
  out447.map ([[0, 2], [4], [3, 7], [5], [1], [6]] :: ·) ++
  out448.map ([[0], [2, 4], [3, 7], [5], [1], [6]] :: ·) ++
  out449.map ([[0, 2], [4], [3], [7], [5], [1, 6]] :: ·) ++
  out450.map ([[0], [2, 4], [3], [7], [5], [1, 6]] :: ·) ++
  out451.map ([[0], [2], [4], [3, 7], [5], [1, 6]] :: ·) ++
  out452.map ([[0, 2, 4], [3, 7], [5], [1, 6]] :: ·) ++ [])

theorem checked453 : fastSearch 5 11 [0, 2, 4, 3, 7, 5, 1, 6] = out453 := by
  rewrite [fastSearch_step, next453]
  have terminal : [0, 2, 4, 3, 7, 5, 1, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 4], [3], [7], [5], [1], [6]] = [4, 2, 0, 3, 7, 5, 1, 6] := rfl
  have step1 : afterEvent [[0, 2], [4], [3, 7], [5], [1], [6]] = [2, 0, 4, 7, 3, 5, 1, 6] := rfl
  have step2 : afterEvent [[0], [2, 4], [3, 7], [5], [1], [6]] = [0, 4, 2, 7, 3, 5, 1, 6] := rfl
  have step3 : afterEvent [[0, 2], [4], [3], [7], [5], [1, 6]] = [2, 0, 4, 3, 7, 5, 6, 1] := rfl
  have step4 : afterEvent [[0], [2, 4], [3], [7], [5], [1, 6]] = [0, 4, 2, 3, 7, 5, 6, 1] := rfl
  have step5 : afterEvent [[0], [2], [4], [3, 7], [5], [1, 6]] = [0, 2, 4, 7, 3, 5, 6, 1] := rfl
  have step6 : afterEvent [[0, 2, 4], [3, 7], [5], [1, 6]] = [4, 2, 0, 7, 3, 5, 6, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked446, checked447, checked448, checked449, checked450, checked451, checked452, out453, List.append_assoc]

def out455 : List Schedule := [] ++ (out443.map ([[0, 2, 4], [3], [1], [5], [7], [6]] :: ·) ++
  out444.map ([[0, 2, 4], [3], [1, 5], [7], [6]] :: ·) ++
  out445.map ([[0, 2, 4], [3], [1], [5, 7], [6]] :: ·) ++
  out453.map ([[0], [2], [4], [3], [1, 5, 7], [6]] :: ·) ++
  out454.map ([[0, 2, 4], [3], [1, 5, 7], [6]] :: ·) ++ [])

theorem checked455 : fastSearch 5 12 [0, 2, 4, 3, 1, 5, 7, 6] = out455 := by
  rewrite [fastSearch_step, next455]
  have terminal : [0, 2, 4, 3, 1, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 4], [3], [1], [5], [7], [6]] = [4, 2, 0, 3, 1, 5, 7, 6] := rfl
  have step1 : afterEvent [[0, 2, 4], [3], [1, 5], [7], [6]] = [4, 2, 0, 3, 5, 1, 7, 6] := rfl
  have step2 : afterEvent [[0, 2, 4], [3], [1], [5, 7], [6]] = [4, 2, 0, 3, 1, 7, 5, 6] := rfl
  have step3 : afterEvent [[0], [2], [4], [3], [1, 5, 7], [6]] = [0, 2, 4, 3, 7, 5, 1, 6] := rfl
  have step4 : afterEvent [[0, 2, 4], [3], [1, 5, 7], [6]] = [4, 2, 0, 3, 7, 5, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4]
  simp only [checked443, checked444, checked445, checked453, checked454, out455, List.append_assoc]

def out460 : List Schedule := [] ++ (out445.map ([[0, 2, 4], [3], [1], [7], [5], [6]] :: ·) ++
  out457.map ([[0, 2], [4], [3], [1, 7], [5], [6]] :: ·) ++
  out458.map ([[0], [2, 4], [3], [1, 7], [5], [6]] :: ·) ++
  out459.map ([[0, 2, 4], [3], [1], [7], [5, 6]] :: ·) ++ [])

theorem checked460 : fastSearch 5 12 [0, 2, 4, 3, 1, 7, 5, 6] = out460 := by
  rewrite [fastSearch_step, next460]
  have terminal : [0, 2, 4, 3, 1, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 4], [3], [1], [7], [5], [6]] = [4, 2, 0, 3, 1, 7, 5, 6] := rfl
  have step1 : afterEvent [[0, 2], [4], [3], [1, 7], [5], [6]] = [2, 0, 4, 3, 7, 1, 5, 6] := rfl
  have step2 : afterEvent [[0], [2, 4], [3], [1, 7], [5], [6]] = [0, 4, 2, 3, 7, 1, 5, 6] := rfl
  have step3 : afterEvent [[0, 2, 4], [3], [1], [7], [5, 6]] = [4, 2, 0, 3, 1, 7, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked445, checked457, checked458, checked459, out460, List.append_assoc]

def out467 : List Schedule := [] ++ (out440.map ([[0, 2], [1, 3], [7], [5], [4], [6]] :: ·) ++
  out461.map ([[0, 2], [1], [3, 7], [5], [4], [6]] :: ·) ++
  out462.map ([[0], [2], [1, 3, 7], [5], [4], [6]] :: ·) ++
  out463.map ([[0, 2], [1], [3], [7], [5], [4, 6]] :: ·) ++
  out464.map ([[0], [2], [1, 3], [7], [5], [4, 6]] :: ·) ++
  out465.map ([[0], [2], [1], [3, 7], [5], [4, 6]] :: ·) ++
  out466.map ([[0, 2], [1, 3, 7], [5], [4, 6]] :: ·) ++ [])

theorem checked467 : fastSearch 5 12 [0, 2, 1, 3, 7, 5, 4, 6] = out467 := by
  rewrite [fastSearch_step, next467]
  have terminal : [0, 2, 1, 3, 7, 5, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2], [1, 3], [7], [5], [4], [6]] = [2, 0, 3, 1, 7, 5, 4, 6] := rfl
  have step1 : afterEvent [[0, 2], [1], [3, 7], [5], [4], [6]] = [2, 0, 1, 7, 3, 5, 4, 6] := rfl
  have step2 : afterEvent [[0], [2], [1, 3, 7], [5], [4], [6]] = [0, 2, 7, 3, 1, 5, 4, 6] := rfl
  have step3 : afterEvent [[0, 2], [1], [3], [7], [5], [4, 6]] = [2, 0, 1, 3, 7, 5, 6, 4] := rfl
  have step4 : afterEvent [[0], [2], [1, 3], [7], [5], [4, 6]] = [0, 2, 3, 1, 7, 5, 6, 4] := rfl
  have step5 : afterEvent [[0], [2], [1], [3, 7], [5], [4, 6]] = [0, 2, 1, 7, 3, 5, 6, 4] := rfl
  have step6 : afterEvent [[0, 2], [1, 3, 7], [5], [4, 6]] = [2, 0, 7, 3, 1, 5, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked440, checked461, checked462, checked463, checked464, checked465, checked466, out467, List.append_assoc]

def out472 : List Schedule := [] ++ (out442.map ([[0, 2], [1, 3], [4], [5], [7], [6]] :: ·) ++
  out228.map ([[0, 2], [1], [3, 4], [5], [7], [6]] :: ·) ++
  out455.map ([[0], [2], [1, 3, 4], [5], [7], [6]] :: ·) ++
  out456.map ([[0, 2], [1, 3, 4, 5], [7], [6]] :: ·) ++
  out460.map ([[0], [2], [1, 3, 4], [5, 7], [6]] :: ·) ++
  out467.map ([[0], [2], [1], [3], [4, 5, 7], [6]] :: ·) ++
  out468.map ([[0, 2], [1, 3], [4, 5, 7], [6]] :: ·) ++
  out469.map ([[0, 2], [1], [3, 4, 5, 7], [6]] :: ·) ++
  out470.map ([[0], [2], [1, 3, 4, 5, 7], [6]] :: ·) ++
  out471.map ([[0, 2], [1, 3, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked472 : fastSearch 5 13 [0, 2, 1, 3, 4, 5, 7, 6] = out472 := by
  rewrite [fastSearch_step, next472]
  have terminal : [0, 2, 1, 3, 4, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2], [1, 3], [4], [5], [7], [6]] = [2, 0, 3, 1, 4, 5, 7, 6] := rfl
  have step1 : afterEvent [[0, 2], [1], [3, 4], [5], [7], [6]] = [2, 0, 1, 4, 3, 5, 7, 6] := rfl
  have step2 : afterEvent [[0], [2], [1, 3, 4], [5], [7], [6]] = [0, 2, 4, 3, 1, 5, 7, 6] := rfl
  have step3 : afterEvent [[0, 2], [1, 3, 4, 5], [7], [6]] = [2, 0, 5, 4, 3, 1, 7, 6] := rfl
  have step4 : afterEvent [[0], [2], [1, 3, 4], [5, 7], [6]] = [0, 2, 4, 3, 1, 7, 5, 6] := rfl
  have step5 : afterEvent [[0], [2], [1], [3], [4, 5, 7], [6]] = [0, 2, 1, 3, 7, 5, 4, 6] := rfl
  have step6 : afterEvent [[0, 2], [1, 3], [4, 5, 7], [6]] = [2, 0, 3, 1, 7, 5, 4, 6] := rfl
  have step7 : afterEvent [[0, 2], [1], [3, 4, 5, 7], [6]] = [2, 0, 1, 7, 5, 4, 3, 6] := rfl
  have step8 : afterEvent [[0], [2], [1, 3, 4, 5, 7], [6]] = [0, 2, 7, 5, 4, 3, 1, 6] := rfl
  have step9 : afterEvent [[0, 2], [1, 3, 4, 5, 7], [6]] = [2, 0, 7, 5, 4, 3, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked442, checked228, checked455, checked456, checked460, checked467, checked468, checked469, checked470, checked471, out472, List.append_assoc]

def out477 : List Schedule := [] ++ (out474.map ([[3], [0, 4], [1, 2], [5], [7], [6]] :: ·) ++
  out475.map ([[3], [0], [4], [1], [2, 5, 7], [6]] :: ·) ++
  out476.map ([[3], [0, 4], [1, 2, 5, 7], [6]] :: ·) ++ [])

theorem checked477 : fastSearch 5 11 [3, 0, 4, 1, 2, 5, 7, 6] = out477 := by
  rewrite [fastSearch_step, next477]
  have terminal : [3, 0, 4, 1, 2, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [0, 4], [1, 2], [5], [7], [6]] = [3, 4, 0, 2, 1, 5, 7, 6] := rfl
  have step1 : afterEvent [[3], [0], [4], [1], [2, 5, 7], [6]] = [3, 0, 4, 1, 7, 5, 2, 6] := rfl
  have step2 : afterEvent [[3], [0, 4], [1, 2, 5, 7], [6]] = [3, 4, 0, 7, 5, 2, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked474, checked475, checked476, out477, List.append_assoc]

def out484 : List Schedule := [] ++ (out475.map ([[0, 3], [1, 4], [7], [5], [2], [6]] :: ·) ++
  out478.map ([[0, 3], [1], [4, 7], [5], [2], [6]] :: ·) ++
  out479.map ([[0], [3], [1, 4, 7], [5], [2], [6]] :: ·) ++
  out480.map ([[0, 3], [1], [4], [7], [5], [2, 6]] :: ·) ++
  out481.map ([[0], [3], [1, 4], [7], [5], [2, 6]] :: ·) ++
  out482.map ([[0], [3], [1], [4, 7], [5], [2, 6]] :: ·) ++
  out483.map ([[0, 3], [1, 4, 7], [5], [2, 6]] :: ·) ++ [])

theorem checked484 : fastSearch 5 11 [0, 3, 1, 4, 7, 5, 2, 6] = out484 := by
  rewrite [fastSearch_step, next484]
  have terminal : [0, 3, 1, 4, 7, 5, 2, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [1, 4], [7], [5], [2], [6]] = [3, 0, 4, 1, 7, 5, 2, 6] := rfl
  have step1 : afterEvent [[0, 3], [1], [4, 7], [5], [2], [6]] = [3, 0, 1, 7, 4, 5, 2, 6] := rfl
  have step2 : afterEvent [[0], [3], [1, 4, 7], [5], [2], [6]] = [0, 3, 7, 4, 1, 5, 2, 6] := rfl
  have step3 : afterEvent [[0, 3], [1], [4], [7], [5], [2, 6]] = [3, 0, 1, 4, 7, 5, 6, 2] := rfl
  have step4 : afterEvent [[0], [3], [1, 4], [7], [5], [2, 6]] = [0, 3, 4, 1, 7, 5, 6, 2] := rfl
  have step5 : afterEvent [[0], [3], [1], [4, 7], [5], [2, 6]] = [0, 3, 1, 7, 4, 5, 6, 2] := rfl
  have step6 : afterEvent [[0, 3], [1, 4, 7], [5], [2, 6]] = [3, 0, 7, 4, 1, 5, 6, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked475, checked478, checked479, checked480, checked481, checked482, checked483, out484, List.append_assoc]

def out486 : List Schedule := [] ++ (out477.map ([[0, 3], [1, 4], [2], [5], [7], [6]] :: ·) ++
  out484.map ([[0], [3], [1], [4], [2, 5, 7], [6]] :: ·) ++
  out485.map ([[0, 3], [1, 4], [2, 5, 7], [6]] :: ·) ++ [])

theorem checked486 : fastSearch 5 12 [0, 3, 1, 4, 2, 5, 7, 6] = out486 := by
  rewrite [fastSearch_step, next486]
  have terminal : [0, 3, 1, 4, 2, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [1, 4], [2], [5], [7], [6]] = [3, 0, 4, 1, 2, 5, 7, 6] := rfl
  have step1 : afterEvent [[0], [3], [1], [4], [2, 5, 7], [6]] = [0, 3, 1, 4, 7, 5, 2, 6] := rfl
  have step2 : afterEvent [[0, 3], [1, 4], [2, 5, 7], [6]] = [3, 0, 4, 1, 7, 5, 2, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked477, checked484, checked485, out486, List.append_assoc]

def out496 : List Schedule := [] ++ (out490.map ([[0, 1, 3], [2], [7], [5], [4], [6]] :: ·) ++
  out491.map ([[0, 1], [3], [2, 7], [5], [4], [6]] :: ·) ++
  out492.map ([[0], [1, 3], [2, 7], [5], [4], [6]] :: ·) ++
  out421.map ([[0, 1], [3], [2], [7], [5], [4, 6]] :: ·) ++
  out493.map ([[0], [1, 3], [2], [7], [5], [4, 6]] :: ·) ++
  out494.map ([[0], [1], [3], [2, 7], [5], [4, 6]] :: ·) ++
  out495.map ([[0, 1, 3], [2, 7], [5], [4, 6]] :: ·) ++ [])

theorem checked496 : fastSearch 5 12 [0, 1, 3, 2, 7, 5, 4, 6] = out496 := by
  rewrite [fastSearch_step, next496]
  have terminal : [0, 1, 3, 2, 7, 5, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 3], [2], [7], [5], [4], [6]] = [3, 1, 0, 2, 7, 5, 4, 6] := rfl
  have step1 : afterEvent [[0, 1], [3], [2, 7], [5], [4], [6]] = [1, 0, 3, 7, 2, 5, 4, 6] := rfl
  have step2 : afterEvent [[0], [1, 3], [2, 7], [5], [4], [6]] = [0, 3, 1, 7, 2, 5, 4, 6] := rfl
  have step3 : afterEvent [[0, 1], [3], [2], [7], [5], [4, 6]] = [1, 0, 3, 2, 7, 5, 6, 4] := rfl
  have step4 : afterEvent [[0], [1, 3], [2], [7], [5], [4, 6]] = [0, 3, 1, 2, 7, 5, 6, 4] := rfl
  have step5 : afterEvent [[0], [1], [3], [2, 7], [5], [4, 6]] = [0, 1, 3, 7, 2, 5, 6, 4] := rfl
  have step6 : afterEvent [[0, 1, 3], [2, 7], [5], [4, 6]] = [3, 1, 0, 7, 2, 5, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked490, checked491, checked492, checked421, checked493, checked494, checked495, out496, List.append_assoc]

def out501 : List Schedule := [] ++ (out473.map ([[0, 1, 3], [2], [4], [5], [7], [6]] :: ·) ++
  out85.map ([[0, 1], [3], [2, 4], [5], [7], [6]] :: ·) ++
  out486.map ([[0], [1, 3], [2, 4], [5], [7], [6]] :: ·) ++
  out487.map ([[0, 1, 3], [2], [4, 5], [7], [6]] :: ·) ++
  out488.map ([[0, 1, 3], [2, 4, 5], [7], [6]] :: ·) ++
  out489.map ([[0, 1, 3], [2], [4], [5, 7], [6]] :: ·) ++
  out496.map ([[0], [1], [3], [2], [4, 5, 7], [6]] :: ·) ++
  out497.map ([[0, 1, 3], [2], [4, 5, 7], [6]] :: ·) ++
  out498.map ([[0, 1], [3], [2, 4, 5, 7], [6]] :: ·) ++
  out499.map ([[0], [1, 3], [2, 4, 5, 7], [6]] :: ·) ++
  out500.map ([[0, 1, 3], [2, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked501 : fastSearch 5 13 [0, 1, 3, 2, 4, 5, 7, 6] = out501 := by
  rewrite [fastSearch_step, next501]
  have terminal : [0, 1, 3, 2, 4, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 3], [2], [4], [5], [7], [6]] = [3, 1, 0, 2, 4, 5, 7, 6] := rfl
  have step1 : afterEvent [[0, 1], [3], [2, 4], [5], [7], [6]] = [1, 0, 3, 4, 2, 5, 7, 6] := rfl
  have step2 : afterEvent [[0], [1, 3], [2, 4], [5], [7], [6]] = [0, 3, 1, 4, 2, 5, 7, 6] := rfl
  have step3 : afterEvent [[0, 1, 3], [2], [4, 5], [7], [6]] = [3, 1, 0, 2, 5, 4, 7, 6] := rfl
  have step4 : afterEvent [[0, 1, 3], [2, 4, 5], [7], [6]] = [3, 1, 0, 5, 4, 2, 7, 6] := rfl
  have step5 : afterEvent [[0, 1, 3], [2], [4], [5, 7], [6]] = [3, 1, 0, 2, 4, 7, 5, 6] := rfl
  have step6 : afterEvent [[0], [1], [3], [2], [4, 5, 7], [6]] = [0, 1, 3, 2, 7, 5, 4, 6] := rfl
  have step7 : afterEvent [[0, 1, 3], [2], [4, 5, 7], [6]] = [3, 1, 0, 2, 7, 5, 4, 6] := rfl
  have step8 : afterEvent [[0, 1], [3], [2, 4, 5, 7], [6]] = [1, 0, 3, 7, 5, 4, 2, 6] := rfl
  have step9 : afterEvent [[0], [1, 3], [2, 4, 5, 7], [6]] = [0, 3, 1, 7, 5, 4, 2, 6] := rfl
  have step10 : afterEvent [[0, 1, 3], [2, 4, 5, 7], [6]] = [3, 1, 0, 7, 5, 4, 2, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked473, checked85, checked486, checked487, checked488, checked489, checked496, checked497, checked498, checked499, checked500, out501, List.append_assoc]

end MarkedDeterminantCoverage5
