/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/Paths/Part02
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/Paths/Part02.checked234
   digest: Combine exact sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.Paths.Part01

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0

attribute [local irreducible] fastSearch

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out234 : List Schedule := [] ++ (out227.map ([[1, 5], [0], [3], [2, 6], [4], [7]] :: ·) ++
  out228.map ([[1, 5], [0], [3], [2], [6], [4, 7]] :: ·) ++
  out232.map ([[1], [5], [0], [3], [2, 6], [4, 7]] :: ·) ++
  out233.map ([[1, 5], [0, 3], [2, 6], [4, 7]] :: ·) ++ [])

theorem checked234 : fastSearch 3 11 [1, 5, 0, 3, 2, 6, 4, 7] = out234 := by
  rewrite [fastSearch_step, next234]
  have terminal : [1, 5, 0, 3, 2, 6, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 5], [0], [3], [2, 6], [4], [7]] = [5, 1, 0, 3, 6, 2, 4, 7] := rfl
  have step1 : afterEvent [[1, 5], [0], [3], [2], [6], [4, 7]] = [5, 1, 0, 3, 2, 6, 7, 4] := rfl
  have step2 : afterEvent [[1], [5], [0], [3], [2, 6], [4, 7]] = [1, 5, 0, 3, 6, 2, 7, 4] := rfl
  have step3 : afterEvent [[1, 5], [0, 3], [2, 6], [4, 7]] = [5, 1, 3, 0, 6, 2, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked227, checked228, checked232, checked233, out234, List.append_assoc]

def out239 : List Schedule := [] ++ (out219.map ([[1, 5], [0], [3], [2, 4], [7], [6]] :: ·) ++
  out236.map ([[1, 5], [0], [3], [2], [4, 7], [6]] :: ·) ++
  out237.map ([[1], [5], [0], [3], [2, 4, 7], [6]] :: ·) ++
  out238.map ([[1], [5], [0, 3], [2, 4, 7], [6]] :: ·) ++ [])

theorem checked239 : fastSearch 3 11 [1, 5, 0, 3, 2, 4, 7, 6] = out239 := by
  rewrite [fastSearch_step, next239]
  have terminal : [1, 5, 0, 3, 2, 4, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 5], [0], [3], [2, 4], [7], [6]] = [5, 1, 0, 3, 4, 2, 7, 6] := rfl
  have step1 : afterEvent [[1, 5], [0], [3], [2], [4, 7], [6]] = [5, 1, 0, 3, 2, 7, 4, 6] := rfl
  have step2 : afterEvent [[1], [5], [0], [3], [2, 4, 7], [6]] = [1, 5, 0, 3, 7, 4, 2, 6] := rfl
  have step3 : afterEvent [[1], [5], [0, 3], [2, 4, 7], [6]] = [1, 5, 3, 0, 7, 4, 2, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked219, checked236, checked237, checked238, out239, List.append_assoc]

def out242 : List Schedule := [] ++ (out226.map ([[1], [0, 5], [3], [2, 4], [6], [7]] :: ·) ++
  out234.map ([[1], [0, 5], [3], [2], [4, 6], [7]] :: ·) ++
  out235.map ([[1], [0], [5], [3], [2, 4, 6], [7]] :: ·) ++
  out239.map ([[1], [0, 5], [3], [2], [4], [6, 7]] :: ·) ++
  out240.map ([[1], [0], [5], [3], [2, 4], [6, 7]] :: ·) ++
  out241.map ([[1], [0], [5], [3], [2], [4, 6, 7]] :: ·) ++ [])

theorem checked242 : fastSearch 3 12 [1, 0, 5, 3, 2, 4, 6, 7] = out242 := by
  rewrite [fastSearch_step, next242]
  have terminal : [1, 0, 5, 3, 2, 4, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 5], [3], [2, 4], [6], [7]] = [1, 5, 0, 3, 4, 2, 6, 7] := rfl
  have step1 : afterEvent [[1], [0, 5], [3], [2], [4, 6], [7]] = [1, 5, 0, 3, 2, 6, 4, 7] := rfl
  have step2 : afterEvent [[1], [0], [5], [3], [2, 4, 6], [7]] = [1, 0, 5, 3, 6, 4, 2, 7] := rfl
  have step3 : afterEvent [[1], [0, 5], [3], [2], [4], [6, 7]] = [1, 5, 0, 3, 2, 4, 7, 6] := rfl
  have step4 : afterEvent [[1], [0], [5], [3], [2, 4], [6, 7]] = [1, 0, 5, 3, 4, 2, 7, 6] := rfl
  have step5 : afterEvent [[1], [0], [5], [3], [2], [4, 6, 7]] = [1, 0, 5, 3, 2, 7, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5]
  simp only [checked226, checked234, checked235, checked239, checked240, checked241, out242, List.append_assoc]

def out255 : List Schedule := [] ++ (out245.map ([[1], [5], [2, 3, 6], [0], [4], [7]] :: ·) ++
  out246.map ([[1, 5], [2], [3], [6], [0, 4], [7]] :: ·) ++
  out247.map ([[1, 5], [2, 3, 6], [0, 4], [7]] :: ·) ++
  out248.map ([[1, 5], [2], [3], [6], [0], [4, 7]] :: ·) ++
  out249.map ([[1, 5], [2, 3, 6], [0], [4, 7]] :: ·) ++
  out250.map ([[1], [5], [2], [3], [6], [0, 4, 7]] :: ·) ++
  out251.map ([[1], [5], [2, 3], [6], [0, 4, 7]] :: ·) ++
  out252.map ([[1], [5], [2], [3, 6], [0, 4, 7]] :: ·) ++
  out253.map ([[1], [5], [2, 3, 6], [0, 4, 7]] :: ·) ++
  out254.map ([[1, 5], [2, 3, 6], [0, 4, 7]] :: ·) ++ [])

theorem checked255 : fastSearch 3 10 [1, 5, 2, 3, 6, 0, 4, 7] = out255 := by
  rewrite [fastSearch_step, next255]
  have terminal : [1, 5, 2, 3, 6, 0, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [5], [2, 3, 6], [0], [4], [7]] = [1, 5, 6, 3, 2, 0, 4, 7] := rfl
  have step1 : afterEvent [[1, 5], [2], [3], [6], [0, 4], [7]] = [5, 1, 2, 3, 6, 4, 0, 7] := rfl
  have step2 : afterEvent [[1, 5], [2, 3, 6], [0, 4], [7]] = [5, 1, 6, 3, 2, 4, 0, 7] := rfl
  have step3 : afterEvent [[1, 5], [2], [3], [6], [0], [4, 7]] = [5, 1, 2, 3, 6, 0, 7, 4] := rfl
  have step4 : afterEvent [[1, 5], [2, 3, 6], [0], [4, 7]] = [5, 1, 6, 3, 2, 0, 7, 4] := rfl
  have step5 : afterEvent [[1], [5], [2], [3], [6], [0, 4, 7]] = [1, 5, 2, 3, 6, 7, 4, 0] := rfl
  have step6 : afterEvent [[1], [5], [2, 3], [6], [0, 4, 7]] = [1, 5, 3, 2, 6, 7, 4, 0] := rfl
  have step7 : afterEvent [[1], [5], [2], [3, 6], [0, 4, 7]] = [1, 5, 2, 6, 3, 7, 4, 0] := rfl
  have step8 : afterEvent [[1], [5], [2, 3, 6], [0, 4, 7]] = [1, 5, 6, 3, 2, 7, 4, 0] := rfl
  have step9 : afterEvent [[1, 5], [2, 3, 6], [0, 4, 7]] = [5, 1, 6, 3, 2, 7, 4, 0] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked245, checked246, checked247, checked248, checked249, checked250, checked251, checked252, checked253, checked254, out255, List.append_assoc]

def out262 : List Schedule := [] ++ (out258.map ([[1, 2, 5], [3], [6], [0], [7], [4]] :: ·) ++
  out259.map ([[1, 2, 5], [3, 6], [0], [7], [4]] :: ·) ++
  out260.map ([[1, 2], [5], [3], [6], [0, 7], [4]] :: ·) ++
  out261.map ([[1], [2, 5], [3], [6], [0, 7], [4]] :: ·) ++ [])

theorem checked262 : fastSearch 3 10 [1, 2, 5, 3, 6, 0, 7, 4] = out262 := by
  rewrite [fastSearch_step, next262]
  have terminal : [1, 2, 5, 3, 6, 0, 7, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2, 5], [3], [6], [0], [7], [4]] = [5, 2, 1, 3, 6, 0, 7, 4] := rfl
  have step1 : afterEvent [[1, 2, 5], [3, 6], [0], [7], [4]] = [5, 2, 1, 6, 3, 0, 7, 4] := rfl
  have step2 : afterEvent [[1, 2], [5], [3], [6], [0, 7], [4]] = [2, 1, 5, 3, 6, 7, 0, 4] := rfl
  have step3 : afterEvent [[1], [2, 5], [3], [6], [0, 7], [4]] = [1, 5, 2, 3, 6, 7, 0, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked258, checked259, checked260, checked261, out262, List.append_assoc]

def out264 : List Schedule := [] ++ (out243.map ([[1, 2, 5], [3], [0], [6], [4], [7]] :: ·) ++
  out244.map ([[1, 2], [5], [3], [0, 6], [4], [7]] :: ·) ++
  out255.map ([[1], [2, 5], [3], [0, 6], [4], [7]] :: ·) ++
  out256.map ([[1, 2], [5], [3], [0], [6], [4, 7]] :: ·) ++
  out257.map ([[1], [2, 5], [3], [0], [6], [4, 7]] :: ·) ++
  out262.map ([[1], [2], [5], [3], [0, 6], [4, 7]] :: ·) ++
  out263.map ([[1, 2, 5], [3], [0, 6], [4, 7]] :: ·) ++ [])

theorem checked264 : fastSearch 3 11 [1, 2, 5, 3, 0, 6, 4, 7] = out264 := by
  rewrite [fastSearch_step, next264]
  have terminal : [1, 2, 5, 3, 0, 6, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2, 5], [3], [0], [6], [4], [7]] = [5, 2, 1, 3, 0, 6, 4, 7] := rfl
  have step1 : afterEvent [[1, 2], [5], [3], [0, 6], [4], [7]] = [2, 1, 5, 3, 6, 0, 4, 7] := rfl
  have step2 : afterEvent [[1], [2, 5], [3], [0, 6], [4], [7]] = [1, 5, 2, 3, 6, 0, 4, 7] := rfl
  have step3 : afterEvent [[1, 2], [5], [3], [0], [6], [4, 7]] = [2, 1, 5, 3, 0, 6, 7, 4] := rfl
  have step4 : afterEvent [[1], [2, 5], [3], [0], [6], [4, 7]] = [1, 5, 2, 3, 0, 6, 7, 4] := rfl
  have step5 : afterEvent [[1], [2], [5], [3], [0, 6], [4, 7]] = [1, 2, 5, 3, 6, 0, 7, 4] := rfl
  have step6 : afterEvent [[1, 2, 5], [3], [0, 6], [4, 7]] = [5, 2, 1, 3, 6, 0, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked243, checked244, checked255, checked256, checked257, checked262, checked263, out264, List.append_assoc]

def out272 : List Schedule := [] ++ (out269.map ([[1], [2], [0, 3, 6], [5], [7], [4]] :: ·) ++
  out270.map ([[1, 2], [0], [3], [6], [5, 7], [4]] :: ·) ++
  out271.map ([[1, 2], [0, 3, 6], [5, 7], [4]] :: ·) ++ [])

theorem checked272 : fastSearch 3 11 [1, 2, 0, 3, 6, 5, 7, 4] = out272 := by
  rewrite [fastSearch_step, next272]
  have terminal : [1, 2, 0, 3, 6, 5, 7, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [2], [0, 3, 6], [5], [7], [4]] = [1, 2, 6, 3, 0, 5, 7, 4] := rfl
  have step1 : afterEvent [[1, 2], [0], [3], [6], [5, 7], [4]] = [2, 1, 0, 3, 6, 7, 5, 4] := rfl
  have step2 : afterEvent [[1, 2], [0, 3, 6], [5, 7], [4]] = [2, 1, 6, 3, 0, 7, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked269, checked270, checked271, out272, List.append_assoc]

def out277 : List Schedule := [] ++ (out264.map ([[1], [2], [0, 3, 5], [6], [4], [7]] :: ·) ++
  out265.map ([[1, 2], [0], [3], [5, 6], [4], [7]] :: ·) ++
  out266.map ([[1, 2], [0, 3, 5, 6], [4], [7]] :: ·) ++
  out267.map ([[1, 2], [0], [3], [5], [6], [4, 7]] :: ·) ++
  out268.map ([[1, 2], [0, 3, 5], [6], [4, 7]] :: ·) ++
  out272.map ([[1], [2], [0], [3], [5, 6], [4, 7]] :: ·) ++
  out273.map ([[1, 2], [0, 3], [5, 6], [4, 7]] :: ·) ++
  out274.map ([[1, 2], [0], [3, 5, 6], [4, 7]] :: ·) ++
  out275.map ([[1], [2], [0, 3, 5, 6], [4, 7]] :: ·) ++
  out276.map ([[1, 2], [0, 3, 5, 6], [4, 7]] :: ·) ++ [])

theorem checked277 : fastSearch 3 12 [1, 2, 0, 3, 5, 6, 4, 7] = out277 := by
  rewrite [fastSearch_step, next277]
  have terminal : [1, 2, 0, 3, 5, 6, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [2], [0, 3, 5], [6], [4], [7]] = [1, 2, 5, 3, 0, 6, 4, 7] := rfl
  have step1 : afterEvent [[1, 2], [0], [3], [5, 6], [4], [7]] = [2, 1, 0, 3, 6, 5, 4, 7] := rfl
  have step2 : afterEvent [[1, 2], [0, 3, 5, 6], [4], [7]] = [2, 1, 6, 5, 3, 0, 4, 7] := rfl
  have step3 : afterEvent [[1, 2], [0], [3], [5], [6], [4, 7]] = [2, 1, 0, 3, 5, 6, 7, 4] := rfl
  have step4 : afterEvent [[1, 2], [0, 3, 5], [6], [4, 7]] = [2, 1, 5, 3, 0, 6, 7, 4] := rfl
  have step5 : afterEvent [[1], [2], [0], [3], [5, 6], [4, 7]] = [1, 2, 0, 3, 6, 5, 7, 4] := rfl
  have step6 : afterEvent [[1, 2], [0, 3], [5, 6], [4, 7]] = [2, 1, 3, 0, 6, 5, 7, 4] := rfl
  have step7 : afterEvent [[1, 2], [0], [3, 5, 6], [4, 7]] = [2, 1, 0, 6, 5, 3, 7, 4] := rfl
  have step8 : afterEvent [[1], [2], [0, 3, 5, 6], [4, 7]] = [1, 2, 6, 5, 3, 0, 7, 4] := rfl
  have step9 : afterEvent [[1, 2], [0, 3, 5, 6], [4, 7]] = [2, 1, 6, 5, 3, 0, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked264, checked265, checked266, checked267, checked268, checked272, checked273, checked274, checked275, checked276, out277, List.append_assoc]

def out286 : List Schedule := [] ++ (out279.map ([[1, 2, 5], [3], [0], [4], [7], [6]] :: ·) ++
  out280.map ([[1, 2], [5], [3], [0, 4], [7], [6]] :: ·) ++
  out281.map ([[1], [2, 5], [3], [0, 4], [7], [6]] :: ·) ++
  out282.map ([[1, 2], [5], [3], [0], [4, 7], [6]] :: ·) ++
  out283.map ([[1], [2, 5], [3], [0], [4, 7], [6]] :: ·) ++
  out284.map ([[1], [2], [5], [3], [0, 4, 7], [6]] :: ·) ++
  out285.map ([[1, 2, 5], [3], [0, 4, 7], [6]] :: ·) ++ [])

theorem checked286 : fastSearch 3 11 [1, 2, 5, 3, 0, 4, 7, 6] = out286 := by
  rewrite [fastSearch_step, next286]
  have terminal : [1, 2, 5, 3, 0, 4, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2, 5], [3], [0], [4], [7], [6]] = [5, 2, 1, 3, 0, 4, 7, 6] := rfl
  have step1 : afterEvent [[1, 2], [5], [3], [0, 4], [7], [6]] = [2, 1, 5, 3, 4, 0, 7, 6] := rfl
  have step2 : afterEvent [[1], [2, 5], [3], [0, 4], [7], [6]] = [1, 5, 2, 3, 4, 0, 7, 6] := rfl
  have step3 : afterEvent [[1, 2], [5], [3], [0], [4, 7], [6]] = [2, 1, 5, 3, 0, 7, 4, 6] := rfl
  have step4 : afterEvent [[1], [2, 5], [3], [0], [4, 7], [6]] = [1, 5, 2, 3, 0, 7, 4, 6] := rfl
  have step5 : afterEvent [[1], [2], [5], [3], [0, 4, 7], [6]] = [1, 2, 5, 3, 7, 4, 0, 6] := rfl
  have step6 : afterEvent [[1, 2, 5], [3], [0, 4, 7], [6]] = [5, 2, 1, 3, 7, 4, 0, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked279, checked280, checked281, checked282, checked283, checked284, checked285, out286, List.append_assoc]

def out289 : List Schedule := [] ++ (out282.map ([[2], [1], [0, 3, 5], [7], [4], [6]] :: ·) ++
  out287.map ([[2], [1], [0], [3], [5, 7], [4, 6]] :: ·) ++
  out288.map ([[2], [1], [0, 3, 5, 7], [4, 6]] :: ·) ++ [])

theorem checked289 : fastSearch 3 11 [2, 1, 0, 3, 5, 7, 4, 6] = out289 := by
  rewrite [fastSearch_step, next289]
  have terminal : [2, 1, 0, 3, 5, 7, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0, 3, 5], [7], [4], [6]] = [2, 1, 5, 3, 0, 7, 4, 6] := rfl
  have step1 : afterEvent [[2], [1], [0], [3], [5, 7], [4, 6]] = [2, 1, 0, 3, 7, 5, 6, 4] := rfl
  have step2 : afterEvent [[2], [1], [0, 3, 5, 7], [4, 6]] = [2, 1, 7, 5, 3, 0, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked282, checked287, checked288, out289, List.append_assoc]

def out291 : List Schedule := [] ++ (out286.map ([[1], [2], [0, 3, 5], [4], [7], [6]] :: ·) ++
  out289.map ([[1, 2], [0], [3], [5], [4, 7], [6]] :: ·) ++
  out290.map ([[1, 2], [0, 3, 5], [4, 7], [6]] :: ·) ++ [])

theorem checked291 : fastSearch 3 12 [1, 2, 0, 3, 5, 4, 7, 6] = out291 := by
  rewrite [fastSearch_step, next291]
  have terminal : [1, 2, 0, 3, 5, 4, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [2], [0, 3, 5], [4], [7], [6]] = [1, 2, 5, 3, 0, 4, 7, 6] := rfl
  have step1 : afterEvent [[1, 2], [0], [3], [5], [4, 7], [6]] = [2, 1, 0, 3, 5, 7, 4, 6] := rfl
  have step2 : afterEvent [[1, 2], [0, 3, 5], [4, 7], [6]] = [2, 1, 5, 3, 0, 7, 4, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked286, checked289, checked290, out291, List.append_assoc]

def out295 : List Schedule := [] ++ (out241.map ([[1], [0], [2, 3, 5], [7], [6], [4]] :: ·) ++
  out293.map ([[1], [0, 2], [3], [5, 7], [6], [4]] :: ·) ++
  out294.map ([[1], [0, 2, 3, 5, 7], [6], [4]] :: ·) ++ [])

theorem checked295 : fastSearch 3 12 [1, 0, 2, 3, 5, 7, 6, 4] = out295 := by
  rewrite [fastSearch_step, next295]
  have terminal : [1, 0, 2, 3, 5, 7, 6, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0], [2, 3, 5], [7], [6], [4]] = [1, 0, 5, 3, 2, 7, 6, 4] := rfl
  have step1 : afterEvent [[1], [0, 2], [3], [5, 7], [6], [4]] = [1, 2, 0, 3, 7, 5, 6, 4] := rfl
  have step2 : afterEvent [[1], [0, 2, 3, 5, 7], [6], [4]] = [1, 7, 5, 3, 2, 0, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked241, checked293, checked294, out295, List.append_assoc]

def out301 : List Schedule := [] ++ (out242.map ([[1], [0], [2, 3, 5], [4], [6], [7]] :: ·) ++
  out277.map ([[1], [0, 2], [3], [5], [4, 6], [7]] :: ·) ++
  out278.map ([[1], [0, 2, 3, 5], [4, 6], [7]] :: ·) ++
  out291.map ([[1], [0, 2], [3], [5], [4], [6, 7]] :: ·) ++
  out292.map ([[1], [0, 2, 3, 5], [4], [6, 7]] :: ·) ++
  out295.map ([[1], [0], [2], [3], [5], [4, 6, 7]] :: ·) ++
  out296.map ([[1], [0], [2, 3], [5], [4, 6, 7]] :: ·) ++
  out297.map ([[1], [0, 2, 3], [5], [4, 6, 7]] :: ·) ++
  out298.map ([[1], [0], [2], [3, 5], [4, 6, 7]] :: ·) ++
  out299.map ([[1], [0], [2, 3, 5], [4, 6, 7]] :: ·) ++
  out300.map ([[1], [0, 2, 3, 5], [4, 6, 7]] :: ·) ++ [])

theorem checked301 : fastSearch 3 13 [1, 0, 2, 3, 5, 4, 6, 7] = out301 := by
  rewrite [fastSearch_step, next301]
  have terminal : [1, 0, 2, 3, 5, 4, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0], [2, 3, 5], [4], [6], [7]] = [1, 0, 5, 3, 2, 4, 6, 7] := rfl
  have step1 : afterEvent [[1], [0, 2], [3], [5], [4, 6], [7]] = [1, 2, 0, 3, 5, 6, 4, 7] := rfl
  have step2 : afterEvent [[1], [0, 2, 3, 5], [4, 6], [7]] = [1, 5, 3, 2, 0, 6, 4, 7] := rfl
  have step3 : afterEvent [[1], [0, 2], [3], [5], [4], [6, 7]] = [1, 2, 0, 3, 5, 4, 7, 6] := rfl
  have step4 : afterEvent [[1], [0, 2, 3, 5], [4], [6, 7]] = [1, 5, 3, 2, 0, 4, 7, 6] := rfl
  have step5 : afterEvent [[1], [0], [2], [3], [5], [4, 6, 7]] = [1, 0, 2, 3, 5, 7, 6, 4] := rfl
  have step6 : afterEvent [[1], [0], [2, 3], [5], [4, 6, 7]] = [1, 0, 3, 2, 5, 7, 6, 4] := rfl
  have step7 : afterEvent [[1], [0, 2, 3], [5], [4, 6, 7]] = [1, 3, 2, 0, 5, 7, 6, 4] := rfl
  have step8 : afterEvent [[1], [0], [2], [3, 5], [4, 6, 7]] = [1, 0, 2, 5, 3, 7, 6, 4] := rfl
  have step9 : afterEvent [[1], [0], [2, 3, 5], [4, 6, 7]] = [1, 0, 5, 3, 2, 7, 6, 4] := rfl
  have step10 : afterEvent [[1], [0, 2, 3, 5], [4, 6, 7]] = [1, 5, 3, 2, 0, 7, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked242, checked277, checked278, checked291, checked292, checked295, checked296, checked297, checked298, checked299, checked300, out301, List.append_assoc]

def out313 : List Schedule := [] ++ (out303.map ([[2], [5], [0, 3, 4], [6], [1], [7]] :: ·) ++
  out304.map ([[2, 5], [0], [3], [4, 6], [1], [7]] :: ·) ++
  out305.map ([[2, 5], [0, 3, 4, 6], [1], [7]] :: ·) ++
  out306.map ([[2, 5], [0], [3], [4], [6], [1, 7]] :: ·) ++
  out307.map ([[2, 5], [0, 3, 4], [6], [1, 7]] :: ·) ++
  out308.map ([[2], [5], [0], [3], [4, 6], [1, 7]] :: ·) ++
  out309.map ([[2, 5], [0, 3], [4, 6], [1, 7]] :: ·) ++
  out310.map ([[2, 5], [0], [3, 4, 6], [1, 7]] :: ·) ++
  out311.map ([[2], [5], [0, 3, 4, 6], [1, 7]] :: ·) ++
  out312.map ([[2, 5], [0, 3, 4, 6], [1, 7]] :: ·) ++ [])

theorem checked313 : fastSearch 3 10 [2, 5, 0, 3, 4, 6, 1, 7] = out313 := by
  rewrite [fastSearch_step, next313]
  have terminal : [2, 5, 0, 3, 4, 6, 1, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [5], [0, 3, 4], [6], [1], [7]] = [2, 5, 4, 3, 0, 6, 1, 7] := rfl
  have step1 : afterEvent [[2, 5], [0], [3], [4, 6], [1], [7]] = [5, 2, 0, 3, 6, 4, 1, 7] := rfl
  have step2 : afterEvent [[2, 5], [0, 3, 4, 6], [1], [7]] = [5, 2, 6, 4, 3, 0, 1, 7] := rfl
  have step3 : afterEvent [[2, 5], [0], [3], [4], [6], [1, 7]] = [5, 2, 0, 3, 4, 6, 7, 1] := rfl
  have step4 : afterEvent [[2, 5], [0, 3, 4], [6], [1, 7]] = [5, 2, 4, 3, 0, 6, 7, 1] := rfl
  have step5 : afterEvent [[2], [5], [0], [3], [4, 6], [1, 7]] = [2, 5, 0, 3, 6, 4, 7, 1] := rfl
  have step6 : afterEvent [[2, 5], [0, 3], [4, 6], [1, 7]] = [5, 2, 3, 0, 6, 4, 7, 1] := rfl
  have step7 : afterEvent [[2, 5], [0], [3, 4, 6], [1, 7]] = [5, 2, 0, 6, 4, 3, 7, 1] := rfl
  have step8 : afterEvent [[2], [5], [0, 3, 4, 6], [1, 7]] = [2, 5, 6, 4, 3, 0, 7, 1] := rfl
  have step9 : afterEvent [[2, 5], [0, 3, 4, 6], [1, 7]] = [5, 2, 6, 4, 3, 0, 7, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked303, checked304, checked305, checked306, checked307, checked308, checked309, checked310, checked311, checked312, out313, List.append_assoc]

def out317 : List Schedule := [] ++ (out313.map ([[2], [0, 5], [3], [4], [1, 6], [7]] :: ·) ++
  out314.map ([[2], [0, 5], [3], [4], [1], [6, 7]] :: ·) ++
  out315.map ([[2], [0], [5], [3], [4], [1, 6, 7]] :: ·) ++
  out316.map ([[2], [0], [5], [3, 4], [1, 6, 7]] :: ·) ++ [])

theorem checked317 : fastSearch 3 11 [2, 0, 5, 3, 4, 1, 6, 7] = out317 := by
  rewrite [fastSearch_step, next317]
  have terminal : [2, 0, 5, 3, 4, 1, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 5], [3], [4], [1, 6], [7]] = [2, 5, 0, 3, 4, 6, 1, 7] := rfl
  have step1 : afterEvent [[2], [0, 5], [3], [4], [1], [6, 7]] = [2, 5, 0, 3, 4, 1, 7, 6] := rfl
  have step2 : afterEvent [[2], [0], [5], [3], [4], [1, 6, 7]] = [2, 0, 5, 3, 4, 7, 6, 1] := rfl
  have step3 : afterEvent [[2], [0], [5], [3, 4], [1, 6, 7]] = [2, 0, 5, 4, 3, 7, 6, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked313, checked314, checked315, checked316, out317, List.append_assoc]

def out327 : List Schedule := [] ++ (out58.map ([[0], [5], [2, 3, 4], [1], [6], [7]] :: ·) ++
  out318.map ([[0, 5], [2], [3], [4], [1, 6], [7]] :: ·) ++
  out319.map ([[0, 5], [2, 3, 4], [1, 6], [7]] :: ·) ++
  out320.map ([[0, 5], [2], [3], [4], [1], [6, 7]] :: ·) ++
  out321.map ([[0, 5], [2, 3, 4], [1], [6, 7]] :: ·) ++
  out322.map ([[0], [5], [2], [3], [4], [1, 6, 7]] :: ·) ++
  out323.map ([[0], [5], [2, 3], [4], [1, 6, 7]] :: ·) ++
  out324.map ([[0], [5], [2], [3, 4], [1, 6, 7]] :: ·) ++
  out325.map ([[0], [5], [2, 3, 4], [1, 6, 7]] :: ·) ++
  out326.map ([[0, 5], [2, 3, 4], [1, 6, 7]] :: ·) ++ [])

theorem checked327 : fastSearch 3 11 [0, 5, 2, 3, 4, 1, 6, 7] = out327 := by
  rewrite [fastSearch_step, next327]
  have terminal : [0, 5, 2, 3, 4, 1, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [5], [2, 3, 4], [1], [6], [7]] = [0, 5, 4, 3, 2, 1, 6, 7] := rfl
  have step1 : afterEvent [[0, 5], [2], [3], [4], [1, 6], [7]] = [5, 0, 2, 3, 4, 6, 1, 7] := rfl
  have step2 : afterEvent [[0, 5], [2, 3, 4], [1, 6], [7]] = [5, 0, 4, 3, 2, 6, 1, 7] := rfl
  have step3 : afterEvent [[0, 5], [2], [3], [4], [1], [6, 7]] = [5, 0, 2, 3, 4, 1, 7, 6] := rfl
  have step4 : afterEvent [[0, 5], [2, 3, 4], [1], [6, 7]] = [5, 0, 4, 3, 2, 1, 7, 6] := rfl
  have step5 : afterEvent [[0], [5], [2], [3], [4], [1, 6, 7]] = [0, 5, 2, 3, 4, 7, 6, 1] := rfl
  have step6 : afterEvent [[0], [5], [2, 3], [4], [1, 6, 7]] = [0, 5, 3, 2, 4, 7, 6, 1] := rfl
  have step7 : afterEvent [[0], [5], [2], [3, 4], [1, 6, 7]] = [0, 5, 2, 4, 3, 7, 6, 1] := rfl
  have step8 : afterEvent [[0], [5], [2, 3, 4], [1, 6, 7]] = [0, 5, 4, 3, 2, 7, 6, 1] := rfl
  have step9 : afterEvent [[0, 5], [2, 3, 4], [1, 6, 7]] = [5, 0, 4, 3, 2, 7, 6, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked58, checked318, checked319, checked320, checked321, checked322, checked323, checked324, checked325, checked326, out327, List.append_assoc]

def out342 : List Schedule := [] ++ (out328.map ([[2, 5, 6], [3], [0], [1], [4], [7]] :: ·) ++
  out329.map ([[2, 5], [6], [3], [0, 1], [4], [7]] :: ·) ++
  out330.map ([[2], [5, 6], [3], [0, 1], [4], [7]] :: ·) ++
  out331.map ([[2, 5], [6], [3], [0], [1, 4], [7]] :: ·) ++
  out332.map ([[2], [5, 6], [3], [0], [1, 4], [7]] :: ·) ++
  out333.map ([[2], [5], [6], [3], [0, 1, 4], [7]] :: ·) ++
  out334.map ([[2, 5, 6], [3], [0, 1, 4], [7]] :: ·) ++
  out335.map ([[2, 5], [6], [3], [0], [1], [4, 7]] :: ·) ++
  out336.map ([[2], [5, 6], [3], [0], [1], [4, 7]] :: ·) ++
  out337.map ([[2], [5], [6], [3], [0, 1], [4, 7]] :: ·) ++
  out338.map ([[2, 5, 6], [3], [0, 1], [4, 7]] :: ·) ++
  out339.map ([[2], [5], [6], [3], [0], [1, 4, 7]] :: ·) ++
  out340.map ([[2, 5, 6], [3], [0], [1, 4, 7]] :: ·) ++
  out341.map ([[2, 5, 6], [3], [0, 1, 4, 7]] :: ·) ++ [])

theorem checked342 : fastSearch 3 9 [2, 5, 6, 3, 0, 1, 4, 7] = out342 := by
  rewrite [fastSearch_step, next342]
  have terminal : [2, 5, 6, 3, 0, 1, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2, 5, 6], [3], [0], [1], [4], [7]] = [6, 5, 2, 3, 0, 1, 4, 7] := rfl
  have step1 : afterEvent [[2, 5], [6], [3], [0, 1], [4], [7]] = [5, 2, 6, 3, 1, 0, 4, 7] := rfl
  have step2 : afterEvent [[2], [5, 6], [3], [0, 1], [4], [7]] = [2, 6, 5, 3, 1, 0, 4, 7] := rfl
  have step3 : afterEvent [[2, 5], [6], [3], [0], [1, 4], [7]] = [5, 2, 6, 3, 0, 4, 1, 7] := rfl
  have step4 : afterEvent [[2], [5, 6], [3], [0], [1, 4], [7]] = [2, 6, 5, 3, 0, 4, 1, 7] := rfl
  have step5 : afterEvent [[2], [5], [6], [3], [0, 1, 4], [7]] = [2, 5, 6, 3, 4, 1, 0, 7] := rfl
  have step6 : afterEvent [[2, 5, 6], [3], [0, 1, 4], [7]] = [6, 5, 2, 3, 4, 1, 0, 7] := rfl
  have step7 : afterEvent [[2, 5], [6], [3], [0], [1], [4, 7]] = [5, 2, 6, 3, 0, 1, 7, 4] := rfl
  have step8 : afterEvent [[2], [5, 6], [3], [0], [1], [4, 7]] = [2, 6, 5, 3, 0, 1, 7, 4] := rfl
  have step9 : afterEvent [[2], [5], [6], [3], [0, 1], [4, 7]] = [2, 5, 6, 3, 1, 0, 7, 4] := rfl
  have step10 : afterEvent [[2, 5, 6], [3], [0, 1], [4, 7]] = [6, 5, 2, 3, 1, 0, 7, 4] := rfl
  have step11 : afterEvent [[2], [5], [6], [3], [0], [1, 4, 7]] = [2, 5, 6, 3, 0, 7, 4, 1] := rfl
  have step12 : afterEvent [[2, 5, 6], [3], [0], [1, 4, 7]] = [6, 5, 2, 3, 0, 7, 4, 1] := rfl
  have step13 : afterEvent [[2, 5, 6], [3], [0, 1, 4, 7]] = [6, 5, 2, 3, 7, 4, 1, 0] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]
  simp only [checked328, checked329, checked330, checked331, checked332, checked333, checked334, checked335, checked336, checked337, checked338, checked339, checked340, checked341, out342, List.append_assoc]

def out351 : List Schedule := [] ++ (out342.map ([[2], [5], [0, 3, 6], [1], [4], [7]] :: ·) ++
  out304.map ([[2, 5], [0], [3], [6], [1, 4], [7]] :: ·) ++
  out343.map ([[2, 5], [0, 3, 6], [1, 4], [7]] :: ·) ++
  out344.map ([[2, 5], [0], [3], [6], [1], [4, 7]] :: ·) ++
  out345.map ([[2, 5], [0, 3, 6], [1], [4, 7]] :: ·) ++
  out346.map ([[2], [5], [0], [3], [6], [1, 4, 7]] :: ·) ++
  out347.map ([[2], [5], [0, 3], [6], [1, 4, 7]] :: ·) ++
  out348.map ([[2], [5], [0], [3, 6], [1, 4, 7]] :: ·) ++
  out349.map ([[2], [5], [0, 3, 6], [1, 4, 7]] :: ·) ++
  out350.map ([[2, 5], [0, 3, 6], [1, 4, 7]] :: ·) ++ [])

theorem checked351 : fastSearch 3 10 [2, 5, 0, 3, 6, 1, 4, 7] = out351 := by
  rewrite [fastSearch_step, next351]
  have terminal : [2, 5, 0, 3, 6, 1, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [5], [0, 3, 6], [1], [4], [7]] = [2, 5, 6, 3, 0, 1, 4, 7] := rfl
  have step1 : afterEvent [[2, 5], [0], [3], [6], [1, 4], [7]] = [5, 2, 0, 3, 6, 4, 1, 7] := rfl
  have step2 : afterEvent [[2, 5], [0, 3, 6], [1, 4], [7]] = [5, 2, 6, 3, 0, 4, 1, 7] := rfl
  have step3 : afterEvent [[2, 5], [0], [3], [6], [1], [4, 7]] = [5, 2, 0, 3, 6, 1, 7, 4] := rfl
  have step4 : afterEvent [[2, 5], [0, 3, 6], [1], [4, 7]] = [5, 2, 6, 3, 0, 1, 7, 4] := rfl
  have step5 : afterEvent [[2], [5], [0], [3], [6], [1, 4, 7]] = [2, 5, 0, 3, 6, 7, 4, 1] := rfl
  have step6 : afterEvent [[2], [5], [0, 3], [6], [1, 4, 7]] = [2, 5, 3, 0, 6, 7, 4, 1] := rfl
  have step7 : afterEvent [[2], [5], [0], [3, 6], [1, 4, 7]] = [2, 5, 0, 6, 3, 7, 4, 1] := rfl
  have step8 : afterEvent [[2], [5], [0, 3, 6], [1, 4, 7]] = [2, 5, 6, 3, 0, 7, 4, 1] := rfl
  have step9 : afterEvent [[2, 5], [0, 3, 6], [1, 4, 7]] = [5, 2, 6, 3, 0, 7, 4, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked342, checked304, checked343, checked344, checked345, checked346, checked347, checked348, checked349, checked350, out351, List.append_assoc]

def out354 : List Schedule := [] ++ (out351.map ([[2], [0, 5], [3], [1, 6], [4], [7]] :: ·) ++
  out352.map ([[2], [0, 5], [3], [1], [6], [4, 7]] :: ·) ++
  out353.map ([[2], [0], [5], [3], [1, 6], [4, 7]] :: ·) ++ [])

theorem checked354 : fastSearch 3 11 [2, 0, 5, 3, 1, 6, 4, 7] = out354 := by
  rewrite [fastSearch_step, next354]
  have terminal : [2, 0, 5, 3, 1, 6, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 5], [3], [1, 6], [4], [7]] = [2, 5, 0, 3, 6, 1, 4, 7] := rfl
  have step1 : afterEvent [[2], [0, 5], [3], [1], [6], [4, 7]] = [2, 5, 0, 3, 1, 6, 7, 4] := rfl
  have step2 : afterEvent [[2], [0], [5], [3], [1, 6], [4, 7]] = [2, 0, 5, 3, 6, 1, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked351, checked352, checked353, out354, List.append_assoc]

def out364 : List Schedule := [] ++ (out355.map ([[5], [0], [2, 3, 6], [1], [4], [7]] :: ·) ++
  out304.map ([[5], [0, 2], [3], [6], [1, 4], [7]] :: ·) ++
  out356.map ([[5], [0, 2, 3, 6], [1, 4], [7]] :: ·) ++
  out344.map ([[5], [0, 2], [3], [6], [1], [4, 7]] :: ·) ++
  out357.map ([[5], [0, 2, 3, 6], [1], [4, 7]] :: ·) ++
  out358.map ([[5], [0], [2], [3], [6], [1, 4, 7]] :: ·) ++
  out359.map ([[5], [0], [2, 3], [6], [1, 4, 7]] :: ·) ++
  out360.map ([[5], [0, 2, 3], [6], [1, 4, 7]] :: ·) ++
  out361.map ([[5], [0], [2], [3, 6], [1, 4, 7]] :: ·) ++
  out362.map ([[5], [0], [2, 3, 6], [1, 4, 7]] :: ·) ++
  out363.map ([[5], [0, 2, 3, 6], [1, 4, 7]] :: ·) ++ [])

theorem checked364 : fastSearch 3 10 [5, 0, 2, 3, 6, 1, 4, 7] = out364 := by
  rewrite [fastSearch_step, next364]
  have terminal : [5, 0, 2, 3, 6, 1, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[5], [0], [2, 3, 6], [1], [4], [7]] = [5, 0, 6, 3, 2, 1, 4, 7] := rfl
  have step1 : afterEvent [[5], [0, 2], [3], [6], [1, 4], [7]] = [5, 2, 0, 3, 6, 4, 1, 7] := rfl
  have step2 : afterEvent [[5], [0, 2, 3, 6], [1, 4], [7]] = [5, 6, 3, 2, 0, 4, 1, 7] := rfl
  have step3 : afterEvent [[5], [0, 2], [3], [6], [1], [4, 7]] = [5, 2, 0, 3, 6, 1, 7, 4] := rfl
  have step4 : afterEvent [[5], [0, 2, 3, 6], [1], [4, 7]] = [5, 6, 3, 2, 0, 1, 7, 4] := rfl
  have step5 : afterEvent [[5], [0], [2], [3], [6], [1, 4, 7]] = [5, 0, 2, 3, 6, 7, 4, 1] := rfl
  have step6 : afterEvent [[5], [0], [2, 3], [6], [1, 4, 7]] = [5, 0, 3, 2, 6, 7, 4, 1] := rfl
  have step7 : afterEvent [[5], [0, 2, 3], [6], [1, 4, 7]] = [5, 3, 2, 0, 6, 7, 4, 1] := rfl
  have step8 : afterEvent [[5], [0], [2], [3, 6], [1, 4, 7]] = [5, 0, 2, 6, 3, 7, 4, 1] := rfl
  have step9 : afterEvent [[5], [0], [2, 3, 6], [1, 4, 7]] = [5, 0, 6, 3, 2, 7, 4, 1] := rfl
  have step10 : afterEvent [[5], [0, 2, 3, 6], [1, 4, 7]] = [5, 6, 3, 2, 0, 7, 4, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked355, checked304, checked356, checked344, checked357, checked358, checked359, checked360, checked361, checked362, checked363, out364, List.append_assoc]

def out369 : List Schedule := [] ++ (out366.map ([[0], [5], [2, 3, 6], [1], [7], [4]] :: ·) ++
  out367.map ([[0, 5], [2], [3], [6], [1, 7], [4]] :: ·) ++
  out368.map ([[0, 5], [2, 3, 6], [1, 7], [4]] :: ·) ++ [])

theorem checked369 : fastSearch 3 10 [0, 5, 2, 3, 6, 1, 7, 4] = out369 := by
  rewrite [fastSearch_step, next369]
  have terminal : [0, 5, 2, 3, 6, 1, 7, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [5], [2, 3, 6], [1], [7], [4]] = [0, 5, 6, 3, 2, 1, 7, 4] := rfl
  have step1 : afterEvent [[0, 5], [2], [3], [6], [1, 7], [4]] = [5, 0, 2, 3, 6, 7, 1, 4] := rfl
  have step2 : afterEvent [[0, 5], [2, 3, 6], [1, 7], [4]] = [5, 0, 6, 3, 2, 7, 1, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked366, checked367, checked368, out369, List.append_assoc]

def out371 : List Schedule := [] ++ (out364.map ([[0, 5], [2], [3], [1, 6], [4], [7]] :: ·) ++
  out365.map ([[0, 5], [2], [3], [1], [6], [4, 7]] :: ·) ++
  out369.map ([[0], [5], [2], [3], [1, 6], [4, 7]] :: ·) ++
  out370.map ([[0, 5], [2, 3], [1, 6], [4, 7]] :: ·) ++ [])

theorem checked371 : fastSearch 3 11 [0, 5, 2, 3, 1, 6, 4, 7] = out371 := by
  rewrite [fastSearch_step, next371]
  have terminal : [0, 5, 2, 3, 1, 6, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 5], [2], [3], [1, 6], [4], [7]] = [5, 0, 2, 3, 6, 1, 4, 7] := rfl
  have step1 : afterEvent [[0, 5], [2], [3], [1], [6], [4, 7]] = [5, 0, 2, 3, 1, 6, 7, 4] := rfl
  have step2 : afterEvent [[0], [5], [2], [3], [1, 6], [4, 7]] = [0, 5, 2, 3, 6, 1, 7, 4] := rfl
  have step3 : afterEvent [[0, 5], [2, 3], [1, 6], [4, 7]] = [5, 0, 3, 2, 6, 1, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked364, checked365, checked369, checked370, out371, List.append_assoc]

def out376 : List Schedule := [] ++ (out372.map ([[0, 2, 5], [3], [6], [4], [1], [7]] :: ·) ++
  out373.map ([[0, 2, 5], [3, 6], [4], [1], [7]] :: ·) ++
  out374.map ([[0, 2], [5], [3], [6], [4], [1, 7]] :: ·) ++
  out375.map ([[0], [2, 5], [3], [6], [4], [1, 7]] :: ·) ++ [])

theorem checked376 : fastSearch 3 11 [0, 2, 5, 3, 6, 4, 1, 7] = out376 := by
  rewrite [fastSearch_step, next376]
  have terminal : [0, 2, 5, 3, 6, 4, 1, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 5], [3], [6], [4], [1], [7]] = [5, 2, 0, 3, 6, 4, 1, 7] := rfl
  have step1 : afterEvent [[0, 2, 5], [3, 6], [4], [1], [7]] = [5, 2, 0, 6, 3, 4, 1, 7] := rfl
  have step2 : afterEvent [[0, 2], [5], [3], [6], [4], [1, 7]] = [2, 0, 5, 3, 6, 4, 7, 1] := rfl
  have step3 : afterEvent [[0], [2, 5], [3], [6], [4], [1, 7]] = [0, 5, 2, 3, 6, 4, 7, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked372, checked373, checked374, checked375, out376, List.append_assoc]

def out382 : List Schedule := [] ++ (out378.map ([[2, 5], [0], [3], [1, 7], [4], [6]] :: ·) ++
  out379.map ([[2, 5], [0], [3], [1], [7], [4, 6]] :: ·) ++
  out380.map ([[2], [5], [0], [3], [1, 7], [4, 6]] :: ·) ++
  out381.map ([[2, 5], [0, 3], [1, 7], [4, 6]] :: ·) ++ [])

theorem checked382 : fastSearch 3 10 [2, 5, 0, 3, 1, 7, 4, 6] = out382 := by
  rewrite [fastSearch_step, next382]
  have terminal : [2, 5, 0, 3, 1, 7, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2, 5], [0], [3], [1, 7], [4], [6]] = [5, 2, 0, 3, 7, 1, 4, 6] := rfl
  have step1 : afterEvent [[2, 5], [0], [3], [1], [7], [4, 6]] = [5, 2, 0, 3, 1, 7, 6, 4] := rfl
  have step2 : afterEvent [[2], [5], [0], [3], [1, 7], [4, 6]] = [2, 5, 0, 3, 7, 1, 6, 4] := rfl
  have step3 : afterEvent [[2, 5], [0, 3], [1, 7], [4, 6]] = [5, 2, 3, 0, 7, 1, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked378, checked379, checked380, checked381, out382, List.append_assoc]

def out384 : List Schedule := [] ++ (out314.map ([[2], [0, 5], [3], [1, 4], [7], [6]] :: ·) ++
  out382.map ([[2], [0, 5], [3], [1], [4, 7], [6]] :: ·) ++
  out383.map ([[2], [0], [5], [3], [1, 4, 7], [6]] :: ·) ++ [])

theorem checked384 : fastSearch 3 11 [2, 0, 5, 3, 1, 4, 7, 6] = out384 := by
  rewrite [fastSearch_step, next384]
  have terminal : [2, 0, 5, 3, 1, 4, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 5], [3], [1, 4], [7], [6]] = [2, 5, 0, 3, 4, 1, 7, 6] := rfl
  have step1 : afterEvent [[2], [0, 5], [3], [1], [4, 7], [6]] = [2, 5, 0, 3, 1, 7, 4, 6] := rfl
  have step2 : afterEvent [[2], [0], [5], [3], [1, 4, 7], [6]] = [2, 0, 5, 3, 7, 4, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked314, checked382, checked383, out384, List.append_assoc]

def out388 : List Schedule := [] ++ (out320.map ([[0, 5], [2], [3], [1, 4], [7], [6]] :: ·) ++
  out385.map ([[0, 5], [2], [3], [1], [4, 7], [6]] :: ·) ++
  out386.map ([[0], [5], [2], [3], [1, 4, 7], [6]] :: ·) ++
  out387.map ([[0], [5], [2, 3], [1, 4, 7], [6]] :: ·) ++ [])

theorem checked388 : fastSearch 3 11 [0, 5, 2, 3, 1, 4, 7, 6] = out388 := by
  rewrite [fastSearch_step, next388]
  have terminal : [0, 5, 2, 3, 1, 4, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 5], [2], [3], [1, 4], [7], [6]] = [5, 0, 2, 3, 4, 1, 7, 6] := rfl
  have step1 : afterEvent [[0, 5], [2], [3], [1], [4, 7], [6]] = [5, 0, 2, 3, 1, 7, 4, 6] := rfl
  have step2 : afterEvent [[0], [5], [2], [3], [1, 4, 7], [6]] = [0, 5, 2, 3, 7, 4, 1, 6] := rfl
  have step3 : afterEvent [[0], [5], [2, 3], [1, 4, 7], [6]] = [0, 5, 3, 2, 7, 4, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked320, checked385, checked386, checked387, out388, List.append_assoc]

def out393 : List Schedule := [] ++ (out389.map ([[0, 2, 5], [3], [4], [1], [7], [6]] :: ·) ++
  out390.map ([[0, 2, 5], [3, 4], [1], [7], [6]] :: ·) ++
  out391.map ([[0, 2], [5], [3], [4], [1, 7], [6]] :: ·) ++
  out392.map ([[0], [2, 5], [3], [4], [1, 7], [6]] :: ·) ++ [])

theorem checked393 : fastSearch 3 11 [0, 2, 5, 3, 4, 1, 7, 6] = out393 := by
  rewrite [fastSearch_step, next393]
  have terminal : [0, 2, 5, 3, 4, 1, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 5], [3], [4], [1], [7], [6]] = [5, 2, 0, 3, 4, 1, 7, 6] := rfl
  have step1 : afterEvent [[0, 2, 5], [3, 4], [1], [7], [6]] = [5, 2, 0, 4, 3, 1, 7, 6] := rfl
  have step2 : afterEvent [[0, 2], [5], [3], [4], [1, 7], [6]] = [2, 0, 5, 3, 4, 7, 1, 6] := rfl
  have step3 : afterEvent [[0], [2, 5], [3], [4], [1, 7], [6]] = [0, 5, 2, 3, 4, 7, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked389, checked390, checked391, checked392, out393, List.append_assoc]

def out398 : List Schedule := [] ++ (out302.map ([[0, 2, 5], [3], [1], [4], [6], [7]] :: ·) ++
  out317.map ([[0, 2], [5], [3], [1, 4], [6], [7]] :: ·) ++
  out327.map ([[0], [2, 5], [3], [1, 4], [6], [7]] :: ·) ++
  out354.map ([[0, 2], [5], [3], [1], [4, 6], [7]] :: ·) ++
  out371.map ([[0], [2, 5], [3], [1], [4, 6], [7]] :: ·) ++
  out376.map ([[0], [2], [5], [3], [1, 4, 6], [7]] :: ·) ++
  out377.map ([[0, 2, 5], [3], [1, 4, 6], [7]] :: ·) ++
  out384.map ([[0, 2], [5], [3], [1], [4], [6, 7]] :: ·) ++
  out388.map ([[0], [2, 5], [3], [1], [4], [6, 7]] :: ·) ++
  out393.map ([[0], [2], [5], [3], [1, 4], [6, 7]] :: ·) ++
  out394.map ([[0, 2, 5], [3], [1, 4], [6, 7]] :: ·) ++
  out395.map ([[0], [2], [5], [3], [1], [4, 6, 7]] :: ·) ++
  out396.map ([[0, 2, 5], [3], [1], [4, 6, 7]] :: ·) ++
  out397.map ([[0, 2, 5], [3], [1, 4, 6, 7]] :: ·) ++ [])

theorem checked398 : fastSearch 3 12 [0, 2, 5, 3, 1, 4, 6, 7] = out398 := by
  rewrite [fastSearch_step, next398]
  have terminal : [0, 2, 5, 3, 1, 4, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 5], [3], [1], [4], [6], [7]] = [5, 2, 0, 3, 1, 4, 6, 7] := rfl
  have step1 : afterEvent [[0, 2], [5], [3], [1, 4], [6], [7]] = [2, 0, 5, 3, 4, 1, 6, 7] := rfl
  have step2 : afterEvent [[0], [2, 5], [3], [1, 4], [6], [7]] = [0, 5, 2, 3, 4, 1, 6, 7] := rfl
  have step3 : afterEvent [[0, 2], [5], [3], [1], [4, 6], [7]] = [2, 0, 5, 3, 1, 6, 4, 7] := rfl
  have step4 : afterEvent [[0], [2, 5], [3], [1], [4, 6], [7]] = [0, 5, 2, 3, 1, 6, 4, 7] := rfl
  have step5 : afterEvent [[0], [2], [5], [3], [1, 4, 6], [7]] = [0, 2, 5, 3, 6, 4, 1, 7] := rfl
  have step6 : afterEvent [[0, 2, 5], [3], [1, 4, 6], [7]] = [5, 2, 0, 3, 6, 4, 1, 7] := rfl
  have step7 : afterEvent [[0, 2], [5], [3], [1], [4], [6, 7]] = [2, 0, 5, 3, 1, 4, 7, 6] := rfl
  have step8 : afterEvent [[0], [2, 5], [3], [1], [4], [6, 7]] = [0, 5, 2, 3, 1, 4, 7, 6] := rfl
  have step9 : afterEvent [[0], [2], [5], [3], [1, 4], [6, 7]] = [0, 2, 5, 3, 4, 1, 7, 6] := rfl
  have step10 : afterEvent [[0, 2, 5], [3], [1, 4], [6, 7]] = [5, 2, 0, 3, 4, 1, 7, 6] := rfl
  have step11 : afterEvent [[0], [2], [5], [3], [1], [4, 6, 7]] = [0, 2, 5, 3, 1, 7, 6, 4] := rfl
  have step12 : afterEvent [[0, 2, 5], [3], [1], [4, 6, 7]] = [5, 2, 0, 3, 1, 7, 6, 4] := rfl
  have step13 : afterEvent [[0, 2, 5], [3], [1, 4, 6, 7]] = [5, 2, 0, 3, 7, 6, 4, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]
  simp only [checked302, checked317, checked327, checked354, checked371, checked376, checked377, checked384, checked388, checked393, checked394, checked395, checked396, checked397, out398, List.append_assoc]

def out405 : List Schedule := [] ++ (out354.map ([[2], [0], [1, 3, 5], [6], [4], [7]] :: ·) ++
  out265.map ([[2], [0, 1], [3], [5, 6], [4], [7]] :: ·) ++
  out399.map ([[2], [0, 1, 3, 5, 6], [4], [7]] :: ·) ++
  out267.map ([[2], [0, 1], [3], [5], [6], [4, 7]] :: ·) ++
  out400.map ([[2], [0, 1, 3, 5], [6], [4, 7]] :: ·) ++
  out401.map ([[2], [0], [1], [3], [5, 6], [4, 7]] :: ·) ++
  out402.map ([[2], [0, 1, 3], [5, 6], [4, 7]] :: ·) ++
  out274.map ([[2], [0, 1], [3, 5, 6], [4, 7]] :: ·) ++
  out403.map ([[2], [0], [1, 3, 5, 6], [4, 7]] :: ·) ++
  out404.map ([[2], [0, 1, 3, 5, 6], [4, 7]] :: ·) ++ [])

theorem checked405 : fastSearch 3 12 [2, 0, 1, 3, 5, 6, 4, 7] = out405 := by
  rewrite [fastSearch_step, next405]
  have terminal : [2, 0, 1, 3, 5, 6, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0], [1, 3, 5], [6], [4], [7]] = [2, 0, 5, 3, 1, 6, 4, 7] := rfl
  have step1 : afterEvent [[2], [0, 1], [3], [5, 6], [4], [7]] = [2, 1, 0, 3, 6, 5, 4, 7] := rfl
  have step2 : afterEvent [[2], [0, 1, 3, 5, 6], [4], [7]] = [2, 6, 5, 3, 1, 0, 4, 7] := rfl
  have step3 : afterEvent [[2], [0, 1], [3], [5], [6], [4, 7]] = [2, 1, 0, 3, 5, 6, 7, 4] := rfl
  have step4 : afterEvent [[2], [0, 1, 3, 5], [6], [4, 7]] = [2, 5, 3, 1, 0, 6, 7, 4] := rfl
  have step5 : afterEvent [[2], [0], [1], [3], [5, 6], [4, 7]] = [2, 0, 1, 3, 6, 5, 7, 4] := rfl
  have step6 : afterEvent [[2], [0, 1, 3], [5, 6], [4, 7]] = [2, 3, 1, 0, 6, 5, 7, 4] := rfl
  have step7 : afterEvent [[2], [0, 1], [3, 5, 6], [4, 7]] = [2, 1, 0, 6, 5, 3, 7, 4] := rfl
  have step8 : afterEvent [[2], [0], [1, 3, 5, 6], [4, 7]] = [2, 0, 6, 5, 3, 1, 7, 4] := rfl
  have step9 : afterEvent [[2], [0, 1, 3, 5, 6], [4, 7]] = [2, 6, 5, 3, 1, 0, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked354, checked265, checked399, checked267, checked400, checked401, checked402, checked274, checked403, checked404, out405, List.append_assoc]

def out417 : List Schedule := [] ++ (out406.map ([[2, 5, 6], [3], [0], [1], [4], [7]] :: ·) ++
  out407.map ([[2, 5], [6], [3], [0, 1], [4], [7]] :: ·) ++
  out408.map ([[2], [5, 6], [3], [0, 1], [4], [7]] :: ·) ++
  out343.map ([[2, 5], [6], [3], [0], [1, 4], [7]] :: ·) ++
  out409.map ([[2], [5, 6], [3], [0], [1, 4], [7]] :: ·) ++
  out410.map ([[2], [5], [6], [3], [0, 1, 4], [7]] :: ·) ++
  out411.map ([[2, 5, 6], [3], [0, 1, 4], [7]] :: ·) ++
  out345.map ([[2, 5], [6], [3], [0], [1], [4, 7]] :: ·) ++
  out412.map ([[2], [5, 6], [3], [0], [1], [4, 7]] :: ·) ++
  out413.map ([[2], [5], [6], [3], [0, 1], [4, 7]] :: ·) ++
  out414.map ([[2, 5, 6], [3], [0, 1], [4, 7]] :: ·) ++
  out349.map ([[2], [5], [6], [3], [0], [1, 4, 7]] :: ·) ++
  out415.map ([[2, 5, 6], [3], [0], [1, 4, 7]] :: ·) ++
  out416.map ([[2, 5, 6], [3], [0, 1, 4, 7]] :: ·) ++ [])

theorem checked417 : fastSearch 3 10 [2, 5, 6, 3, 0, 1, 4, 7] = out417 := by
  rewrite [fastSearch_step, next417]
  have terminal : [2, 5, 6, 3, 0, 1, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2, 5, 6], [3], [0], [1], [4], [7]] = [6, 5, 2, 3, 0, 1, 4, 7] := rfl
  have step1 : afterEvent [[2, 5], [6], [3], [0, 1], [4], [7]] = [5, 2, 6, 3, 1, 0, 4, 7] := rfl
  have step2 : afterEvent [[2], [5, 6], [3], [0, 1], [4], [7]] = [2, 6, 5, 3, 1, 0, 4, 7] := rfl
  have step3 : afterEvent [[2, 5], [6], [3], [0], [1, 4], [7]] = [5, 2, 6, 3, 0, 4, 1, 7] := rfl
  have step4 : afterEvent [[2], [5, 6], [3], [0], [1, 4], [7]] = [2, 6, 5, 3, 0, 4, 1, 7] := rfl
  have step5 : afterEvent [[2], [5], [6], [3], [0, 1, 4], [7]] = [2, 5, 6, 3, 4, 1, 0, 7] := rfl
  have step6 : afterEvent [[2, 5, 6], [3], [0, 1, 4], [7]] = [6, 5, 2, 3, 4, 1, 0, 7] := rfl
  have step7 : afterEvent [[2, 5], [6], [3], [0], [1], [4, 7]] = [5, 2, 6, 3, 0, 1, 7, 4] := rfl
  have step8 : afterEvent [[2], [5, 6], [3], [0], [1], [4, 7]] = [2, 6, 5, 3, 0, 1, 7, 4] := rfl
  have step9 : afterEvent [[2], [5], [6], [3], [0, 1], [4, 7]] = [2, 5, 6, 3, 1, 0, 7, 4] := rfl
  have step10 : afterEvent [[2, 5, 6], [3], [0, 1], [4, 7]] = [6, 5, 2, 3, 1, 0, 7, 4] := rfl
  have step11 : afterEvent [[2], [5], [6], [3], [0], [1, 4, 7]] = [2, 5, 6, 3, 0, 7, 4, 1] := rfl
  have step12 : afterEvent [[2, 5, 6], [3], [0], [1, 4, 7]] = [6, 5, 2, 3, 0, 7, 4, 1] := rfl
  have step13 : afterEvent [[2, 5, 6], [3], [0, 1, 4, 7]] = [6, 5, 2, 3, 7, 4, 1, 0] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]
  simp only [checked406, checked407, checked408, checked343, checked409, checked410, checked411, checked345, checked412, checked413, checked414, checked349, checked415, checked416, out417, List.append_assoc]

def out426 : List Schedule := [] ++ (out417.map ([[2], [5], [0, 3, 6], [1], [4], [7]] :: ·) ++
  out372.map ([[2, 5], [0], [3], [6], [1, 4], [7]] :: ·) ++
  out418.map ([[2, 5], [0, 3, 6], [1, 4], [7]] :: ·) ++
  out419.map ([[2, 5], [0], [3], [6], [1], [4, 7]] :: ·) ++
  out420.map ([[2, 5], [0, 3, 6], [1], [4, 7]] :: ·) ++
  out421.map ([[2], [5], [0], [3], [6], [1, 4, 7]] :: ·) ++
  out422.map ([[2], [5], [0, 3], [6], [1, 4, 7]] :: ·) ++
  out423.map ([[2], [5], [0], [3, 6], [1, 4, 7]] :: ·) ++
  out424.map ([[2], [5], [0, 3, 6], [1, 4, 7]] :: ·) ++
  out425.map ([[2, 5], [0, 3, 6], [1, 4, 7]] :: ·) ++ [])

theorem checked426 : fastSearch 3 11 [2, 5, 0, 3, 6, 1, 4, 7] = out426 := by
  rewrite [fastSearch_step, next426]
  have terminal : [2, 5, 0, 3, 6, 1, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [5], [0, 3, 6], [1], [4], [7]] = [2, 5, 6, 3, 0, 1, 4, 7] := rfl
  have step1 : afterEvent [[2, 5], [0], [3], [6], [1, 4], [7]] = [5, 2, 0, 3, 6, 4, 1, 7] := rfl
  have step2 : afterEvent [[2, 5], [0, 3, 6], [1, 4], [7]] = [5, 2, 6, 3, 0, 4, 1, 7] := rfl
  have step3 : afterEvent [[2, 5], [0], [3], [6], [1], [4, 7]] = [5, 2, 0, 3, 6, 1, 7, 4] := rfl
  have step4 : afterEvent [[2, 5], [0, 3, 6], [1], [4, 7]] = [5, 2, 6, 3, 0, 1, 7, 4] := rfl
  have step5 : afterEvent [[2], [5], [0], [3], [6], [1, 4, 7]] = [2, 5, 0, 3, 6, 7, 4, 1] := rfl
  have step6 : afterEvent [[2], [5], [0, 3], [6], [1, 4, 7]] = [2, 5, 3, 0, 6, 7, 4, 1] := rfl
  have step7 : afterEvent [[2], [5], [0], [3, 6], [1, 4, 7]] = [2, 5, 0, 6, 3, 7, 4, 1] := rfl
  have step8 : afterEvent [[2], [5], [0, 3, 6], [1, 4, 7]] = [2, 5, 6, 3, 0, 7, 4, 1] := rfl
  have step9 : afterEvent [[2, 5], [0, 3, 6], [1, 4, 7]] = [5, 2, 6, 3, 0, 7, 4, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked417, checked372, checked418, checked419, checked420, checked421, checked422, checked423, checked424, checked425, out426, List.append_assoc]

def out429 : List Schedule := [] ++ (out426.map ([[2], [0, 5], [3], [1, 6], [4], [7]] :: ·) ++
  out427.map ([[2], [0, 5], [3], [1], [6], [4, 7]] :: ·) ++
  out428.map ([[2], [0], [5], [3], [1, 6], [4, 7]] :: ·) ++ [])

theorem checked429 : fastSearch 3 12 [2, 0, 5, 3, 1, 6, 4, 7] = out429 := by
  rewrite [fastSearch_step, next429]
  have terminal : [2, 0, 5, 3, 1, 6, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 5], [3], [1, 6], [4], [7]] = [2, 5, 0, 3, 6, 1, 4, 7] := rfl
  have step1 : afterEvent [[2], [0, 5], [3], [1], [6], [4, 7]] = [2, 5, 0, 3, 1, 6, 7, 4] := rfl
  have step2 : afterEvent [[2], [0], [5], [3], [1, 6], [4, 7]] = [2, 0, 5, 3, 6, 1, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked426, checked427, checked428, out429, List.append_assoc]

def out431 : List Schedule := [] ++ (out384.map ([[2], [0], [1, 3, 5], [4], [7], [6]] :: ·) ++
  out289.map ([[2], [0, 1], [3], [5], [4, 7], [6]] :: ·) ++
  out430.map ([[2], [0, 1, 3, 5], [4, 7], [6]] :: ·) ++ [])

theorem checked431 : fastSearch 3 12 [2, 0, 1, 3, 5, 4, 7, 6] = out431 := by
  rewrite [fastSearch_step, next431]
  have terminal : [2, 0, 1, 3, 5, 4, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0], [1, 3, 5], [4], [7], [6]] = [2, 0, 5, 3, 1, 4, 7, 6] := rfl
  have step1 : afterEvent [[2], [0, 1], [3], [5], [4, 7], [6]] = [2, 1, 0, 3, 5, 7, 4, 6] := rfl
  have step2 : afterEvent [[2], [0, 1, 3, 5], [4, 7], [6]] = [2, 5, 3, 1, 0, 7, 4, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked384, checked289, checked430, out431, List.append_assoc]

def out437 : List Schedule := [] ++ (out433.map ([[2, 5], [0], [3], [1, 7], [4], [6]] :: ·) ++
  out434.map ([[2, 5], [0], [3], [1], [7], [4, 6]] :: ·) ++
  out435.map ([[2], [5], [0], [3], [1, 7], [4, 6]] :: ·) ++
  out436.map ([[2, 5], [0, 3], [1, 7], [4, 6]] :: ·) ++ [])

theorem checked437 : fastSearch 3 11 [2, 5, 0, 3, 1, 7, 4, 6] = out437 := by
  rewrite [fastSearch_step, next437]
  have terminal : [2, 5, 0, 3, 1, 7, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2, 5], [0], [3], [1, 7], [4], [6]] = [5, 2, 0, 3, 7, 1, 4, 6] := rfl
  have step1 : afterEvent [[2, 5], [0], [3], [1], [7], [4, 6]] = [5, 2, 0, 3, 1, 7, 6, 4] := rfl
  have step2 : afterEvent [[2], [5], [0], [3], [1, 7], [4, 6]] = [2, 5, 0, 3, 7, 1, 6, 4] := rfl
  have step3 : afterEvent [[2, 5], [0, 3], [1, 7], [4, 6]] = [5, 2, 3, 0, 7, 1, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked433, checked434, checked435, checked436, out437, List.append_assoc]

def out439 : List Schedule := [] ++ (out432.map ([[2], [0, 5], [3], [1, 4], [7], [6]] :: ·) ++
  out437.map ([[2], [0, 5], [3], [1], [4, 7], [6]] :: ·) ++
  out438.map ([[2], [0], [5], [3], [1, 4, 7], [6]] :: ·) ++ [])

theorem checked439 : fastSearch 3 12 [2, 0, 5, 3, 1, 4, 7, 6] = out439 := by
  rewrite [fastSearch_step, next439]
  have terminal : [2, 0, 5, 3, 1, 4, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 5], [3], [1, 4], [7], [6]] = [2, 5, 0, 3, 4, 1, 7, 6] := rfl
  have step1 : afterEvent [[2], [0, 5], [3], [1], [4, 7], [6]] = [2, 5, 0, 3, 1, 7, 4, 6] := rfl
  have step2 : afterEvent [[2], [0], [5], [3], [1, 4, 7], [6]] = [2, 0, 5, 3, 7, 4, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked432, checked437, checked438, out439, List.append_assoc]

def out442 : List Schedule := [] ++ (out395.map ([[0], [2], [1, 3, 5], [7], [6], [4]] :: ·) ++
  out440.map ([[0, 2], [1], [3], [5, 7], [6], [4]] :: ·) ++
  out441.map ([[0, 2], [1, 3, 5, 7], [6], [4]] :: ·) ++ [])

theorem checked442 : fastSearch 3 12 [0, 2, 1, 3, 5, 7, 6, 4] = out442 := by
  rewrite [fastSearch_step, next442]
  have terminal : [0, 2, 1, 3, 5, 7, 6, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [2], [1, 3, 5], [7], [6], [4]] = [0, 2, 5, 3, 1, 7, 6, 4] := rfl
  have step1 : afterEvent [[0, 2], [1], [3], [5, 7], [6], [4]] = [2, 0, 1, 3, 7, 5, 6, 4] := rfl
  have step2 : afterEvent [[0, 2], [1, 3, 5, 7], [6], [4]] = [2, 0, 7, 5, 3, 1, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked395, checked440, checked441, out442, List.append_assoc]

def out448 : List Schedule := [] ++ (out443.map ([[0, 2], [3], [1, 5], [7], [6], [4]] :: ·) ++
  out444.map ([[0, 2], [3], [1], [5, 7], [6], [4]] :: ·) ++
  out445.map ([[0], [2], [3], [1, 5, 7], [6], [4]] :: ·) ++
  out446.map ([[0], [2, 3], [1, 5, 7], [6], [4]] :: ·) ++
  out447.map ([[0, 2, 3], [1, 5, 7], [6], [4]] :: ·) ++ [])

theorem checked448 : fastSearch 3 12 [0, 2, 3, 1, 5, 7, 6, 4] = out448 := by
  rewrite [fastSearch_step, next448]
  have terminal : [0, 2, 3, 1, 5, 7, 6, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2], [3], [1, 5], [7], [6], [4]] = [2, 0, 3, 5, 1, 7, 6, 4] := rfl
  have step1 : afterEvent [[0, 2], [3], [1], [5, 7], [6], [4]] = [2, 0, 3, 1, 7, 5, 6, 4] := rfl
  have step2 : afterEvent [[0], [2], [3], [1, 5, 7], [6], [4]] = [0, 2, 3, 7, 5, 1, 6, 4] := rfl
  have step3 : afterEvent [[0], [2, 3], [1, 5, 7], [6], [4]] = [0, 3, 2, 7, 5, 1, 6, 4] := rfl
  have step4 : afterEvent [[0, 2, 3], [1, 5, 7], [6], [4]] = [3, 2, 0, 7, 5, 1, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4]
  simp only [checked443, checked444, checked445, checked446, checked447, out448, List.append_assoc]

def out452 : List Schedule := [] ++ (out398.map ([[0], [2], [1, 3, 5], [4], [6], [7]] :: ·) ++
  out405.map ([[0, 2], [1], [3], [5], [4, 6], [7]] :: ·) ++
  out429.map ([[0, 2], [1, 3, 5], [4, 6], [7]] :: ·) ++
  out431.map ([[0, 2], [1], [3], [5], [4], [6, 7]] :: ·) ++
  out439.map ([[0, 2], [1, 3, 5], [4], [6, 7]] :: ·) ++
  out442.map ([[0], [2], [1], [3], [5], [4, 6, 7]] :: ·) ++
  out448.map ([[0], [2], [1, 3], [5], [4, 6, 7]] :: ·) ++
  out449.map ([[0], [2], [1], [3, 5], [4, 6, 7]] :: ·) ++
  out450.map ([[0], [2], [1, 3, 5], [4, 6, 7]] :: ·) ++
  out451.map ([[0, 2], [1, 3, 5], [4, 6, 7]] :: ·) ++ [])

theorem checked452 : fastSearch 3 13 [0, 2, 1, 3, 5, 4, 6, 7] = out452 := by
  rewrite [fastSearch_step, next452]
  have terminal : [0, 2, 1, 3, 5, 4, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [2], [1, 3, 5], [4], [6], [7]] = [0, 2, 5, 3, 1, 4, 6, 7] := rfl
  have step1 : afterEvent [[0, 2], [1], [3], [5], [4, 6], [7]] = [2, 0, 1, 3, 5, 6, 4, 7] := rfl
  have step2 : afterEvent [[0, 2], [1, 3, 5], [4, 6], [7]] = [2, 0, 5, 3, 1, 6, 4, 7] := rfl
  have step3 : afterEvent [[0, 2], [1], [3], [5], [4], [6, 7]] = [2, 0, 1, 3, 5, 4, 7, 6] := rfl
  have step4 : afterEvent [[0, 2], [1, 3, 5], [4], [6, 7]] = [2, 0, 5, 3, 1, 4, 7, 6] := rfl
  have step5 : afterEvent [[0], [2], [1], [3], [5], [4, 6, 7]] = [0, 2, 1, 3, 5, 7, 6, 4] := rfl
  have step6 : afterEvent [[0], [2], [1, 3], [5], [4, 6, 7]] = [0, 2, 3, 1, 5, 7, 6, 4] := rfl
  have step7 : afterEvent [[0], [2], [1], [3, 5], [4, 6, 7]] = [0, 2, 1, 5, 3, 7, 6, 4] := rfl
  have step8 : afterEvent [[0], [2], [1, 3, 5], [4, 6, 7]] = [0, 2, 5, 3, 1, 7, 6, 4] := rfl
  have step9 : afterEvent [[0, 2], [1, 3, 5], [4, 6, 7]] = [2, 0, 5, 3, 1, 7, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked398, checked405, checked429, checked431, checked439, checked442, checked448, checked449, checked450, checked451, out452, List.append_assoc]

def out456 : List Schedule := [] ++ (out453.map ([[3], [2], [1, 5], [0, 6], [4], [7]] :: ·) ++
  out454.map ([[3], [2], [1, 5], [0], [6], [4, 7]] :: ·) ++
  out455.map ([[3], [2], [1], [5], [0, 6], [4, 7]] :: ·) ++ [])

theorem checked456 : fastSearch 3 12 [3, 2, 1, 5, 0, 6, 4, 7] = out456 := by
  rewrite [fastSearch_step, next456]
  have terminal : [3, 2, 1, 5, 0, 6, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [2], [1, 5], [0, 6], [4], [7]] = [3, 2, 5, 1, 6, 0, 4, 7] := rfl
  have step1 : afterEvent [[3], [2], [1, 5], [0], [6], [4, 7]] = [3, 2, 5, 1, 0, 6, 7, 4] := rfl
  have step2 : afterEvent [[3], [2], [1], [5], [0, 6], [4, 7]] = [3, 2, 1, 5, 6, 0, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked453, checked454, checked455, out456, List.append_assoc]

end MarkedDeterminantCoverage3
