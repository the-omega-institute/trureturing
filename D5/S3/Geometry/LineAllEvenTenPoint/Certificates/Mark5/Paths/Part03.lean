/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/Paths/Part03
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/Paths/Part03.checked511
   digest: Combine exact sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.Paths.Part02

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0

attribute [local irreducible] fastSearch

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out511 : List Schedule := [] ++ (out507.map ([[0, 4], [2], [1, 3], [7], [5], [6]] :: ·) ++
  out508.map ([[0, 4], [2], [1], [3, 7], [5], [6]] :: ·) ++
  out509.map ([[0], [4], [2], [1, 3, 7], [5], [6]] :: ·) ++
  out510.map ([[0], [4], [2], [1, 3, 7], [5, 6]] :: ·) ++ [])

theorem checked511 : fastSearch 5 12 [0, 4, 2, 1, 3, 7, 5, 6] = out511 := by
  rewrite [fastSearch_step, next511]
  have terminal : [0, 4, 2, 1, 3, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 4], [2], [1, 3], [7], [5], [6]] = [4, 0, 2, 3, 1, 7, 5, 6] := rfl
  have step1 : afterEvent [[0, 4], [2], [1], [3, 7], [5], [6]] = [4, 0, 2, 1, 7, 3, 5, 6] := rfl
  have step2 : afterEvent [[0], [4], [2], [1, 3, 7], [5], [6]] = [0, 4, 2, 7, 3, 1, 5, 6] := rfl
  have step3 : afterEvent [[0], [4], [2], [1, 3, 7], [5, 6]] = [0, 4, 2, 7, 3, 1, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked507, checked508, checked509, checked510, out511, List.append_assoc]

def out525 : List Schedule := [] ++ (out513.map ([[0, 1, 2], [4], [7], [5], [3], [6]] :: ·) ++
  out180.map ([[0, 1], [2, 4], [7], [5], [3], [6]] :: ·) ++
  out514.map ([[0], [1, 2, 4], [7], [5], [3], [6]] :: ·) ++
  out515.map ([[0, 1], [2], [4, 7], [5], [3], [6]] :: ·) ++
  out516.map ([[0], [1, 2], [4, 7], [5], [3], [6]] :: ·) ++
  out517.map ([[0], [1], [2, 4, 7], [5], [3], [6]] :: ·) ++
  out518.map ([[0, 1, 2, 4, 7], [5], [3], [6]] :: ·) ++
  out519.map ([[0, 1], [2], [4], [7], [5], [3, 6]] :: ·) ++
  out520.map ([[0], [1, 2], [4], [7], [5], [3, 6]] :: ·) ++
  out521.map ([[0], [1], [2, 4], [7], [5], [3, 6]] :: ·) ++
  out522.map ([[0], [1], [2], [4, 7], [5], [3, 6]] :: ·) ++
  out523.map ([[0, 1, 2], [4, 7], [5], [3, 6]] :: ·) ++
  out524.map ([[0, 1], [2, 4, 7], [5], [3, 6]] :: ·) ++ [])

theorem checked525 : fastSearch 5 12 [0, 1, 2, 4, 7, 5, 3, 6] = out525 := by
  rewrite [fastSearch_step, next525]
  have terminal : [0, 1, 2, 4, 7, 5, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 2], [4], [7], [5], [3], [6]] = [2, 1, 0, 4, 7, 5, 3, 6] := rfl
  have step1 : afterEvent [[0, 1], [2, 4], [7], [5], [3], [6]] = [1, 0, 4, 2, 7, 5, 3, 6] := rfl
  have step2 : afterEvent [[0], [1, 2, 4], [7], [5], [3], [6]] = [0, 4, 2, 1, 7, 5, 3, 6] := rfl
  have step3 : afterEvent [[0, 1], [2], [4, 7], [5], [3], [6]] = [1, 0, 2, 7, 4, 5, 3, 6] := rfl
  have step4 : afterEvent [[0], [1, 2], [4, 7], [5], [3], [6]] = [0, 2, 1, 7, 4, 5, 3, 6] := rfl
  have step5 : afterEvent [[0], [1], [2, 4, 7], [5], [3], [6]] = [0, 1, 7, 4, 2, 5, 3, 6] := rfl
  have step6 : afterEvent [[0, 1, 2, 4, 7], [5], [3], [6]] = [7, 4, 2, 1, 0, 5, 3, 6] := rfl
  have step7 : afterEvent [[0, 1], [2], [4], [7], [5], [3, 6]] = [1, 0, 2, 4, 7, 5, 6, 3] := rfl
  have step8 : afterEvent [[0], [1, 2], [4], [7], [5], [3, 6]] = [0, 2, 1, 4, 7, 5, 6, 3] := rfl
  have step9 : afterEvent [[0], [1], [2, 4], [7], [5], [3, 6]] = [0, 1, 4, 2, 7, 5, 6, 3] := rfl
  have step10 : afterEvent [[0], [1], [2], [4, 7], [5], [3, 6]] = [0, 1, 2, 7, 4, 5, 6, 3] := rfl
  have step11 : afterEvent [[0, 1, 2], [4, 7], [5], [3, 6]] = [2, 1, 0, 7, 4, 5, 6, 3] := rfl
  have step12 : afterEvent [[0, 1], [2, 4, 7], [5], [3, 6]] = [1, 0, 7, 4, 2, 5, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12]
  simp only [checked513, checked180, checked514, checked515, checked516, checked517, checked518, checked519, checked520, checked521, checked522, checked523, checked524, out525, List.append_assoc]

def out530 : List Schedule := [] ++ (out527.map ([[1], [0, 4], [2, 7], [5], [3], [6]] :: ·) ++
  out528.map ([[1], [0, 4], [2], [7], [5], [3, 6]] :: ·) ++
  out529.map ([[1], [0], [4], [2, 7], [5], [3, 6]] :: ·) ++ [])

theorem checked530 : fastSearch 5 12 [1, 0, 4, 2, 7, 5, 3, 6] = out530 := by
  rewrite [fastSearch_step, next530]
  have terminal : [1, 0, 4, 2, 7, 5, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 4], [2, 7], [5], [3], [6]] = [1, 4, 0, 7, 2, 5, 3, 6] := rfl
  have step1 : afterEvent [[1], [0, 4], [2], [7], [5], [3, 6]] = [1, 4, 0, 2, 7, 5, 6, 3] := rfl
  have step2 : afterEvent [[1], [0], [4], [2, 7], [5], [3, 6]] = [1, 0, 4, 7, 2, 5, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked527, checked528, checked529, out530, List.append_assoc]

def out533 : List Schedule := [] ++ (out8.map ([[0, 1, 2], [4], [3], [5], [7], [6]] :: ·) ++
  out182.map ([[0, 1], [2, 4], [3], [5], [7], [6]] :: ·) ++
  out502.map ([[0], [1, 2, 4], [3], [5], [7], [6]] :: ·) ++
  out503.map ([[0, 1, 2], [4], [3, 5], [7], [6]] :: ·) ++
  out504.map ([[0], [1, 2, 4], [3, 5], [7], [6]] :: ·) ++
  out505.map ([[0, 1, 2, 4], [3, 5], [7], [6]] :: ·) ++
  out506.map ([[0, 1, 2], [4], [3], [5, 7], [6]] :: ·) ++
  out511.map ([[0], [1, 2, 4], [3], [5, 7], [6]] :: ·) ++
  out512.map ([[0, 1, 2, 4], [3], [5, 7], [6]] :: ·) ++
  out525.map ([[0], [1], [2], [4], [3, 5, 7], [6]] :: ·) ++
  out526.map ([[0, 1, 2], [4], [3, 5, 7], [6]] :: ·) ++
  out530.map ([[0, 1], [2, 4], [3, 5, 7], [6]] :: ·) ++
  out531.map ([[0], [1, 2, 4], [3, 5, 7], [6]] :: ·) ++
  out532.map ([[0, 1, 2, 4], [3, 5, 7], [6]] :: ·) ++ [])

theorem checked533 : fastSearch 5 13 [0, 1, 2, 4, 3, 5, 7, 6] = out533 := by
  rewrite [fastSearch_step, next533]
  have terminal : [0, 1, 2, 4, 3, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 2], [4], [3], [5], [7], [6]] = [2, 1, 0, 4, 3, 5, 7, 6] := rfl
  have step1 : afterEvent [[0, 1], [2, 4], [3], [5], [7], [6]] = [1, 0, 4, 2, 3, 5, 7, 6] := rfl
  have step2 : afterEvent [[0], [1, 2, 4], [3], [5], [7], [6]] = [0, 4, 2, 1, 3, 5, 7, 6] := rfl
  have step3 : afterEvent [[0, 1, 2], [4], [3, 5], [7], [6]] = [2, 1, 0, 4, 5, 3, 7, 6] := rfl
  have step4 : afterEvent [[0], [1, 2, 4], [3, 5], [7], [6]] = [0, 4, 2, 1, 5, 3, 7, 6] := rfl
  have step5 : afterEvent [[0, 1, 2, 4], [3, 5], [7], [6]] = [4, 2, 1, 0, 5, 3, 7, 6] := rfl
  have step6 : afterEvent [[0, 1, 2], [4], [3], [5, 7], [6]] = [2, 1, 0, 4, 3, 7, 5, 6] := rfl
  have step7 : afterEvent [[0], [1, 2, 4], [3], [5, 7], [6]] = [0, 4, 2, 1, 3, 7, 5, 6] := rfl
  have step8 : afterEvent [[0, 1, 2, 4], [3], [5, 7], [6]] = [4, 2, 1, 0, 3, 7, 5, 6] := rfl
  have step9 : afterEvent [[0], [1], [2], [4], [3, 5, 7], [6]] = [0, 1, 2, 4, 7, 5, 3, 6] := rfl
  have step10 : afterEvent [[0, 1, 2], [4], [3, 5, 7], [6]] = [2, 1, 0, 4, 7, 5, 3, 6] := rfl
  have step11 : afterEvent [[0, 1], [2, 4], [3, 5, 7], [6]] = [1, 0, 4, 2, 7, 5, 3, 6] := rfl
  have step12 : afterEvent [[0], [1, 2, 4], [3, 5, 7], [6]] = [0, 4, 2, 1, 7, 5, 3, 6] := rfl
  have step13 : afterEvent [[0, 1, 2, 4], [3, 5, 7], [6]] = [4, 2, 1, 0, 7, 5, 3, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]
  simp only [checked8, checked182, checked502, checked503, checked504, checked505, checked506, checked511, checked512, checked525, checked526, checked530, checked531, checked532, out533, List.append_assoc]

def out546 : List Schedule := [] ++ (out536.map ([[1, 3], [0, 2], [5], [7], [4], [6]] :: ·) ++
  out537.map ([[1], [3], [0], [2, 5, 7], [4], [6]] :: ·) ++
  out538.map ([[1, 3], [0, 2, 5, 7], [4], [6]] :: ·) ++
  out539.map ([[1, 3], [0], [2], [5], [7], [4, 6]] :: ·) ++
  out540.map ([[1], [3], [0, 2], [5], [7], [4, 6]] :: ·) ++
  out541.map ([[1, 3], [0, 2, 5], [7], [4, 6]] :: ·) ++
  out542.map ([[1, 3], [0, 2], [5, 7], [4, 6]] :: ·) ++
  out543.map ([[1, 3], [0], [2, 5, 7], [4, 6]] :: ·) ++
  out544.map ([[1], [3], [0, 2, 5, 7], [4, 6]] :: ·) ++
  out545.map ([[1, 3], [0, 2, 5, 7], [4, 6]] :: ·) ++ [])

theorem checked546 : fastSearch 5 12 [1, 3, 0, 2, 5, 7, 4, 6] = out546 := by
  rewrite [fastSearch_step, next546]
  have terminal : [1, 3, 0, 2, 5, 7, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [0, 2], [5], [7], [4], [6]] = [3, 1, 2, 0, 5, 7, 4, 6] := rfl
  have step1 : afterEvent [[1], [3], [0], [2, 5, 7], [4], [6]] = [1, 3, 0, 7, 5, 2, 4, 6] := rfl
  have step2 : afterEvent [[1, 3], [0, 2, 5, 7], [4], [6]] = [3, 1, 7, 5, 2, 0, 4, 6] := rfl
  have step3 : afterEvent [[1, 3], [0], [2], [5], [7], [4, 6]] = [3, 1, 0, 2, 5, 7, 6, 4] := rfl
  have step4 : afterEvent [[1], [3], [0, 2], [5], [7], [4, 6]] = [1, 3, 2, 0, 5, 7, 6, 4] := rfl
  have step5 : afterEvent [[1, 3], [0, 2, 5], [7], [4, 6]] = [3, 1, 5, 2, 0, 7, 6, 4] := rfl
  have step6 : afterEvent [[1, 3], [0, 2], [5, 7], [4, 6]] = [3, 1, 2, 0, 7, 5, 6, 4] := rfl
  have step7 : afterEvent [[1, 3], [0], [2, 5, 7], [4, 6]] = [3, 1, 0, 7, 5, 2, 6, 4] := rfl
  have step8 : afterEvent [[1], [3], [0, 2, 5, 7], [4, 6]] = [1, 3, 7, 5, 2, 0, 6, 4] := rfl
  have step9 : afterEvent [[1, 3], [0, 2, 5, 7], [4, 6]] = [3, 1, 7, 5, 2, 0, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked536, checked537, checked538, checked539, checked540, checked541, checked542, checked543, checked544, checked545, out546, List.append_assoc]

def out547 : List Schedule := [] ++ (out546.map ([[1], [0, 3], [2], [5], [4, 7], [6]] :: ·) ++ [])

theorem checked547 : fastSearch 5 13 [1, 0, 3, 2, 5, 4, 7, 6] = out547 := by
  rewrite [fastSearch_step, next547]
  have terminal : [1, 0, 3, 2, 5, 4, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 3], [2], [5], [4, 7], [6]] = [1, 3, 0, 2, 5, 7, 4, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0]
  simp only [checked546, out547, List.append_assoc]

def out559 : List Schedule := [] ++ (out556.map ([[2], [1, 3], [0, 7], [4], [6], [5]] :: ·) ++
  out557.map ([[2], [1, 3], [0], [7], [4, 6], [5]] :: ·) ++
  out558.map ([[2], [1], [3], [0, 7], [4, 6], [5]] :: ·) ++ [])

theorem checked559 : fastSearch 5 12 [2, 1, 3, 0, 7, 4, 6, 5] = out559 := by
  rewrite [fastSearch_step, next559]
  have terminal : [2, 1, 3, 0, 7, 4, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 3], [0, 7], [4], [6], [5]] = [2, 3, 1, 7, 0, 4, 6, 5] := rfl
  have step1 : afterEvent [[2], [1, 3], [0], [7], [4, 6], [5]] = [2, 3, 1, 0, 7, 6, 4, 5] := rfl
  have step2 : afterEvent [[2], [1], [3], [0, 7], [4, 6], [5]] = [2, 1, 3, 7, 0, 6, 4, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked556, checked557, checked558, out559, List.append_assoc]

def out561 : List Schedule := [] ++ (out10.map ([[2], [1], [0, 3, 4], [7], [6], [5]] :: ·) ++
  out559.map ([[2], [1], [0, 3], [4, 7], [6], [5]] :: ·) ++
  out560.map ([[2], [1], [0], [3, 4, 7], [6], [5]] :: ·) ++ [])

theorem checked561 : fastSearch 5 13 [2, 1, 0, 3, 4, 7, 6, 5] = out561 := by
  rewrite [fastSearch_step, next561]
  have terminal : [2, 1, 0, 3, 4, 7, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0, 3, 4], [7], [6], [5]] = [2, 1, 4, 3, 0, 7, 6, 5] := rfl
  have step1 : afterEvent [[2], [1], [0, 3], [4, 7], [6], [5]] = [2, 1, 3, 0, 7, 4, 6, 5] := rfl
  have step2 : afterEvent [[2], [1], [0], [3, 4, 7], [6], [5]] = [2, 1, 0, 7, 4, 3, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked10, checked559, checked560, out561, List.append_assoc]

def out571 : List Schedule := [] ++ (out567.map ([[1, 3], [0, 7], [2], [6], [4], [5]] :: ·) ++
  out568.map ([[1, 3], [0], [7], [2, 6], [4], [5]] :: ·) ++
  out569.map ([[1], [3], [0, 7], [2, 6], [4], [5]] :: ·) ++
  out570.map ([[1, 3], [0, 7], [2, 6], [4, 5]] :: ·) ++ [])

theorem checked571 : fastSearch 5 11 [1, 3, 0, 7, 2, 6, 4, 5] = out571 := by
  rewrite [fastSearch_step, next571]
  have terminal : [1, 3, 0, 7, 2, 6, 4, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [0, 7], [2], [6], [4], [5]] = [3, 1, 7, 0, 2, 6, 4, 5] := rfl
  have step1 : afterEvent [[1, 3], [0], [7], [2, 6], [4], [5]] = [3, 1, 0, 7, 6, 2, 4, 5] := rfl
  have step2 : afterEvent [[1], [3], [0, 7], [2, 6], [4], [5]] = [1, 3, 7, 0, 6, 2, 4, 5] := rfl
  have step3 : afterEvent [[1, 3], [0, 7], [2, 6], [4, 5]] = [3, 1, 7, 0, 6, 2, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked567, checked568, checked569, checked570, out571, List.append_assoc]

def out573 : List Schedule := [] ++ (out562.map ([[1, 3], [0, 2], [7], [4], [6], [5]] :: ·) ++
  out563.map ([[1, 3], [0], [2, 7], [4], [6], [5]] :: ·) ++
  out564.map ([[1], [3], [0, 2, 7], [4], [6], [5]] :: ·) ++
  out565.map ([[1, 3], [0], [2], [7], [4, 6], [5]] :: ·) ++
  out566.map ([[1], [3], [0, 2], [7], [4, 6], [5]] :: ·) ++
  out571.map ([[1], [3], [0], [2, 7], [4, 6], [5]] :: ·) ++
  out572.map ([[1, 3], [0, 2, 7], [4, 6], [5]] :: ·) ++ [])

theorem checked573 : fastSearch 5 12 [1, 3, 0, 2, 7, 4, 6, 5] = out573 := by
  rewrite [fastSearch_step, next573]
  have terminal : [1, 3, 0, 2, 7, 4, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [0, 2], [7], [4], [6], [5]] = [3, 1, 2, 0, 7, 4, 6, 5] := rfl
  have step1 : afterEvent [[1, 3], [0], [2, 7], [4], [6], [5]] = [3, 1, 0, 7, 2, 4, 6, 5] := rfl
  have step2 : afterEvent [[1], [3], [0, 2, 7], [4], [6], [5]] = [1, 3, 7, 2, 0, 4, 6, 5] := rfl
  have step3 : afterEvent [[1, 3], [0], [2], [7], [4, 6], [5]] = [3, 1, 0, 2, 7, 6, 4, 5] := rfl
  have step4 : afterEvent [[1], [3], [0, 2], [7], [4, 6], [5]] = [1, 3, 2, 0, 7, 6, 4, 5] := rfl
  have step5 : afterEvent [[1], [3], [0], [2, 7], [4, 6], [5]] = [1, 3, 0, 7, 2, 6, 4, 5] := rfl
  have step6 : afterEvent [[1, 3], [0, 2, 7], [4, 6], [5]] = [3, 1, 7, 2, 0, 6, 4, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked562, checked563, checked564, checked565, checked566, checked571, checked572, out573, List.append_assoc]

def out577 : List Schedule := [] ++ (out574.map ([[1], [0, 3, 7], [4], [2], [6], [5]] :: ·) ++
  out575.map ([[1], [0, 3], [7], [4], [2, 6], [5]] :: ·) ++
  out576.map ([[1], [0], [3, 7], [4], [2, 6], [5]] :: ·) ++ [])

theorem checked577 : fastSearch 5 12 [1, 0, 3, 7, 4, 2, 6, 5] = out577 := by
  rewrite [fastSearch_step, next577]
  have terminal : [1, 0, 3, 7, 4, 2, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 3, 7], [4], [2], [6], [5]] = [1, 7, 3, 0, 4, 2, 6, 5] := rfl
  have step1 : afterEvent [[1], [0, 3], [7], [4], [2, 6], [5]] = [1, 3, 0, 7, 4, 6, 2, 5] := rfl
  have step2 : afterEvent [[1], [0], [3, 7], [4], [2, 6], [5]] = [1, 0, 7, 3, 4, 6, 2, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked574, checked575, checked576, out577, List.append_assoc]

def out578 : List Schedule := [] ++ (out96.map ([[1], [0, 3], [2, 4], [7], [6], [5]] :: ·) ++
  out573.map ([[1], [0, 3], [2], [4, 7], [6], [5]] :: ·) ++
  out577.map ([[1], [0], [3], [2, 4, 7], [6], [5]] :: ·) ++ [])

theorem checked578 : fastSearch 5 13 [1, 0, 3, 2, 4, 7, 6, 5] = out578 := by
  rewrite [fastSearch_step, next578]
  have terminal : [1, 0, 3, 2, 4, 7, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 3], [2, 4], [7], [6], [5]] = [1, 3, 0, 4, 2, 7, 6, 5] := rfl
  have step1 : afterEvent [[1], [0, 3], [2], [4, 7], [6], [5]] = [1, 3, 0, 2, 7, 4, 6, 5] := rfl
  have step2 : afterEvent [[1], [0], [3], [2, 4, 7], [6], [5]] = [1, 0, 3, 7, 4, 2, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked96, checked573, checked577, out578, List.append_assoc]

def out581 : List Schedule := [] ++ (out129.map ([[0, 3], [2], [1, 4], [7], [6], [5]] :: ·) ++
  out579.map ([[0, 3], [2], [1], [4, 7], [6], [5]] :: ·) ++
  out580.map ([[0], [3], [2], [1, 4, 7], [6], [5]] :: ·) ++ [])

theorem checked581 : fastSearch 5 13 [0, 3, 2, 1, 4, 7, 6, 5] = out581 := by
  rewrite [fastSearch_step, next581]
  have terminal : [0, 3, 2, 1, 4, 7, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [2], [1, 4], [7], [6], [5]] = [3, 0, 2, 4, 1, 7, 6, 5] := rfl
  have step1 : afterEvent [[0, 3], [2], [1], [4, 7], [6], [5]] = [3, 0, 2, 1, 7, 4, 6, 5] := rfl
  have step2 : afterEvent [[0], [3], [2], [1, 4, 7], [6], [5]] = [0, 3, 2, 7, 4, 1, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked129, checked579, checked580, out581, List.append_assoc]

def out585 : List Schedule := [] ++ (out583.map ([[2], [1, 4], [0, 7], [3], [6], [5]] :: ·) ++
  out263.map ([[2], [1, 4], [0], [7], [3, 6], [5]] :: ·) ++
  out584.map ([[2], [1], [4], [0, 7], [3, 6], [5]] :: ·) ++ [])

theorem checked585 : fastSearch 5 11 [2, 1, 4, 0, 7, 3, 6, 5] = out585 := by
  rewrite [fastSearch_step, next585]
  have terminal : [2, 1, 4, 0, 7, 3, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 4], [0, 7], [3], [6], [5]] = [2, 4, 1, 7, 0, 3, 6, 5] := rfl
  have step1 : afterEvent [[2], [1, 4], [0], [7], [3, 6], [5]] = [2, 4, 1, 0, 7, 6, 3, 5] := rfl
  have step2 : afterEvent [[2], [1], [4], [0, 7], [3, 6], [5]] = [2, 1, 4, 7, 0, 6, 3, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked583, checked263, checked584, out585, List.append_assoc]

def out592 : List Schedule := [] ++ (out585.map ([[1, 2], [0, 4], [7], [3], [6], [5]] :: ·) ++
  out586.map ([[1, 2], [0], [4, 7], [3], [6], [5]] :: ·) ++
  out587.map ([[1], [2], [0, 4, 7], [3], [6], [5]] :: ·) ++
  out588.map ([[1, 2], [0], [4], [7], [3, 6], [5]] :: ·) ++
  out589.map ([[1], [2], [0, 4], [7], [3, 6], [5]] :: ·) ++
  out590.map ([[1], [2], [0], [4, 7], [3, 6], [5]] :: ·) ++
  out591.map ([[1, 2], [0, 4, 7], [3, 6], [5]] :: ·) ++ [])

theorem checked592 : fastSearch 5 12 [1, 2, 0, 4, 7, 3, 6, 5] = out592 := by
  rewrite [fastSearch_step, next592]
  have terminal : [1, 2, 0, 4, 7, 3, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2], [0, 4], [7], [3], [6], [5]] = [2, 1, 4, 0, 7, 3, 6, 5] := rfl
  have step1 : afterEvent [[1, 2], [0], [4, 7], [3], [6], [5]] = [2, 1, 0, 7, 4, 3, 6, 5] := rfl
  have step2 : afterEvent [[1], [2], [0, 4, 7], [3], [6], [5]] = [1, 2, 7, 4, 0, 3, 6, 5] := rfl
  have step3 : afterEvent [[1, 2], [0], [4], [7], [3, 6], [5]] = [2, 1, 0, 4, 7, 6, 3, 5] := rfl
  have step4 : afterEvent [[1], [2], [0, 4], [7], [3, 6], [5]] = [1, 2, 4, 0, 7, 6, 3, 5] := rfl
  have step5 : afterEvent [[1], [2], [0], [4, 7], [3, 6], [5]] = [1, 2, 0, 7, 4, 6, 3, 5] := rfl
  have step6 : afterEvent [[1, 2], [0, 4, 7], [3, 6], [5]] = [2, 1, 7, 4, 0, 6, 3, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked585, checked586, checked587, checked588, checked589, checked590, checked591, out592, List.append_assoc]

def out600 : List Schedule := [] ++ (out593.map ([[1, 4], [0, 7], [2], [3], [6], [5]] :: ·) ++
  out594.map ([[1, 4], [0], [7], [2, 3], [6], [5]] :: ·) ++
  out595.map ([[1], [4], [0, 7], [2, 3], [6], [5]] :: ·) ++
  out596.map ([[1, 4], [0], [7], [2], [3, 6], [5]] :: ·) ++
  out597.map ([[1], [4], [0, 7], [2], [3, 6], [5]] :: ·) ++
  out598.map ([[1], [4], [0], [7], [2, 3, 6], [5]] :: ·) ++
  out599.map ([[1, 4], [0, 7], [2, 3, 6], [5]] :: ·) ++ [])

theorem checked600 : fastSearch 5 11 [1, 4, 0, 7, 2, 3, 6, 5] = out600 := by
  rewrite [fastSearch_step, next600]
  have terminal : [1, 4, 0, 7, 2, 3, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 4], [0, 7], [2], [3], [6], [5]] = [4, 1, 7, 0, 2, 3, 6, 5] := rfl
  have step1 : afterEvent [[1, 4], [0], [7], [2, 3], [6], [5]] = [4, 1, 0, 7, 3, 2, 6, 5] := rfl
  have step2 : afterEvent [[1], [4], [0, 7], [2, 3], [6], [5]] = [1, 4, 7, 0, 3, 2, 6, 5] := rfl
  have step3 : afterEvent [[1, 4], [0], [7], [2], [3, 6], [5]] = [4, 1, 0, 7, 2, 6, 3, 5] := rfl
  have step4 : afterEvent [[1], [4], [0, 7], [2], [3, 6], [5]] = [1, 4, 7, 0, 2, 6, 3, 5] := rfl
  have step5 : afterEvent [[1], [4], [0], [7], [2, 3, 6], [5]] = [1, 4, 0, 7, 6, 3, 2, 5] := rfl
  have step6 : afterEvent [[1, 4], [0, 7], [2, 3, 6], [5]] = [4, 1, 7, 0, 6, 3, 2, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked593, checked594, checked595, checked596, checked597, checked598, checked599, out600, List.append_assoc]

def out603 : List Schedule := [] ++ (out600.map ([[1], [0, 4], [2, 7], [3], [6], [5]] :: ·) ++
  out601.map ([[1], [0, 4], [2], [7], [3, 6], [5]] :: ·) ++
  out602.map ([[1], [0], [4], [2, 7], [3, 6], [5]] :: ·) ++ [])

theorem checked603 : fastSearch 5 12 [1, 0, 4, 2, 7, 3, 6, 5] = out603 := by
  rewrite [fastSearch_step, next603]
  have terminal : [1, 0, 4, 2, 7, 3, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 4], [2, 7], [3], [6], [5]] = [1, 4, 0, 7, 2, 3, 6, 5] := rfl
  have step1 : afterEvent [[1], [0, 4], [2], [7], [3, 6], [5]] = [1, 4, 0, 2, 7, 6, 3, 5] := rfl
  have step2 : afterEvent [[1], [0], [4], [2, 7], [3, 6], [5]] = [1, 0, 4, 7, 2, 6, 3, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked600, checked601, checked602, out603, List.append_assoc]

def out604 : List Schedule := [] ++ (out183.map ([[1], [0, 2, 4], [3], [7], [6], [5]] :: ·) ++
  out592.map ([[1], [0, 2], [4], [3, 7], [6], [5]] :: ·) ++
  out603.map ([[1], [0], [2, 4], [3, 7], [6], [5]] :: ·) ++ [])

theorem checked604 : fastSearch 5 13 [1, 0, 2, 4, 3, 7, 6, 5] = out604 := by
  rewrite [fastSearch_step, next604]
  have terminal : [1, 0, 2, 4, 3, 7, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 4], [3], [7], [6], [5]] = [1, 4, 2, 0, 3, 7, 6, 5] := rfl
  have step1 : afterEvent [[1], [0, 2], [4], [3, 7], [6], [5]] = [1, 2, 0, 4, 7, 3, 6, 5] := rfl
  have step2 : afterEvent [[1], [0], [2, 4], [3, 7], [6], [5]] = [1, 0, 4, 2, 7, 3, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked183, checked592, checked603, out604, List.append_assoc]

def out609 : List Schedule := [] ++ (out605.map ([[2], [0, 1, 4], [7], [3], [6], [5]] :: ·) ++
  out586.map ([[2], [0, 1], [4, 7], [3], [6], [5]] :: ·) ++
  out606.map ([[2], [0], [1, 4, 7], [3], [6], [5]] :: ·) ++
  out588.map ([[2], [0, 1], [4], [7], [3, 6], [5]] :: ·) ++
  out607.map ([[2], [0], [1, 4], [7], [3, 6], [5]] :: ·) ++
  out608.map ([[2], [0], [1], [4, 7], [3, 6], [5]] :: ·) ++ [])

theorem checked609 : fastSearch 5 12 [2, 0, 1, 4, 7, 3, 6, 5] = out609 := by
  rewrite [fastSearch_step, next609]
  have terminal : [2, 0, 1, 4, 7, 3, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 1, 4], [7], [3], [6], [5]] = [2, 4, 1, 0, 7, 3, 6, 5] := rfl
  have step1 : afterEvent [[2], [0, 1], [4, 7], [3], [6], [5]] = [2, 1, 0, 7, 4, 3, 6, 5] := rfl
  have step2 : afterEvent [[2], [0], [1, 4, 7], [3], [6], [5]] = [2, 0, 7, 4, 1, 3, 6, 5] := rfl
  have step3 : afterEvent [[2], [0, 1], [4], [7], [3, 6], [5]] = [2, 1, 0, 4, 7, 6, 3, 5] := rfl
  have step4 : afterEvent [[2], [0], [1, 4], [7], [3, 6], [5]] = [2, 0, 4, 1, 7, 6, 3, 5] := rfl
  have step5 : afterEvent [[2], [0], [1], [4, 7], [3, 6], [5]] = [2, 0, 1, 7, 4, 6, 3, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5]
  simp only [checked605, checked586, checked606, checked588, checked607, checked608, out609, List.append_assoc]

def out617 : List Schedule := [] ++ (out611.map ([[2], [0, 4, 7], [1], [3], [6], [5]] :: ·) ++
  out612.map ([[2], [0, 4], [7], [1, 3], [6], [5]] :: ·) ++
  out613.map ([[2], [0], [4, 7], [1, 3], [6], [5]] :: ·) ++
  out264.map ([[2], [0, 4], [7], [1], [3, 6], [5]] :: ·) ++
  out614.map ([[2], [0], [4, 7], [1], [3, 6], [5]] :: ·) ++
  out615.map ([[2], [0], [4], [7], [1, 3, 6], [5]] :: ·) ++
  out616.map ([[2], [0, 4, 7], [1, 3, 6], [5]] :: ·) ++ [])

theorem checked617 : fastSearch 5 11 [2, 0, 4, 7, 1, 3, 6, 5] = out617 := by
  rewrite [fastSearch_step, next617]
  have terminal : [2, 0, 4, 7, 1, 3, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 4, 7], [1], [3], [6], [5]] = [2, 7, 4, 0, 1, 3, 6, 5] := rfl
  have step1 : afterEvent [[2], [0, 4], [7], [1, 3], [6], [5]] = [2, 4, 0, 7, 3, 1, 6, 5] := rfl
  have step2 : afterEvent [[2], [0], [4, 7], [1, 3], [6], [5]] = [2, 0, 7, 4, 3, 1, 6, 5] := rfl
  have step3 : afterEvent [[2], [0, 4], [7], [1], [3, 6], [5]] = [2, 4, 0, 7, 1, 6, 3, 5] := rfl
  have step4 : afterEvent [[2], [0], [4, 7], [1], [3, 6], [5]] = [2, 0, 7, 4, 1, 6, 3, 5] := rfl
  have step5 : afterEvent [[2], [0], [4], [7], [1, 3, 6], [5]] = [2, 0, 4, 7, 6, 3, 1, 5] := rfl
  have step6 : afterEvent [[2], [0, 4, 7], [1, 3, 6], [5]] = [2, 7, 4, 0, 6, 3, 1, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked611, checked612, checked613, checked264, checked614, checked615, checked616, out617, List.append_assoc]

def out625 : List Schedule := [] ++ (out618.map ([[0, 4], [2, 7], [1], [3], [6], [5]] :: ·) ++
  out619.map ([[0, 4], [2], [7], [1, 3], [6], [5]] :: ·) ++
  out620.map ([[0], [4], [2, 7], [1, 3], [6], [5]] :: ·) ++
  out621.map ([[0, 4], [2], [7], [1], [3, 6], [5]] :: ·) ++
  out622.map ([[0], [4], [2, 7], [1], [3, 6], [5]] :: ·) ++
  out623.map ([[0], [4], [2], [7], [1, 3, 6], [5]] :: ·) ++
  out624.map ([[0, 4], [2, 7], [1, 3, 6], [5]] :: ·) ++ [])

theorem checked625 : fastSearch 5 11 [0, 4, 2, 7, 1, 3, 6, 5] = out625 := by
  rewrite [fastSearch_step, next625]
  have terminal : [0, 4, 2, 7, 1, 3, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 4], [2, 7], [1], [3], [6], [5]] = [4, 0, 7, 2, 1, 3, 6, 5] := rfl
  have step1 : afterEvent [[0, 4], [2], [7], [1, 3], [6], [5]] = [4, 0, 2, 7, 3, 1, 6, 5] := rfl
  have step2 : afterEvent [[0], [4], [2, 7], [1, 3], [6], [5]] = [0, 4, 7, 2, 3, 1, 6, 5] := rfl
  have step3 : afterEvent [[0, 4], [2], [7], [1], [3, 6], [5]] = [4, 0, 2, 7, 1, 6, 3, 5] := rfl
  have step4 : afterEvent [[0], [4], [2, 7], [1], [3, 6], [5]] = [0, 4, 7, 2, 1, 6, 3, 5] := rfl
  have step5 : afterEvent [[0], [4], [2], [7], [1, 3, 6], [5]] = [0, 4, 2, 7, 6, 3, 1, 5] := rfl
  have step6 : afterEvent [[0, 4], [2, 7], [1, 3, 6], [5]] = [4, 0, 7, 2, 6, 3, 1, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked618, checked619, checked620, checked621, checked622, checked623, checked624, out625, List.append_assoc]

def out637 : List Schedule := [] ++ (out627.map ([[0, 2, 4], [7], [1], [6], [3], [5]] :: ·) ++
  out614.map ([[0, 2], [4, 7], [1], [6], [3], [5]] :: ·) ++
  out628.map ([[0], [2, 4, 7], [1], [6], [3], [5]] :: ·) ++
  out629.map ([[0, 2], [4], [7], [1, 6], [3], [5]] :: ·) ++
  out630.map ([[0], [2, 4], [7], [1, 6], [3], [5]] :: ·) ++
  out631.map ([[0], [2], [4, 7], [1, 6], [3], [5]] :: ·) ++
  out632.map ([[0, 2, 4], [7], [1], [6], [3, 5]] :: ·) ++
  out633.map ([[0], [2, 4, 7], [1], [6], [3, 5]] :: ·) ++
  out634.map ([[0, 2, 4, 7], [1], [6], [3, 5]] :: ·) ++
  out635.map ([[0, 2], [4, 7], [1, 6], [3, 5]] :: ·) ++
  out636.map ([[0, 2, 4, 7], [1, 6], [3, 5]] :: ·) ++ [])

theorem checked637 : fastSearch 5 11 [0, 2, 4, 7, 1, 6, 3, 5] = out637 := by
  rewrite [fastSearch_step, next637]
  have terminal : [0, 2, 4, 7, 1, 6, 3, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 4], [7], [1], [6], [3], [5]] = [4, 2, 0, 7, 1, 6, 3, 5] := rfl
  have step1 : afterEvent [[0, 2], [4, 7], [1], [6], [3], [5]] = [2, 0, 7, 4, 1, 6, 3, 5] := rfl
  have step2 : afterEvent [[0], [2, 4, 7], [1], [6], [3], [5]] = [0, 7, 4, 2, 1, 6, 3, 5] := rfl
  have step3 : afterEvent [[0, 2], [4], [7], [1, 6], [3], [5]] = [2, 0, 4, 7, 6, 1, 3, 5] := rfl
  have step4 : afterEvent [[0], [2, 4], [7], [1, 6], [3], [5]] = [0, 4, 2, 7, 6, 1, 3, 5] := rfl
  have step5 : afterEvent [[0], [2], [4, 7], [1, 6], [3], [5]] = [0, 2, 7, 4, 6, 1, 3, 5] := rfl
  have step6 : afterEvent [[0, 2, 4], [7], [1], [6], [3, 5]] = [4, 2, 0, 7, 1, 6, 5, 3] := rfl
  have step7 : afterEvent [[0], [2, 4, 7], [1], [6], [3, 5]] = [0, 7, 4, 2, 1, 6, 5, 3] := rfl
  have step8 : afterEvent [[0, 2, 4, 7], [1], [6], [3, 5]] = [7, 4, 2, 0, 1, 6, 5, 3] := rfl
  have step9 : afterEvent [[0, 2], [4, 7], [1, 6], [3, 5]] = [2, 0, 7, 4, 6, 1, 5, 3] := rfl
  have step10 : afterEvent [[0, 2, 4, 7], [1, 6], [3, 5]] = [7, 4, 2, 0, 6, 1, 5, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked627, checked614, checked628, checked629, checked630, checked631, checked632, checked633, checked634, checked635, checked636, out637, List.append_assoc]

def out639 : List Schedule := [] ++ (out610.map ([[0, 2, 4], [1], [7], [3], [6], [5]] :: ·) ++
  out617.map ([[0, 2], [4], [1, 7], [3], [6], [5]] :: ·) ++
  out625.map ([[0], [2, 4], [1, 7], [3], [6], [5]] :: ·) ++
  out607.map ([[0, 2], [4], [1], [7], [3, 6], [5]] :: ·) ++
  out626.map ([[0], [2, 4], [1], [7], [3, 6], [5]] :: ·) ++
  out637.map ([[0], [2], [4], [1, 7], [3, 6], [5]] :: ·) ++
  out638.map ([[0, 2, 4], [1, 7], [3, 6], [5]] :: ·) ++ [])

theorem checked639 : fastSearch 5 12 [0, 2, 4, 1, 7, 3, 6, 5] = out639 := by
  rewrite [fastSearch_step, next639]
  have terminal : [0, 2, 4, 1, 7, 3, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 4], [1], [7], [3], [6], [5]] = [4, 2, 0, 1, 7, 3, 6, 5] := rfl
  have step1 : afterEvent [[0, 2], [4], [1, 7], [3], [6], [5]] = [2, 0, 4, 7, 1, 3, 6, 5] := rfl
  have step2 : afterEvent [[0], [2, 4], [1, 7], [3], [6], [5]] = [0, 4, 2, 7, 1, 3, 6, 5] := rfl
  have step3 : afterEvent [[0, 2], [4], [1], [7], [3, 6], [5]] = [2, 0, 4, 1, 7, 6, 3, 5] := rfl
  have step4 : afterEvent [[0], [2, 4], [1], [7], [3, 6], [5]] = [0, 4, 2, 1, 7, 6, 3, 5] := rfl
  have step5 : afterEvent [[0], [2], [4], [1, 7], [3, 6], [5]] = [0, 2, 4, 7, 1, 6, 3, 5] := rfl
  have step6 : afterEvent [[0, 2, 4], [1, 7], [3, 6], [5]] = [4, 2, 0, 7, 1, 6, 3, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked610, checked617, checked625, checked607, checked626, checked637, checked638, out639, List.append_assoc]

def out640 : List Schedule := [] ++ (out268.map ([[0, 2], [1, 4], [3], [7], [6], [5]] :: ·) ++
  out609.map ([[0, 2], [1], [4], [3, 7], [6], [5]] :: ·) ++
  out639.map ([[0], [2], [1, 4], [3, 7], [6], [5]] :: ·) ++ [])

theorem checked640 : fastSearch 5 13 [0, 2, 1, 4, 3, 7, 6, 5] = out640 := by
  rewrite [fastSearch_step, next640]
  have terminal : [0, 2, 1, 4, 3, 7, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2], [1, 4], [3], [7], [6], [5]] = [2, 0, 4, 1, 3, 7, 6, 5] := rfl
  have step1 : afterEvent [[0, 2], [1], [4], [3, 7], [6], [5]] = [2, 0, 1, 4, 7, 3, 6, 5] := rfl
  have step2 : afterEvent [[0], [2], [1, 4], [3, 7], [6], [5]] = [0, 2, 4, 1, 7, 3, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked268, checked609, checked639, out640, List.append_assoc]

def out644 : List Schedule := [] ++ (out641.map ([[2], [1, 4], [0, 7], [3], [6], [5]] :: ·) ++
  out642.map ([[2], [1, 4], [0], [7], [3, 6], [5]] :: ·) ++
  out643.map ([[2], [1], [4], [0, 7], [3, 6], [5]] :: ·) ++ [])

theorem checked644 : fastSearch 5 12 [2, 1, 4, 0, 7, 3, 6, 5] = out644 := by
  rewrite [fastSearch_step, next644]
  have terminal : [2, 1, 4, 0, 7, 3, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 4], [0, 7], [3], [6], [5]] = [2, 4, 1, 7, 0, 3, 6, 5] := rfl
  have step1 : afterEvent [[2], [1, 4], [0], [7], [3, 6], [5]] = [2, 4, 1, 0, 7, 6, 3, 5] := rfl
  have step2 : afterEvent [[2], [1], [4], [0, 7], [3, 6], [5]] = [2, 1, 4, 7, 0, 6, 3, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked641, checked642, checked643, out644, List.append_assoc]

def out645 : List Schedule := [] ++ (out644.map ([[2], [1], [0, 4], [3, 7], [6], [5]] :: ·) ++ [])

theorem checked645 : fastSearch 5 13 [2, 1, 0, 4, 3, 7, 6, 5] = out645 := by
  rewrite [fastSearch_step, next645]
  have terminal : [2, 1, 0, 4, 3, 7, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0, 4], [3, 7], [6], [5]] = [2, 1, 4, 0, 7, 3, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0]
  simp only [checked644, out645, List.append_assoc]

def out649 : List Schedule := [] ++ (out646.map ([[1], [0, 4], [3, 7], [2], [6], [5]] :: ·) ++
  out647.map ([[1], [0, 4], [3], [7], [2, 6], [5]] :: ·) ++
  out648.map ([[1], [0], [4], [3, 7], [2, 6], [5]] :: ·) ++ [])

theorem checked649 : fastSearch 5 12 [1, 0, 4, 3, 7, 2, 6, 5] = out649 := by
  rewrite [fastSearch_step, next649]
  have terminal : [1, 0, 4, 3, 7, 2, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 4], [3, 7], [2], [6], [5]] = [1, 4, 0, 7, 3, 2, 6, 5] := rfl
  have step1 : afterEvent [[1], [0, 4], [3], [7], [2, 6], [5]] = [1, 4, 0, 3, 7, 6, 2, 5] := rfl
  have step2 : afterEvent [[1], [0], [4], [3, 7], [2, 6], [5]] = [1, 0, 4, 7, 3, 6, 2, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked646, checked647, checked648, out649, List.append_assoc]

def out657 : List Schedule := [] ++ (out650.map ([[0, 4], [1, 3], [7], [2], [6], [5]] :: ·) ++
  out651.map ([[0, 4], [1], [3, 7], [2], [6], [5]] :: ·) ++
  out652.map ([[0], [4], [1, 3, 7], [2], [6], [5]] :: ·) ++
  out653.map ([[0, 4], [1], [3], [7], [2, 6], [5]] :: ·) ++
  out654.map ([[0], [4], [1, 3], [7], [2, 6], [5]] :: ·) ++
  out655.map ([[0], [4], [1], [3, 7], [2, 6], [5]] :: ·) ++
  out656.map ([[0, 4], [1, 3, 7], [2, 6], [5]] :: ·) ++ [])

theorem checked657 : fastSearch 5 12 [0, 4, 1, 3, 7, 2, 6, 5] = out657 := by
  rewrite [fastSearch_step, next657]
  have terminal : [0, 4, 1, 3, 7, 2, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 4], [1, 3], [7], [2], [6], [5]] = [4, 0, 3, 1, 7, 2, 6, 5] := rfl
  have step1 : afterEvent [[0, 4], [1], [3, 7], [2], [6], [5]] = [4, 0, 1, 7, 3, 2, 6, 5] := rfl
  have step2 : afterEvent [[0], [4], [1, 3, 7], [2], [6], [5]] = [0, 4, 7, 3, 1, 2, 6, 5] := rfl
  have step3 : afterEvent [[0, 4], [1], [3], [7], [2, 6], [5]] = [4, 0, 1, 3, 7, 6, 2, 5] := rfl
  have step4 : afterEvent [[0], [4], [1, 3], [7], [2, 6], [5]] = [0, 4, 3, 1, 7, 6, 2, 5] := rfl
  have step5 : afterEvent [[0], [4], [1], [3, 7], [2, 6], [5]] = [0, 4, 1, 7, 3, 6, 2, 5] := rfl
  have step6 : afterEvent [[0, 4], [1, 3, 7], [2, 6], [5]] = [4, 0, 7, 3, 1, 6, 2, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked650, checked651, checked652, checked653, checked654, checked655, checked656, out657, List.append_assoc]

def out658 : List Schedule := [] ++ (out290.map ([[0, 1, 4], [3], [2], [7], [6], [5]] :: ·) ++
  out649.map ([[0, 1], [4], [3], [2, 7], [6], [5]] :: ·) ++
  out657.map ([[0], [1, 4], [3], [2, 7], [6], [5]] :: ·) ++ [])

theorem checked658 : fastSearch 5 13 [0, 1, 4, 3, 2, 7, 6, 5] = out658 := by
  rewrite [fastSearch_step, next658]
  have terminal : [0, 1, 4, 3, 2, 7, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 4], [3], [2], [7], [6], [5]] = [4, 1, 0, 3, 2, 7, 6, 5] := rfl
  have step1 : afterEvent [[0, 1], [4], [3], [2, 7], [6], [5]] = [1, 0, 4, 3, 7, 2, 6, 5] := rfl
  have step2 : afterEvent [[0], [1, 4], [3], [2, 7], [6], [5]] = [0, 4, 1, 3, 7, 2, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked290, checked649, checked657, out658, List.append_assoc]

def out666 : List Schedule := [] ++ (out659.map ([[1, 4], [0, 3], [7], [2], [6], [5]] :: ·) ++
  out660.map ([[1, 4], [0], [3, 7], [2], [6], [5]] :: ·) ++
  out661.map ([[1], [4], [0, 3, 7], [2], [6], [5]] :: ·) ++
  out662.map ([[1, 4], [0], [3], [7], [2, 6], [5]] :: ·) ++
  out663.map ([[1], [4], [0, 3], [7], [2, 6], [5]] :: ·) ++
  out664.map ([[1], [4], [0], [3, 7], [2, 6], [5]] :: ·) ++
  out665.map ([[1, 4], [0, 3, 7], [2, 6], [5]] :: ·) ++ [])

theorem checked666 : fastSearch 5 12 [1, 4, 0, 3, 7, 2, 6, 5] = out666 := by
  rewrite [fastSearch_step, next666]
  have terminal : [1, 4, 0, 3, 7, 2, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 4], [0, 3], [7], [2], [6], [5]] = [4, 1, 3, 0, 7, 2, 6, 5] := rfl
  have step1 : afterEvent [[1, 4], [0], [3, 7], [2], [6], [5]] = [4, 1, 0, 7, 3, 2, 6, 5] := rfl
  have step2 : afterEvent [[1], [4], [0, 3, 7], [2], [6], [5]] = [1, 4, 7, 3, 0, 2, 6, 5] := rfl
  have step3 : afterEvent [[1, 4], [0], [3], [7], [2, 6], [5]] = [4, 1, 0, 3, 7, 6, 2, 5] := rfl
  have step4 : afterEvent [[1], [4], [0, 3], [7], [2, 6], [5]] = [1, 4, 3, 0, 7, 6, 2, 5] := rfl
  have step5 : afterEvent [[1], [4], [0], [3, 7], [2, 6], [5]] = [1, 4, 0, 7, 3, 6, 2, 5] := rfl
  have step6 : afterEvent [[1, 4], [0, 3, 7], [2, 6], [5]] = [4, 1, 7, 3, 0, 6, 2, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked659, checked660, checked661, checked662, checked663, checked664, checked665, out666, List.append_assoc]

def out667 : List Schedule := [] ++ (out666.map ([[1], [0, 4], [3], [2, 7], [6], [5]] :: ·) ++ [])

theorem checked667 : fastSearch 5 13 [1, 0, 4, 3, 2, 7, 6, 5] = out667 := by
  rewrite [fastSearch_step, next667]
  have terminal : [1, 0, 4, 3, 2, 7, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 4], [3], [2, 7], [6], [5]] = [1, 4, 0, 3, 7, 2, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0]
  simp only [checked666, out667, List.append_assoc]

def out684 : List Schedule := [] ++ (out14.map ([[0, 1, 2], [3], [4], [5], [6], [7]] :: ·) ++
  out100.map ([[0, 1], [2, 3], [4], [5], [6], [7]] :: ·) ++
  out133.map ([[0], [1, 2, 3], [4], [5], [6], [7]] :: ·) ++
  out187.map ([[0, 1], [2], [3, 4], [5], [6], [7]] :: ·) ++
  out272.map ([[0], [1, 2], [3, 4], [5], [6], [7]] :: ·) ++
  out294.map ([[0], [1], [2, 3, 4], [5], [6], [7]] :: ·) ++
  out295.map ([[0, 1, 2, 3, 4], [5], [6], [7]] :: ·) ++
  out304.map ([[0, 1, 2], [3], [4, 5], [6], [7]] :: ·) ++
  out312.map ([[0], [1, 2, 3], [4, 5], [6], [7]] :: ·) ++
  out313.map ([[0, 1, 2, 3], [4, 5], [6], [7]] :: ·) ++
  out314.map ([[0, 1, 2], [3, 4, 5], [6], [7]] :: ·) ++
  out315.map ([[0, 1], [2, 3, 4, 5], [6], [7]] :: ·) ++
  out316.map ([[0], [1, 2, 3, 4, 5], [6], [7]] :: ·) ++
  out317.map ([[0, 1, 2, 3, 4, 5], [6], [7]] :: ·) ++
  out326.map ([[0, 1, 2], [3], [4], [5, 6], [7]] :: ·) ++
  out337.map ([[0], [1, 2, 3], [4], [5, 6], [7]] :: ·) ++
  out338.map ([[0, 1, 2, 3], [4], [5, 6], [7]] :: ·) ++
  out352.map ([[0], [1], [2, 3, 4], [5, 6], [7]] :: ·) ++
  out353.map ([[0], [1, 2, 3, 4], [5, 6], [7]] :: ·) ++
  out354.map ([[0, 1, 2, 3, 4], [5, 6], [7]] :: ·) ++
  out392.map ([[0], [1], [2], [3], [4, 5, 6], [7]] :: ·) ++
  out393.map ([[0, 1, 2], [3], [4, 5, 6], [7]] :: ·) ++
  out397.map ([[0, 1], [2, 3], [4, 5, 6], [7]] :: ·) ++
  out398.map ([[0], [1, 2, 3], [4, 5, 6], [7]] :: ·) ++
  out399.map ([[0, 1, 2, 3], [4, 5, 6], [7]] :: ·) ++
  out400.map ([[0, 1], [2], [3, 4, 5, 6], [7]] :: ·) ++
  out401.map ([[0], [1, 2], [3, 4, 5, 6], [7]] :: ·) ++
  out402.map ([[0, 1, 2], [3, 4, 5, 6], [7]] :: ·) ++
  out403.map ([[0], [1], [2, 3, 4, 5, 6], [7]] :: ·) ++
  out404.map ([[0, 1], [2, 3, 4, 5, 6], [7]] :: ·) ++
  out405.map ([[0], [1, 2, 3, 4, 5, 6], [7]] :: ·) ++
  out406.map ([[0, 1, 2, 3, 4, 5, 6], [7]] :: ·) ++
  out428.map ([[0, 1], [2], [3], [4], [5], [6, 7]] :: ·) ++
  out472.map ([[0], [1, 2], [3], [4], [5], [6, 7]] :: ·) ++
  out501.map ([[0], [1], [2, 3], [4], [5], [6, 7]] :: ·) ++
  out533.map ([[0], [1], [2], [3, 4], [5], [6, 7]] :: ·) ++
  out534.map ([[0, 1, 2], [3, 4], [5], [6, 7]] :: ·) ++
  out535.map ([[0, 1], [2, 3, 4], [5], [6, 7]] :: ·) ++
  out547.map ([[0, 1], [2, 3], [4, 5], [6, 7]] :: ·) ++
  out548.map ([[0, 1, 2, 3], [4, 5], [6, 7]] :: ·) ++
  out549.map ([[0, 1], [2], [3, 4, 5], [6, 7]] :: ·) ++
  out550.map ([[0], [1, 2], [3, 4, 5], [6, 7]] :: ·) ++
  out551.map ([[0, 1, 2], [3, 4, 5], [6, 7]] :: ·) ++
  out552.map ([[0], [1], [2, 3, 4, 5], [6, 7]] :: ·) ++
  out553.map ([[0, 1], [2, 3, 4, 5], [6, 7]] :: ·) ++
  out554.map ([[0], [1, 2, 3, 4, 5], [6, 7]] :: ·) ++
  out555.map ([[0, 1, 2, 3, 4, 5], [6, 7]] :: ·) ++
  out561.map ([[0, 1, 2], [3], [4], [5, 6, 7]] :: ·) ++
  out578.map ([[0, 1], [2, 3], [4], [5, 6, 7]] :: ·) ++
  out581.map ([[0], [1, 2, 3], [4], [5, 6, 7]] :: ·) ++
  out582.map ([[0, 1, 2, 3], [4], [5, 6, 7]] :: ·) ++
  out604.map ([[0, 1], [2], [3, 4], [5, 6, 7]] :: ·) ++
  out640.map ([[0], [1, 2], [3, 4], [5, 6, 7]] :: ·) ++
  out645.map ([[0, 1, 2], [3, 4], [5, 6, 7]] :: ·) ++
  out658.map ([[0], [1], [2, 3, 4], [5, 6, 7]] :: ·) ++
  out667.map ([[0, 1], [2, 3, 4], [5, 6, 7]] :: ·) ++
  out668.map ([[0], [1, 2, 3, 4], [5, 6, 7]] :: ·) ++
  out669.map ([[0, 1, 2, 3, 4], [5, 6, 7]] :: ·) ++
  out670.map ([[0, 1], [2], [3], [4, 5, 6, 7]] :: ·) ++
  out671.map ([[0], [1, 2], [3], [4, 5, 6, 7]] :: ·) ++
  out672.map ([[0, 1, 2], [3], [4, 5, 6, 7]] :: ·) ++
  out673.map ([[0], [1], [2, 3], [4, 5, 6, 7]] :: ·) ++
  out674.map ([[0, 1], [2, 3], [4, 5, 6, 7]] :: ·) ++
  out675.map ([[0], [1, 2, 3], [4, 5, 6, 7]] :: ·) ++
  out676.map ([[0, 1, 2, 3], [4, 5, 6, 7]] :: ·) ++
  out677.map ([[0], [1], [2], [3, 4, 5, 6, 7]] :: ·) ++
  out678.map ([[0, 1], [2], [3, 4, 5, 6, 7]] :: ·) ++
  out679.map ([[0], [1, 2], [3, 4, 5, 6, 7]] :: ·) ++
  out680.map ([[0, 1, 2], [3, 4, 5, 6, 7]] :: ·) ++
  out681.map ([[0], [1], [2, 3, 4, 5, 6, 7]] :: ·) ++
  out682.map ([[0, 1], [2, 3, 4, 5, 6, 7]] :: ·) ++
  out683.map ([[0], [1, 2, 3, 4, 5, 6, 7]] :: ·) ++ [])

theorem checked684 : fastSearch 5 14 (List.range 8) = out684 := by
  rewrite [fastSearch_step, next684]
  have terminal : (List.range 8) ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 2], [3], [4], [5], [6], [7]] = [2, 1, 0, 3, 4, 5, 6, 7] := rfl
  have step1 : afterEvent [[0, 1], [2, 3], [4], [5], [6], [7]] = [1, 0, 3, 2, 4, 5, 6, 7] := rfl
  have step2 : afterEvent [[0], [1, 2, 3], [4], [5], [6], [7]] = [0, 3, 2, 1, 4, 5, 6, 7] := rfl
  have step3 : afterEvent [[0, 1], [2], [3, 4], [5], [6], [7]] = [1, 0, 2, 4, 3, 5, 6, 7] := rfl
  have step4 : afterEvent [[0], [1, 2], [3, 4], [5], [6], [7]] = [0, 2, 1, 4, 3, 5, 6, 7] := rfl
  have step5 : afterEvent [[0], [1], [2, 3, 4], [5], [6], [7]] = [0, 1, 4, 3, 2, 5, 6, 7] := rfl
  have step6 : afterEvent [[0, 1, 2, 3, 4], [5], [6], [7]] = [4, 3, 2, 1, 0, 5, 6, 7] := rfl
  have step7 : afterEvent [[0, 1, 2], [3], [4, 5], [6], [7]] = [2, 1, 0, 3, 5, 4, 6, 7] := rfl
  have step8 : afterEvent [[0], [1, 2, 3], [4, 5], [6], [7]] = [0, 3, 2, 1, 5, 4, 6, 7] := rfl
  have step9 : afterEvent [[0, 1, 2, 3], [4, 5], [6], [7]] = [3, 2, 1, 0, 5, 4, 6, 7] := rfl
  have step10 : afterEvent [[0, 1, 2], [3, 4, 5], [6], [7]] = [2, 1, 0, 5, 4, 3, 6, 7] := rfl
  have step11 : afterEvent [[0, 1], [2, 3, 4, 5], [6], [7]] = [1, 0, 5, 4, 3, 2, 6, 7] := rfl
  have step12 : afterEvent [[0], [1, 2, 3, 4, 5], [6], [7]] = [0, 5, 4, 3, 2, 1, 6, 7] := rfl
  have step13 : afterEvent [[0, 1, 2, 3, 4, 5], [6], [7]] = [5, 4, 3, 2, 1, 0, 6, 7] := rfl
  have step14 : afterEvent [[0, 1, 2], [3], [4], [5, 6], [7]] = [2, 1, 0, 3, 4, 6, 5, 7] := rfl
  have step15 : afterEvent [[0], [1, 2, 3], [4], [5, 6], [7]] = [0, 3, 2, 1, 4, 6, 5, 7] := rfl
  have step16 : afterEvent [[0, 1, 2, 3], [4], [5, 6], [7]] = [3, 2, 1, 0, 4, 6, 5, 7] := rfl
  have step17 : afterEvent [[0], [1], [2, 3, 4], [5, 6], [7]] = [0, 1, 4, 3, 2, 6, 5, 7] := rfl
  have step18 : afterEvent [[0], [1, 2, 3, 4], [5, 6], [7]] = [0, 4, 3, 2, 1, 6, 5, 7] := rfl
  have step19 : afterEvent [[0, 1, 2, 3, 4], [5, 6], [7]] = [4, 3, 2, 1, 0, 6, 5, 7] := rfl
  have step20 : afterEvent [[0], [1], [2], [3], [4, 5, 6], [7]] = [0, 1, 2, 3, 6, 5, 4, 7] := rfl
  have step21 : afterEvent [[0, 1, 2], [3], [4, 5, 6], [7]] = [2, 1, 0, 3, 6, 5, 4, 7] := rfl
  have step22 : afterEvent [[0, 1], [2, 3], [4, 5, 6], [7]] = [1, 0, 3, 2, 6, 5, 4, 7] := rfl
  have step23 : afterEvent [[0], [1, 2, 3], [4, 5, 6], [7]] = [0, 3, 2, 1, 6, 5, 4, 7] := rfl
  have step24 : afterEvent [[0, 1, 2, 3], [4, 5, 6], [7]] = [3, 2, 1, 0, 6, 5, 4, 7] := rfl
  have step25 : afterEvent [[0, 1], [2], [3, 4, 5, 6], [7]] = [1, 0, 2, 6, 5, 4, 3, 7] := rfl
  have step26 : afterEvent [[0], [1, 2], [3, 4, 5, 6], [7]] = [0, 2, 1, 6, 5, 4, 3, 7] := rfl
  have step27 : afterEvent [[0, 1, 2], [3, 4, 5, 6], [7]] = [2, 1, 0, 6, 5, 4, 3, 7] := rfl
  have step28 : afterEvent [[0], [1], [2, 3, 4, 5, 6], [7]] = [0, 1, 6, 5, 4, 3, 2, 7] := rfl
  have step29 : afterEvent [[0, 1], [2, 3, 4, 5, 6], [7]] = [1, 0, 6, 5, 4, 3, 2, 7] := rfl
  have step30 : afterEvent [[0], [1, 2, 3, 4, 5, 6], [7]] = [0, 6, 5, 4, 3, 2, 1, 7] := rfl
  have step31 : afterEvent [[0, 1, 2, 3, 4, 5, 6], [7]] = [6, 5, 4, 3, 2, 1, 0, 7] := rfl
  have step32 : afterEvent [[0, 1], [2], [3], [4], [5], [6, 7]] = [1, 0, 2, 3, 4, 5, 7, 6] := rfl
  have step33 : afterEvent [[0], [1, 2], [3], [4], [5], [6, 7]] = [0, 2, 1, 3, 4, 5, 7, 6] := rfl
  have step34 : afterEvent [[0], [1], [2, 3], [4], [5], [6, 7]] = [0, 1, 3, 2, 4, 5, 7, 6] := rfl
  have step35 : afterEvent [[0], [1], [2], [3, 4], [5], [6, 7]] = [0, 1, 2, 4, 3, 5, 7, 6] := rfl
  have step36 : afterEvent [[0, 1, 2], [3, 4], [5], [6, 7]] = [2, 1, 0, 4, 3, 5, 7, 6] := rfl
  have step37 : afterEvent [[0, 1], [2, 3, 4], [5], [6, 7]] = [1, 0, 4, 3, 2, 5, 7, 6] := rfl
  have step38 : afterEvent [[0, 1], [2, 3], [4, 5], [6, 7]] = [1, 0, 3, 2, 5, 4, 7, 6] := rfl
  have step39 : afterEvent [[0, 1, 2, 3], [4, 5], [6, 7]] = [3, 2, 1, 0, 5, 4, 7, 6] := rfl
  have step40 : afterEvent [[0, 1], [2], [3, 4, 5], [6, 7]] = [1, 0, 2, 5, 4, 3, 7, 6] := rfl
  have step41 : afterEvent [[0], [1, 2], [3, 4, 5], [6, 7]] = [0, 2, 1, 5, 4, 3, 7, 6] := rfl
  have step42 : afterEvent [[0, 1, 2], [3, 4, 5], [6, 7]] = [2, 1, 0, 5, 4, 3, 7, 6] := rfl
  have step43 : afterEvent [[0], [1], [2, 3, 4, 5], [6, 7]] = [0, 1, 5, 4, 3, 2, 7, 6] := rfl
  have step44 : afterEvent [[0, 1], [2, 3, 4, 5], [6, 7]] = [1, 0, 5, 4, 3, 2, 7, 6] := rfl
  have step45 : afterEvent [[0], [1, 2, 3, 4, 5], [6, 7]] = [0, 5, 4, 3, 2, 1, 7, 6] := rfl
  have step46 : afterEvent [[0, 1, 2, 3, 4, 5], [6, 7]] = [5, 4, 3, 2, 1, 0, 7, 6] := rfl
  have step47 : afterEvent [[0, 1, 2], [3], [4], [5, 6, 7]] = [2, 1, 0, 3, 4, 7, 6, 5] := rfl
  have step48 : afterEvent [[0, 1], [2, 3], [4], [5, 6, 7]] = [1, 0, 3, 2, 4, 7, 6, 5] := rfl
  have step49 : afterEvent [[0], [1, 2, 3], [4], [5, 6, 7]] = [0, 3, 2, 1, 4, 7, 6, 5] := rfl
  have step50 : afterEvent [[0, 1, 2, 3], [4], [5, 6, 7]] = [3, 2, 1, 0, 4, 7, 6, 5] := rfl
  have step51 : afterEvent [[0, 1], [2], [3, 4], [5, 6, 7]] = [1, 0, 2, 4, 3, 7, 6, 5] := rfl
  have step52 : afterEvent [[0], [1, 2], [3, 4], [5, 6, 7]] = [0, 2, 1, 4, 3, 7, 6, 5] := rfl
  have step53 : afterEvent [[0, 1, 2], [3, 4], [5, 6, 7]] = [2, 1, 0, 4, 3, 7, 6, 5] := rfl
  have step54 : afterEvent [[0], [1], [2, 3, 4], [5, 6, 7]] = [0, 1, 4, 3, 2, 7, 6, 5] := rfl
  have step55 : afterEvent [[0, 1], [2, 3, 4], [5, 6, 7]] = [1, 0, 4, 3, 2, 7, 6, 5] := rfl
  have step56 : afterEvent [[0], [1, 2, 3, 4], [5, 6, 7]] = [0, 4, 3, 2, 1, 7, 6, 5] := rfl
  have step57 : afterEvent [[0, 1, 2, 3, 4], [5, 6, 7]] = [4, 3, 2, 1, 0, 7, 6, 5] := rfl
  have step58 : afterEvent [[0, 1], [2], [3], [4, 5, 6, 7]] = [1, 0, 2, 3, 7, 6, 5, 4] := rfl
  have step59 : afterEvent [[0], [1, 2], [3], [4, 5, 6, 7]] = [0, 2, 1, 3, 7, 6, 5, 4] := rfl
  have step60 : afterEvent [[0, 1, 2], [3], [4, 5, 6, 7]] = [2, 1, 0, 3, 7, 6, 5, 4] := rfl
  have step61 : afterEvent [[0], [1], [2, 3], [4, 5, 6, 7]] = [0, 1, 3, 2, 7, 6, 5, 4] := rfl
  have step62 : afterEvent [[0, 1], [2, 3], [4, 5, 6, 7]] = [1, 0, 3, 2, 7, 6, 5, 4] := rfl
  have step63 : afterEvent [[0], [1, 2, 3], [4, 5, 6, 7]] = [0, 3, 2, 1, 7, 6, 5, 4] := rfl
  have step64 : afterEvent [[0, 1, 2, 3], [4, 5, 6, 7]] = [3, 2, 1, 0, 7, 6, 5, 4] := rfl
  have step65 : afterEvent [[0], [1], [2], [3, 4, 5, 6, 7]] = [0, 1, 2, 7, 6, 5, 4, 3] := rfl
  have step66 : afterEvent [[0, 1], [2], [3, 4, 5, 6, 7]] = [1, 0, 2, 7, 6, 5, 4, 3] := rfl
  have step67 : afterEvent [[0], [1, 2], [3, 4, 5, 6, 7]] = [0, 2, 1, 7, 6, 5, 4, 3] := rfl
  have step68 : afterEvent [[0, 1, 2], [3, 4, 5, 6, 7]] = [2, 1, 0, 7, 6, 5, 4, 3] := rfl
  have step69 : afterEvent [[0], [1], [2, 3, 4, 5, 6, 7]] = [0, 1, 7, 6, 5, 4, 3, 2] := rfl
  have step70 : afterEvent [[0, 1], [2, 3, 4, 5, 6, 7]] = [1, 0, 7, 6, 5, 4, 3, 2] := rfl
  have step71 : afterEvent [[0], [1, 2, 3, 4, 5, 6, 7]] = [0, 7, 6, 5, 4, 3, 2, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13, step14, step15, step16, step17, step18, step19, step20, step21, step22, step23, step24, step25, step26, step27, step28, step29, step30, step31, step32, step33, step34, step35, step36, step37, step38, step39, step40, step41, step42, step43, step44, step45, step46, step47, step48, step49, step50, step51, step52, step53, step54, step55, step56, step57, step58, step59, step60, step61, step62, step63, step64, step65, step66, step67, step68, step69, step70, step71]
  simp only [checked14, checked100, checked133, checked187, checked272, checked294, checked295, checked304, checked312, checked313, checked314, checked315, checked316, checked317, checked326, checked337, checked338, checked352, checked353, checked354, checked392, checked393, checked397, checked398, checked399, checked400, checked401, checked402, checked403, checked404, checked405, checked406, checked428, checked472, checked501, checked533, checked534, checked535, checked547, checked548, checked549, checked550, checked551, checked552, checked553, checked554, checked555, checked561, checked578, checked581, checked582, checked604, checked640, checked645, checked658, checked667, checked668, checked669, checked670, checked671, checked672, checked673, checked674, checked675, checked676, checked677, checked678, checked679, checked680, checked681, checked682, checked683, out684, List.append_assoc]

end MarkedDeterminantCoverage5
