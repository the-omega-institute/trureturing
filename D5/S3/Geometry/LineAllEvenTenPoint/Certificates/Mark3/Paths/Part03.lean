/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/Paths/Part03
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/Paths/Part03.checked459
   digest: Combine exact sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.Paths.Part02

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0

attribute [local irreducible] fastSearch

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out459 : List Schedule := [] ++ (out456.map ([[3], [2], [1], [0, 5], [4, 6], [7]] :: ·) ++
  out457.map ([[3], [2], [1], [0, 5], [4], [6, 7]] :: ·) ++
  out458.map ([[3], [2], [1], [0], [5], [4, 6, 7]] :: ·) ++ [])

theorem checked459 : fastSearch 3 13 [3, 2, 1, 0, 5, 4, 6, 7] = out459 := by
  rewrite [fastSearch_step, next459]
  have terminal : [3, 2, 1, 0, 5, 4, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [2], [1], [0, 5], [4, 6], [7]] = [3, 2, 1, 5, 0, 6, 4, 7] := rfl
  have step1 : afterEvent [[3], [2], [1], [0, 5], [4], [6, 7]] = [3, 2, 1, 5, 0, 4, 7, 6] := rfl
  have step2 : afterEvent [[3], [2], [1], [0], [5], [4, 6, 7]] = [3, 2, 1, 0, 5, 7, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked456, checked457, checked458, out459, List.append_assoc]

def out464 : List Schedule := [] ++ (out461.map ([[1], [0, 5], [4], [3], [2, 6], [7]] :: ·) ++
  out462.map ([[1], [0, 5], [4], [3], [2], [6, 7]] :: ·) ++
  out463.map ([[1], [0], [5], [4], [3], [2, 6, 7]] :: ·) ++ [])

theorem checked464 : fastSearch 3 13 [1, 0, 5, 4, 3, 2, 6, 7] = out464 := by
  rewrite [fastSearch_step, next464]
  have terminal : [1, 0, 5, 4, 3, 2, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 5], [4], [3], [2, 6], [7]] = [1, 5, 0, 4, 3, 6, 2, 7] := rfl
  have step1 : afterEvent [[1], [0, 5], [4], [3], [2], [6, 7]] = [1, 5, 0, 4, 3, 2, 7, 6] := rfl
  have step2 : afterEvent [[1], [0], [5], [4], [3], [2, 6, 7]] = [1, 0, 5, 4, 3, 7, 6, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked461, checked462, checked463, out464, List.append_assoc]

def out481 : List Schedule := [] ++ (out467.map ([[1, 2, 6], [3], [0], [4], [5], [7]] :: ·) ++
  out468.map ([[1, 2], [6], [3], [0, 4], [5], [7]] :: ·) ++
  out469.map ([[1], [2, 6], [3], [0, 4], [5], [7]] :: ·) ++
  out470.map ([[1, 2], [6], [3], [0], [4, 5], [7]] :: ·) ++
  out471.map ([[1], [2, 6], [3], [0], [4, 5], [7]] :: ·) ++
  out472.map ([[1], [2], [6], [3], [0, 4, 5], [7]] :: ·) ++
  out473.map ([[1, 2, 6], [3], [0, 4, 5], [7]] :: ·) ++
  out474.map ([[1, 2], [6], [3], [0], [4], [5, 7]] :: ·) ++
  out475.map ([[1], [2, 6], [3], [0], [4], [5, 7]] :: ·) ++
  out476.map ([[1], [2], [6], [3], [0, 4], [5, 7]] :: ·) ++
  out477.map ([[1, 2, 6], [3], [0, 4], [5, 7]] :: ·) ++
  out478.map ([[1], [2], [6], [3], [0], [4, 5, 7]] :: ·) ++
  out479.map ([[1, 2, 6], [3], [0], [4, 5, 7]] :: ·) ++
  out480.map ([[1, 2, 6], [3], [0, 4, 5, 7]] :: ·) ++ [])

theorem checked481 : fastSearch 3 11 [1, 2, 6, 3, 0, 4, 5, 7] = out481 := by
  rewrite [fastSearch_step, next481]
  have terminal : [1, 2, 6, 3, 0, 4, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2, 6], [3], [0], [4], [5], [7]] = [6, 2, 1, 3, 0, 4, 5, 7] := rfl
  have step1 : afterEvent [[1, 2], [6], [3], [0, 4], [5], [7]] = [2, 1, 6, 3, 4, 0, 5, 7] := rfl
  have step2 : afterEvent [[1], [2, 6], [3], [0, 4], [5], [7]] = [1, 6, 2, 3, 4, 0, 5, 7] := rfl
  have step3 : afterEvent [[1, 2], [6], [3], [0], [4, 5], [7]] = [2, 1, 6, 3, 0, 5, 4, 7] := rfl
  have step4 : afterEvent [[1], [2, 6], [3], [0], [4, 5], [7]] = [1, 6, 2, 3, 0, 5, 4, 7] := rfl
  have step5 : afterEvent [[1], [2], [6], [3], [0, 4, 5], [7]] = [1, 2, 6, 3, 5, 4, 0, 7] := rfl
  have step6 : afterEvent [[1, 2, 6], [3], [0, 4, 5], [7]] = [6, 2, 1, 3, 5, 4, 0, 7] := rfl
  have step7 : afterEvent [[1, 2], [6], [3], [0], [4], [5, 7]] = [2, 1, 6, 3, 0, 4, 7, 5] := rfl
  have step8 : afterEvent [[1], [2, 6], [3], [0], [4], [5, 7]] = [1, 6, 2, 3, 0, 4, 7, 5] := rfl
  have step9 : afterEvent [[1], [2], [6], [3], [0, 4], [5, 7]] = [1, 2, 6, 3, 4, 0, 7, 5] := rfl
  have step10 : afterEvent [[1, 2, 6], [3], [0, 4], [5, 7]] = [6, 2, 1, 3, 4, 0, 7, 5] := rfl
  have step11 : afterEvent [[1], [2], [6], [3], [0], [4, 5, 7]] = [1, 2, 6, 3, 0, 7, 5, 4] := rfl
  have step12 : afterEvent [[1, 2, 6], [3], [0], [4, 5, 7]] = [6, 2, 1, 3, 0, 7, 5, 4] := rfl
  have step13 : afterEvent [[1, 2, 6], [3], [0, 4, 5, 7]] = [6, 2, 1, 3, 7, 5, 4, 0] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]
  simp only [checked467, checked468, checked469, checked470, checked471, checked472, checked473, checked474, checked475, checked476, checked477, checked478, checked479, checked480, out481, List.append_assoc]

def out490 : List Schedule := [] ++ (out481.map ([[1], [2], [0, 3, 6], [4], [5], [7]] :: ·) ++
  out265.map ([[1, 2], [0], [3], [6], [4, 5], [7]] :: ·) ++
  out482.map ([[1, 2], [0, 3, 6], [4, 5], [7]] :: ·) ++
  out483.map ([[1, 2], [0], [3], [6], [4], [5, 7]] :: ·) ++
  out484.map ([[1, 2], [0, 3, 6], [4], [5, 7]] :: ·) ++
  out485.map ([[1], [2], [0], [3], [6], [4, 5, 7]] :: ·) ++
  out486.map ([[1], [2], [0, 3], [6], [4, 5, 7]] :: ·) ++
  out487.map ([[1], [2], [0], [3, 6], [4, 5, 7]] :: ·) ++
  out488.map ([[1], [2], [0, 3, 6], [4, 5, 7]] :: ·) ++
  out489.map ([[1, 2], [0, 3, 6], [4, 5, 7]] :: ·) ++ [])

theorem checked490 : fastSearch 3 12 [1, 2, 0, 3, 6, 4, 5, 7] = out490 := by
  rewrite [fastSearch_step, next490]
  have terminal : [1, 2, 0, 3, 6, 4, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [2], [0, 3, 6], [4], [5], [7]] = [1, 2, 6, 3, 0, 4, 5, 7] := rfl
  have step1 : afterEvent [[1, 2], [0], [3], [6], [4, 5], [7]] = [2, 1, 0, 3, 6, 5, 4, 7] := rfl
  have step2 : afterEvent [[1, 2], [0, 3, 6], [4, 5], [7]] = [2, 1, 6, 3, 0, 5, 4, 7] := rfl
  have step3 : afterEvent [[1, 2], [0], [3], [6], [4], [5, 7]] = [2, 1, 0, 3, 6, 4, 7, 5] := rfl
  have step4 : afterEvent [[1, 2], [0, 3, 6], [4], [5, 7]] = [2, 1, 6, 3, 0, 4, 7, 5] := rfl
  have step5 : afterEvent [[1], [2], [0], [3], [6], [4, 5, 7]] = [1, 2, 0, 3, 6, 7, 5, 4] := rfl
  have step6 : afterEvent [[1], [2], [0, 3], [6], [4, 5, 7]] = [1, 2, 3, 0, 6, 7, 5, 4] := rfl
  have step7 : afterEvent [[1], [2], [0], [3, 6], [4, 5, 7]] = [1, 2, 0, 6, 3, 7, 5, 4] := rfl
  have step8 : afterEvent [[1], [2], [0, 3, 6], [4, 5, 7]] = [1, 2, 6, 3, 0, 7, 5, 4] := rfl
  have step9 : afterEvent [[1, 2], [0, 3, 6], [4, 5, 7]] = [2, 1, 6, 3, 0, 7, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked481, checked265, checked482, checked483, checked484, checked485, checked486, checked487, checked488, checked489, out490, List.append_assoc]

def out499 : List Schedule := [] ++ (out492.map ([[1, 2, 4], [3], [0], [6], [7], [5]] :: ·) ++
  out493.map ([[1, 2], [4], [3], [0, 6], [7], [5]] :: ·) ++
  out494.map ([[1], [2, 4], [3], [0, 6], [7], [5]] :: ·) ++
  out495.map ([[1, 2], [4], [3], [0], [6, 7], [5]] :: ·) ++
  out496.map ([[1], [2, 4], [3], [0], [6, 7], [5]] :: ·) ++
  out497.map ([[1], [2], [4], [3], [0, 6, 7], [5]] :: ·) ++
  out498.map ([[1, 2, 4], [3], [0, 6, 7], [5]] :: ·) ++ [])

theorem checked499 : fastSearch 3 11 [1, 2, 4, 3, 0, 6, 7, 5] = out499 := by
  rewrite [fastSearch_step, next499]
  have terminal : [1, 2, 4, 3, 0, 6, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2, 4], [3], [0], [6], [7], [5]] = [4, 2, 1, 3, 0, 6, 7, 5] := rfl
  have step1 : afterEvent [[1, 2], [4], [3], [0, 6], [7], [5]] = [2, 1, 4, 3, 6, 0, 7, 5] := rfl
  have step2 : afterEvent [[1], [2, 4], [3], [0, 6], [7], [5]] = [1, 4, 2, 3, 6, 0, 7, 5] := rfl
  have step3 : afterEvent [[1, 2], [4], [3], [0], [6, 7], [5]] = [2, 1, 4, 3, 0, 7, 6, 5] := rfl
  have step4 : afterEvent [[1], [2, 4], [3], [0], [6, 7], [5]] = [1, 4, 2, 3, 0, 7, 6, 5] := rfl
  have step5 : afterEvent [[1], [2], [4], [3], [0, 6, 7], [5]] = [1, 2, 4, 3, 7, 6, 0, 5] := rfl
  have step6 : afterEvent [[1, 2, 4], [3], [0, 6, 7], [5]] = [4, 2, 1, 3, 7, 6, 0, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked492, checked493, checked494, checked495, checked496, checked497, checked498, out499, List.append_assoc]

def out507 : List Schedule := [] ++ (out499.map ([[1], [2], [0, 3, 4], [6], [7], [5]] :: ·) ++
  out483.map ([[1, 2], [0], [3], [4, 6], [7], [5]] :: ·) ++
  out500.map ([[1, 2], [0, 3, 4, 6], [7], [5]] :: ·) ++
  out501.map ([[1, 2], [0], [3], [4], [6, 7], [5]] :: ·) ++
  out5.map ([[1, 2], [0, 3, 4], [6, 7], [5]] :: ·) ++
  out502.map ([[1], [2], [0], [3], [4, 6, 7], [5]] :: ·) ++
  out503.map ([[1], [2], [0, 3], [4, 6, 7], [5]] :: ·) ++
  out504.map ([[1, 2], [0], [3, 4, 6, 7], [5]] :: ·) ++
  out505.map ([[1], [2], [0, 3, 4, 6, 7], [5]] :: ·) ++
  out506.map ([[1, 2], [0, 3, 4, 6, 7], [5]] :: ·) ++ [])

theorem checked507 : fastSearch 3 12 [1, 2, 0, 3, 4, 6, 7, 5] = out507 := by
  rewrite [fastSearch_step, next507]
  have terminal : [1, 2, 0, 3, 4, 6, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [2], [0, 3, 4], [6], [7], [5]] = [1, 2, 4, 3, 0, 6, 7, 5] := rfl
  have step1 : afterEvent [[1, 2], [0], [3], [4, 6], [7], [5]] = [2, 1, 0, 3, 6, 4, 7, 5] := rfl
  have step2 : afterEvent [[1, 2], [0, 3, 4, 6], [7], [5]] = [2, 1, 6, 4, 3, 0, 7, 5] := rfl
  have step3 : afterEvent [[1, 2], [0], [3], [4], [6, 7], [5]] = [2, 1, 0, 3, 4, 7, 6, 5] := rfl
  have step4 : afterEvent [[1, 2], [0, 3, 4], [6, 7], [5]] = [2, 1, 4, 3, 0, 7, 6, 5] := rfl
  have step5 : afterEvent [[1], [2], [0], [3], [4, 6, 7], [5]] = [1, 2, 0, 3, 7, 6, 4, 5] := rfl
  have step6 : afterEvent [[1], [2], [0, 3], [4, 6, 7], [5]] = [1, 2, 3, 0, 7, 6, 4, 5] := rfl
  have step7 : afterEvent [[1, 2], [0], [3, 4, 6, 7], [5]] = [2, 1, 0, 7, 6, 4, 3, 5] := rfl
  have step8 : afterEvent [[1], [2], [0, 3, 4, 6, 7], [5]] = [1, 2, 7, 6, 4, 3, 0, 5] := rfl
  have step9 : afterEvent [[1, 2], [0, 3, 4, 6, 7], [5]] = [2, 1, 7, 6, 4, 3, 0, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked499, checked483, checked500, checked501, checked5, checked502, checked503, checked504, checked505, checked506, out507, List.append_assoc]

def out514 : List Schedule := [] ++ (out510.map ([[1, 6], [0], [3], [2, 7], [4], [5]] :: ·) ++
  out511.map ([[1, 6], [0], [3], [2], [7], [4, 5]] :: ·) ++
  out512.map ([[1], [6], [0], [3], [2, 7], [4, 5]] :: ·) ++
  out513.map ([[1, 6], [0, 3], [2, 7], [4, 5]] :: ·) ++ [])

theorem checked514 : fastSearch 3 10 [1, 6, 0, 3, 2, 7, 4, 5] = out514 := by
  rewrite [fastSearch_step, next514]
  have terminal : [1, 6, 0, 3, 2, 7, 4, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 6], [0], [3], [2, 7], [4], [5]] = [6, 1, 0, 3, 7, 2, 4, 5] := rfl
  have step1 : afterEvent [[1, 6], [0], [3], [2], [7], [4, 5]] = [6, 1, 0, 3, 2, 7, 5, 4] := rfl
  have step2 : afterEvent [[1], [6], [0], [3], [2, 7], [4, 5]] = [1, 6, 0, 3, 7, 2, 5, 4] := rfl
  have step3 : afterEvent [[1, 6], [0, 3], [2, 7], [4, 5]] = [6, 1, 3, 0, 7, 2, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked510, checked511, checked512, checked513, out514, List.append_assoc]

def out516 : List Schedule := [] ++ (out509.map ([[1], [0, 6], [3], [2, 4], [7], [5]] :: ·) ++
  out514.map ([[1], [0, 6], [3], [2], [4, 7], [5]] :: ·) ++
  out515.map ([[1], [0], [6], [3], [2, 4, 7], [5]] :: ·) ++ [])

theorem checked516 : fastSearch 3 11 [1, 0, 6, 3, 2, 4, 7, 5] = out516 := by
  rewrite [fastSearch_step, next516]
  have terminal : [1, 0, 6, 3, 2, 4, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 6], [3], [2, 4], [7], [5]] = [1, 6, 0, 3, 4, 2, 7, 5] := rfl
  have step1 : afterEvent [[1], [0, 6], [3], [2], [4, 7], [5]] = [1, 6, 0, 3, 2, 7, 4, 5] := rfl
  have step2 : afterEvent [[1], [0], [6], [3], [2, 4, 7], [5]] = [1, 0, 6, 3, 7, 4, 2, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked509, checked514, checked515, out516, List.append_assoc]

def out524 : List Schedule := [] ++ (out517.map ([[1, 2, 6], [3], [0], [7], [4], [5]] :: ·) ++
  out518.map ([[1, 2], [6], [3], [0, 7], [4], [5]] :: ·) ++
  out519.map ([[1], [2, 6], [3], [0, 7], [4], [5]] :: ·) ++
  out520.map ([[1, 2], [6], [3], [0], [7], [4, 5]] :: ·) ++
  out521.map ([[1], [2, 6], [3], [0], [7], [4, 5]] :: ·) ++
  out522.map ([[1], [2], [6], [3], [0, 7], [4, 5]] :: ·) ++
  out523.map ([[1, 2, 6], [3], [0, 7], [4, 5]] :: ·) ++ [])

theorem checked524 : fastSearch 3 10 [1, 2, 6, 3, 0, 7, 4, 5] = out524 := by
  rewrite [fastSearch_step, next524]
  have terminal : [1, 2, 6, 3, 0, 7, 4, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2, 6], [3], [0], [7], [4], [5]] = [6, 2, 1, 3, 0, 7, 4, 5] := rfl
  have step1 : afterEvent [[1, 2], [6], [3], [0, 7], [4], [5]] = [2, 1, 6, 3, 7, 0, 4, 5] := rfl
  have step2 : afterEvent [[1], [2, 6], [3], [0, 7], [4], [5]] = [1, 6, 2, 3, 7, 0, 4, 5] := rfl
  have step3 : afterEvent [[1, 2], [6], [3], [0], [7], [4, 5]] = [2, 1, 6, 3, 0, 7, 5, 4] := rfl
  have step4 : afterEvent [[1], [2, 6], [3], [0], [7], [4, 5]] = [1, 6, 2, 3, 0, 7, 5, 4] := rfl
  have step5 : afterEvent [[1], [2], [6], [3], [0, 7], [4, 5]] = [1, 2, 6, 3, 7, 0, 5, 4] := rfl
  have step6 : afterEvent [[1, 2, 6], [3], [0, 7], [4, 5]] = [6, 2, 1, 3, 7, 0, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked517, checked518, checked519, checked520, checked521, checked522, checked523, out524, List.append_assoc]

def out532 : List Schedule := [] ++ (out524.map ([[1], [2], [0, 3, 6], [7], [4], [5]] :: ·) ++
  out525.map ([[1, 2], [0], [3], [6, 7], [4], [5]] :: ·) ++
  out526.map ([[1, 2], [0, 3, 6, 7], [4], [5]] :: ·) ++
  out270.map ([[1, 2], [0], [3], [6], [7], [4, 5]] :: ·) ++
  out271.map ([[1, 2], [0, 3, 6], [7], [4, 5]] :: ·) ++
  out527.map ([[1], [2], [0], [3], [6, 7], [4, 5]] :: ·) ++
  out528.map ([[1, 2], [0, 3], [6, 7], [4, 5]] :: ·) ++
  out529.map ([[1, 2], [0], [3, 6, 7], [4, 5]] :: ·) ++
  out530.map ([[1], [2], [0, 3, 6, 7], [4, 5]] :: ·) ++
  out531.map ([[1, 2], [0, 3, 6, 7], [4, 5]] :: ·) ++ [])

theorem checked532 : fastSearch 3 11 [1, 2, 0, 3, 6, 7, 4, 5] = out532 := by
  rewrite [fastSearch_step, next532]
  have terminal : [1, 2, 0, 3, 6, 7, 4, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [2], [0, 3, 6], [7], [4], [5]] = [1, 2, 6, 3, 0, 7, 4, 5] := rfl
  have step1 : afterEvent [[1, 2], [0], [3], [6, 7], [4], [5]] = [2, 1, 0, 3, 7, 6, 4, 5] := rfl
  have step2 : afterEvent [[1, 2], [0, 3, 6, 7], [4], [5]] = [2, 1, 7, 6, 3, 0, 4, 5] := rfl
  have step3 : afterEvent [[1, 2], [0], [3], [6], [7], [4, 5]] = [2, 1, 0, 3, 6, 7, 5, 4] := rfl
  have step4 : afterEvent [[1, 2], [0, 3, 6], [7], [4, 5]] = [2, 1, 6, 3, 0, 7, 5, 4] := rfl
  have step5 : afterEvent [[1], [2], [0], [3], [6, 7], [4, 5]] = [1, 2, 0, 3, 7, 6, 5, 4] := rfl
  have step6 : afterEvent [[1, 2], [0, 3], [6, 7], [4, 5]] = [2, 1, 3, 0, 7, 6, 5, 4] := rfl
  have step7 : afterEvent [[1, 2], [0], [3, 6, 7], [4, 5]] = [2, 1, 0, 7, 6, 3, 5, 4] := rfl
  have step8 : afterEvent [[1], [2], [0, 3, 6, 7], [4, 5]] = [1, 2, 7, 6, 3, 0, 5, 4] := rfl
  have step9 : afterEvent [[1, 2], [0, 3, 6, 7], [4, 5]] = [2, 1, 7, 6, 3, 0, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked524, checked525, checked526, checked270, checked271, checked527, checked528, checked529, checked530, checked531, out532, List.append_assoc]

def out534 : List Schedule := [] ++ (out516.map ([[1], [0], [2, 3, 6], [4], [7], [5]] :: ·) ++
  out532.map ([[1], [0, 2], [3], [6], [4, 7], [5]] :: ·) ++
  out533.map ([[1], [0, 2, 3, 6], [4, 7], [5]] :: ·) ++ [])

theorem checked534 : fastSearch 3 12 [1, 0, 2, 3, 6, 4, 7, 5] = out534 := by
  rewrite [fastSearch_step, next534]
  have terminal : [1, 0, 2, 3, 6, 4, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0], [2, 3, 6], [4], [7], [5]] = [1, 0, 6, 3, 2, 4, 7, 5] := rfl
  have step1 : afterEvent [[1], [0, 2], [3], [6], [4, 7], [5]] = [1, 2, 0, 3, 6, 7, 4, 5] := rfl
  have step2 : afterEvent [[1], [0, 2, 3, 6], [4, 7], [5]] = [1, 6, 3, 2, 0, 7, 4, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked516, checked532, checked533, out534, List.append_assoc]

def out539 : List Schedule := [] ++ (out535.map ([[1], [3], [2, 6], [0, 7], [4], [5]] :: ·) ++
  out536.map ([[1], [3], [2, 6], [0], [7], [4, 5]] :: ·) ++
  out537.map ([[1], [3], [2], [6], [0, 7], [4, 5]] :: ·) ++
  out538.map ([[1, 3], [2, 6], [0, 7], [4, 5]] :: ·) ++ [])

theorem checked539 : fastSearch 3 11 [1, 3, 2, 6, 0, 7, 4, 5] = out539 := by
  rewrite [fastSearch_step, next539]
  have terminal : [1, 3, 2, 6, 0, 7, 4, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [3], [2, 6], [0, 7], [4], [5]] = [1, 3, 6, 2, 7, 0, 4, 5] := rfl
  have step1 : afterEvent [[1], [3], [2, 6], [0], [7], [4, 5]] = [1, 3, 6, 2, 0, 7, 5, 4] := rfl
  have step2 : afterEvent [[1], [3], [2], [6], [0, 7], [4, 5]] = [1, 3, 2, 6, 7, 0, 5, 4] := rfl
  have step3 : afterEvent [[1, 3], [2, 6], [0, 7], [4, 5]] = [3, 1, 6, 2, 7, 0, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked535, checked536, checked537, checked538, out539, List.append_assoc]

def out540 : List Schedule := [] ++ (out539.map ([[1], [3], [2], [0, 6], [4, 7], [5]] :: ·) ++ [])

theorem checked540 : fastSearch 3 12 [1, 3, 2, 0, 6, 4, 7, 5] = out540 := by
  rewrite [fastSearch_step, next540]
  have terminal : [1, 3, 2, 0, 6, 4, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [3], [2], [0, 6], [4, 7], [5]] = [1, 3, 2, 6, 0, 7, 4, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0]
  simp only [checked539, out540, List.append_assoc]

def out544 : List Schedule := [] ++ (out131.map ([[1], [0], [2, 3, 4], [6], [5], [7]] :: ·) ++
  out490.map ([[1], [0, 2], [3], [4, 6], [5], [7]] :: ·) ++
  out491.map ([[1], [0, 2, 3, 4, 6], [5], [7]] :: ·) ++
  out507.map ([[1], [0, 2], [3], [4], [6], [5, 7]] :: ·) ++
  out508.map ([[1], [0, 2, 3, 4], [6], [5, 7]] :: ·) ++
  out534.map ([[1], [0], [2], [3], [4, 6], [5, 7]] :: ·) ++
  out540.map ([[1], [0, 2, 3], [4, 6], [5, 7]] :: ·) ++
  out541.map ([[1], [0, 2], [3, 4, 6], [5, 7]] :: ·) ++
  out542.map ([[1], [0], [2, 3, 4, 6], [5, 7]] :: ·) ++
  out543.map ([[1], [0, 2, 3, 4, 6], [5, 7]] :: ·) ++ [])

theorem checked544 : fastSearch 3 13 [1, 0, 2, 3, 4, 6, 5, 7] = out544 := by
  rewrite [fastSearch_step, next544]
  have terminal : [1, 0, 2, 3, 4, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0], [2, 3, 4], [6], [5], [7]] = [1, 0, 4, 3, 2, 6, 5, 7] := rfl
  have step1 : afterEvent [[1], [0, 2], [3], [4, 6], [5], [7]] = [1, 2, 0, 3, 6, 4, 5, 7] := rfl
  have step2 : afterEvent [[1], [0, 2, 3, 4, 6], [5], [7]] = [1, 6, 4, 3, 2, 0, 5, 7] := rfl
  have step3 : afterEvent [[1], [0, 2], [3], [4], [6], [5, 7]] = [1, 2, 0, 3, 4, 6, 7, 5] := rfl
  have step4 : afterEvent [[1], [0, 2, 3, 4], [6], [5, 7]] = [1, 4, 3, 2, 0, 6, 7, 5] := rfl
  have step5 : afterEvent [[1], [0], [2], [3], [4, 6], [5, 7]] = [1, 0, 2, 3, 6, 4, 7, 5] := rfl
  have step6 : afterEvent [[1], [0, 2, 3], [4, 6], [5, 7]] = [1, 3, 2, 0, 6, 4, 7, 5] := rfl
  have step7 : afterEvent [[1], [0, 2], [3, 4, 6], [5, 7]] = [1, 2, 0, 6, 4, 3, 7, 5] := rfl
  have step8 : afterEvent [[1], [0], [2, 3, 4, 6], [5, 7]] = [1, 0, 6, 4, 3, 2, 7, 5] := rfl
  have step9 : afterEvent [[1], [0, 2, 3, 4, 6], [5, 7]] = [1, 6, 4, 3, 2, 0, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked131, checked490, checked491, checked507, checked508, checked534, checked540, checked541, checked542, checked543, out544, List.append_assoc]

def out550 : List Schedule := [] ++ (out546.map ([[2], [0, 4], [3], [6], [1, 5], [7]] :: ·) ++
  out547.map ([[2], [0, 4], [3], [6], [1], [5, 7]] :: ·) ++
  out548.map ([[2], [0], [4], [3], [6], [1, 5, 7]] :: ·) ++
  out549.map ([[2], [0], [4], [3, 6], [1, 5, 7]] :: ·) ++ [])

theorem checked550 : fastSearch 3 11 [2, 0, 4, 3, 6, 1, 5, 7] = out550 := by
  rewrite [fastSearch_step, next550]
  have terminal : [2, 0, 4, 3, 6, 1, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 4], [3], [6], [1, 5], [7]] = [2, 4, 0, 3, 6, 5, 1, 7] := rfl
  have step1 : afterEvent [[2], [0, 4], [3], [6], [1], [5, 7]] = [2, 4, 0, 3, 6, 1, 7, 5] := rfl
  have step2 : afterEvent [[2], [0], [4], [3], [6], [1, 5, 7]] = [2, 0, 4, 3, 6, 7, 5, 1] := rfl
  have step3 : afterEvent [[2], [0], [4], [3, 6], [1, 5, 7]] = [2, 0, 4, 6, 3, 7, 5, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked546, checked547, checked548, checked549, out550, List.append_assoc]

def out561 : List Schedule := [] ++ (out551.map ([[0], [4], [2, 3, 6], [1], [5], [7]] :: ·) ++
  out552.map ([[0, 4], [2], [3], [6], [1, 5], [7]] :: ·) ++
  out553.map ([[0, 4], [2, 3, 6], [1, 5], [7]] :: ·) ++
  out554.map ([[0, 4], [2], [3], [6], [1], [5, 7]] :: ·) ++
  out555.map ([[0, 4], [2, 3, 6], [1], [5, 7]] :: ·) ++
  out556.map ([[0], [4], [2], [3], [6], [1, 5, 7]] :: ·) ++
  out557.map ([[0], [4], [2, 3], [6], [1, 5, 7]] :: ·) ++
  out558.map ([[0], [4], [2], [3, 6], [1, 5, 7]] :: ·) ++
  out559.map ([[0], [4], [2, 3, 6], [1, 5, 7]] :: ·) ++
  out560.map ([[0, 4], [2, 3, 6], [1, 5, 7]] :: ·) ++ [])

theorem checked561 : fastSearch 3 11 [0, 4, 2, 3, 6, 1, 5, 7] = out561 := by
  rewrite [fastSearch_step, next561]
  have terminal : [0, 4, 2, 3, 6, 1, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [4], [2, 3, 6], [1], [5], [7]] = [0, 4, 6, 3, 2, 1, 5, 7] := rfl
  have step1 : afterEvent [[0, 4], [2], [3], [6], [1, 5], [7]] = [4, 0, 2, 3, 6, 5, 1, 7] := rfl
  have step2 : afterEvent [[0, 4], [2, 3, 6], [1, 5], [7]] = [4, 0, 6, 3, 2, 5, 1, 7] := rfl
  have step3 : afterEvent [[0, 4], [2], [3], [6], [1], [5, 7]] = [4, 0, 2, 3, 6, 1, 7, 5] := rfl
  have step4 : afterEvent [[0, 4], [2, 3, 6], [1], [5, 7]] = [4, 0, 6, 3, 2, 1, 7, 5] := rfl
  have step5 : afterEvent [[0], [4], [2], [3], [6], [1, 5, 7]] = [0, 4, 2, 3, 6, 7, 5, 1] := rfl
  have step6 : afterEvent [[0], [4], [2, 3], [6], [1, 5, 7]] = [0, 4, 3, 2, 6, 7, 5, 1] := rfl
  have step7 : afterEvent [[0], [4], [2], [3, 6], [1, 5, 7]] = [0, 4, 2, 6, 3, 7, 5, 1] := rfl
  have step8 : afterEvent [[0], [4], [2, 3, 6], [1, 5, 7]] = [0, 4, 6, 3, 2, 7, 5, 1] := rfl
  have step9 : afterEvent [[0, 4], [2, 3, 6], [1, 5, 7]] = [4, 0, 6, 3, 2, 7, 5, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked551, checked552, checked553, checked554, checked555, checked556, checked557, checked558, checked559, checked560, out561, List.append_assoc]

def out564 : List Schedule := [] ++ (out547.map ([[2], [0, 4], [3], [1, 6], [7], [5]] :: ·) ++
  out562.map ([[2], [0, 4], [3], [1], [6, 7], [5]] :: ·) ++
  out563.map ([[2], [0], [4], [3], [1, 6, 7], [5]] :: ·) ++ [])

theorem checked564 : fastSearch 3 11 [2, 0, 4, 3, 1, 6, 7, 5] = out564 := by
  rewrite [fastSearch_step, next564]
  have terminal : [2, 0, 4, 3, 1, 6, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 4], [3], [1, 6], [7], [5]] = [2, 4, 0, 3, 6, 1, 7, 5] := rfl
  have step1 : afterEvent [[2], [0, 4], [3], [1], [6, 7], [5]] = [2, 4, 0, 3, 1, 7, 6, 5] := rfl
  have step2 : afterEvent [[2], [0], [4], [3], [1, 6, 7], [5]] = [2, 0, 4, 3, 7, 6, 1, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked547, checked562, checked563, out564, List.append_assoc]

def out568 : List Schedule := [] ++ (out554.map ([[0, 4], [2], [3], [1, 6], [7], [5]] :: ·) ++
  out565.map ([[0, 4], [2], [3], [1], [6, 7], [5]] :: ·) ++
  out566.map ([[0], [4], [2], [3], [1, 6, 7], [5]] :: ·) ++
  out567.map ([[0], [4], [2, 3], [1, 6, 7], [5]] :: ·) ++ [])

theorem checked568 : fastSearch 3 11 [0, 4, 2, 3, 1, 6, 7, 5] = out568 := by
  rewrite [fastSearch_step, next568]
  have terminal : [0, 4, 2, 3, 1, 6, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 4], [2], [3], [1, 6], [7], [5]] = [4, 0, 2, 3, 6, 1, 7, 5] := rfl
  have step1 : afterEvent [[0, 4], [2], [3], [1], [6, 7], [5]] = [4, 0, 2, 3, 1, 7, 6, 5] := rfl
  have step2 : afterEvent [[0], [4], [2], [3], [1, 6, 7], [5]] = [0, 4, 2, 3, 7, 6, 1, 5] := rfl
  have step3 : afterEvent [[0], [4], [2, 3], [1, 6, 7], [5]] = [0, 4, 3, 2, 7, 6, 1, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked554, checked565, checked566, checked567, out568, List.append_assoc]

def out573 : List Schedule := [] ++ (out569.map ([[0, 2, 4], [3], [6], [1], [7], [5]] :: ·) ++
  out570.map ([[0, 2, 4], [3, 6], [1], [7], [5]] :: ·) ++
  out571.map ([[0, 2], [4], [3], [6], [1, 7], [5]] :: ·) ++
  out572.map ([[0], [2, 4], [3], [6], [1, 7], [5]] :: ·) ++ [])

theorem checked573 : fastSearch 3 11 [0, 2, 4, 3, 6, 1, 7, 5] = out573 := by
  rewrite [fastSearch_step, next573]
  have terminal : [0, 2, 4, 3, 6, 1, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 4], [3], [6], [1], [7], [5]] = [4, 2, 0, 3, 6, 1, 7, 5] := rfl
  have step1 : afterEvent [[0, 2, 4], [3, 6], [1], [7], [5]] = [4, 2, 0, 6, 3, 1, 7, 5] := rfl
  have step2 : afterEvent [[0, 2], [4], [3], [6], [1, 7], [5]] = [2, 0, 4, 3, 6, 7, 1, 5] := rfl
  have step3 : afterEvent [[0], [2, 4], [3], [6], [1, 7], [5]] = [0, 4, 2, 3, 6, 7, 1, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked569, checked570, checked571, checked572, out573, List.append_assoc]

def out575 : List Schedule := [] ++ (out545.map ([[0, 2, 4], [3], [1], [6], [5], [7]] :: ·) ++
  out550.map ([[0, 2], [4], [3], [1, 6], [5], [7]] :: ·) ++
  out561.map ([[0], [2, 4], [3], [1, 6], [5], [7]] :: ·) ++
  out564.map ([[0, 2], [4], [3], [1], [6], [5, 7]] :: ·) ++
  out568.map ([[0], [2, 4], [3], [1], [6], [5, 7]] :: ·) ++
  out573.map ([[0], [2], [4], [3], [1, 6], [5, 7]] :: ·) ++
  out574.map ([[0, 2, 4], [3], [1, 6], [5, 7]] :: ·) ++ [])

theorem checked575 : fastSearch 3 12 [0, 2, 4, 3, 1, 6, 5, 7] = out575 := by
  rewrite [fastSearch_step, next575]
  have terminal : [0, 2, 4, 3, 1, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 4], [3], [1], [6], [5], [7]] = [4, 2, 0, 3, 1, 6, 5, 7] := rfl
  have step1 : afterEvent [[0, 2], [4], [3], [1, 6], [5], [7]] = [2, 0, 4, 3, 6, 1, 5, 7] := rfl
  have step2 : afterEvent [[0], [2, 4], [3], [1, 6], [5], [7]] = [0, 4, 2, 3, 6, 1, 5, 7] := rfl
  have step3 : afterEvent [[0, 2], [4], [3], [1], [6], [5, 7]] = [2, 0, 4, 3, 1, 6, 7, 5] := rfl
  have step4 : afterEvent [[0], [2, 4], [3], [1], [6], [5, 7]] = [0, 4, 2, 3, 1, 6, 7, 5] := rfl
  have step5 : afterEvent [[0], [2], [4], [3], [1, 6], [5, 7]] = [0, 2, 4, 3, 6, 1, 7, 5] := rfl
  have step6 : afterEvent [[0, 2, 4], [3], [1, 6], [5, 7]] = [4, 2, 0, 3, 6, 1, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked545, checked550, checked561, checked564, checked568, checked573, checked574, out575, List.append_assoc]

def out582 : List Schedule := [] ++ (out576.map ([[2], [0, 6], [3], [1, 4], [5], [7]] :: ·) ++
  out577.map ([[2], [0, 6], [3], [1], [4, 5], [7]] :: ·) ++
  out578.map ([[2], [0], [6], [3], [1, 4, 5], [7]] :: ·) ++
  out579.map ([[2], [0, 6], [3], [1], [4], [5, 7]] :: ·) ++
  out580.map ([[2], [0], [6], [3], [1, 4], [5, 7]] :: ·) ++
  out581.map ([[2], [0], [6], [3], [1], [4, 5, 7]] :: ·) ++ [])

theorem checked582 : fastSearch 3 11 [2, 0, 6, 3, 1, 4, 5, 7] = out582 := by
  rewrite [fastSearch_step, next582]
  have terminal : [2, 0, 6, 3, 1, 4, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 6], [3], [1, 4], [5], [7]] = [2, 6, 0, 3, 4, 1, 5, 7] := rfl
  have step1 : afterEvent [[2], [0, 6], [3], [1], [4, 5], [7]] = [2, 6, 0, 3, 1, 5, 4, 7] := rfl
  have step2 : afterEvent [[2], [0], [6], [3], [1, 4, 5], [7]] = [2, 0, 6, 3, 5, 4, 1, 7] := rfl
  have step3 : afterEvent [[2], [0, 6], [3], [1], [4], [5, 7]] = [2, 6, 0, 3, 1, 4, 7, 5] := rfl
  have step4 : afterEvent [[2], [0], [6], [3], [1, 4], [5, 7]] = [2, 0, 6, 3, 4, 1, 7, 5] := rfl
  have step5 : afterEvent [[2], [0], [6], [3], [1], [4, 5, 7]] = [2, 0, 6, 3, 1, 7, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5]
  simp only [checked576, checked577, checked578, checked579, checked580, checked581, out582, List.append_assoc]

def out591 : List Schedule := [] ++ (out582.map ([[2], [0], [1, 3, 6], [4], [5], [7]] :: ·) ++
  out265.map ([[2], [0, 1], [3], [6], [4, 5], [7]] :: ·) ++
  out583.map ([[2], [0, 1, 3, 6], [4, 5], [7]] :: ·) ++
  out483.map ([[2], [0, 1], [3], [6], [4], [5, 7]] :: ·) ++
  out584.map ([[2], [0, 1, 3, 6], [4], [5, 7]] :: ·) ++
  out585.map ([[2], [0], [1], [3], [6], [4, 5, 7]] :: ·) ++
  out586.map ([[2], [0], [1, 3], [6], [4, 5, 7]] :: ·) ++
  out587.map ([[2], [0, 1, 3], [6], [4, 5, 7]] :: ·) ++
  out588.map ([[2], [0], [1], [3, 6], [4, 5, 7]] :: ·) ++
  out589.map ([[2], [0], [1, 3, 6], [4, 5, 7]] :: ·) ++
  out590.map ([[2], [0, 1, 3, 6], [4, 5, 7]] :: ·) ++ [])

theorem checked591 : fastSearch 3 12 [2, 0, 1, 3, 6, 4, 5, 7] = out591 := by
  rewrite [fastSearch_step, next591]
  have terminal : [2, 0, 1, 3, 6, 4, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0], [1, 3, 6], [4], [5], [7]] = [2, 0, 6, 3, 1, 4, 5, 7] := rfl
  have step1 : afterEvent [[2], [0, 1], [3], [6], [4, 5], [7]] = [2, 1, 0, 3, 6, 5, 4, 7] := rfl
  have step2 : afterEvent [[2], [0, 1, 3, 6], [4, 5], [7]] = [2, 6, 3, 1, 0, 5, 4, 7] := rfl
  have step3 : afterEvent [[2], [0, 1], [3], [6], [4], [5, 7]] = [2, 1, 0, 3, 6, 4, 7, 5] := rfl
  have step4 : afterEvent [[2], [0, 1, 3, 6], [4], [5, 7]] = [2, 6, 3, 1, 0, 4, 7, 5] := rfl
  have step5 : afterEvent [[2], [0], [1], [3], [6], [4, 5, 7]] = [2, 0, 1, 3, 6, 7, 5, 4] := rfl
  have step6 : afterEvent [[2], [0], [1, 3], [6], [4, 5, 7]] = [2, 0, 3, 1, 6, 7, 5, 4] := rfl
  have step7 : afterEvent [[2], [0, 1, 3], [6], [4, 5, 7]] = [2, 3, 1, 0, 6, 7, 5, 4] := rfl
  have step8 : afterEvent [[2], [0], [1], [3, 6], [4, 5, 7]] = [2, 0, 1, 6, 3, 7, 5, 4] := rfl
  have step9 : afterEvent [[2], [0], [1, 3, 6], [4, 5, 7]] = [2, 0, 6, 3, 1, 7, 5, 4] := rfl
  have step10 : afterEvent [[2], [0, 1, 3, 6], [4, 5, 7]] = [2, 6, 3, 1, 0, 7, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked582, checked265, checked583, checked483, checked584, checked585, checked586, checked587, checked588, checked589, checked590, out591, List.append_assoc]

def out600 : List Schedule := [] ++ (out564.map ([[2], [0], [1, 3, 4], [6], [7], [5]] :: ·) ++
  out483.map ([[2], [0, 1], [3], [4, 6], [7], [5]] :: ·) ++
  out593.map ([[2], [0, 1, 3, 4, 6], [7], [5]] :: ·) ++
  out501.map ([[2], [0, 1], [3], [4], [6, 7], [5]] :: ·) ++
  out594.map ([[2], [0, 1, 3, 4], [6, 7], [5]] :: ·) ++
  out595.map ([[2], [0], [1], [3], [4, 6, 7], [5]] :: ·) ++
  out596.map ([[2], [0], [1, 3], [4, 6, 7], [5]] :: ·) ++
  out597.map ([[2], [0, 1, 3], [4, 6, 7], [5]] :: ·) ++
  out504.map ([[2], [0, 1], [3, 4, 6, 7], [5]] :: ·) ++
  out598.map ([[2], [0], [1, 3, 4, 6, 7], [5]] :: ·) ++
  out599.map ([[2], [0, 1, 3, 4, 6, 7], [5]] :: ·) ++ [])

theorem checked600 : fastSearch 3 12 [2, 0, 1, 3, 4, 6, 7, 5] = out600 := by
  rewrite [fastSearch_step, next600]
  have terminal : [2, 0, 1, 3, 4, 6, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0], [1, 3, 4], [6], [7], [5]] = [2, 0, 4, 3, 1, 6, 7, 5] := rfl
  have step1 : afterEvent [[2], [0, 1], [3], [4, 6], [7], [5]] = [2, 1, 0, 3, 6, 4, 7, 5] := rfl
  have step2 : afterEvent [[2], [0, 1, 3, 4, 6], [7], [5]] = [2, 6, 4, 3, 1, 0, 7, 5] := rfl
  have step3 : afterEvent [[2], [0, 1], [3], [4], [6, 7], [5]] = [2, 1, 0, 3, 4, 7, 6, 5] := rfl
  have step4 : afterEvent [[2], [0, 1, 3, 4], [6, 7], [5]] = [2, 4, 3, 1, 0, 7, 6, 5] := rfl
  have step5 : afterEvent [[2], [0], [1], [3], [4, 6, 7], [5]] = [2, 0, 1, 3, 7, 6, 4, 5] := rfl
  have step6 : afterEvent [[2], [0], [1, 3], [4, 6, 7], [5]] = [2, 0, 3, 1, 7, 6, 4, 5] := rfl
  have step7 : afterEvent [[2], [0, 1, 3], [4, 6, 7], [5]] = [2, 3, 1, 0, 7, 6, 4, 5] := rfl
  have step8 : afterEvent [[2], [0, 1], [3, 4, 6, 7], [5]] = [2, 1, 0, 7, 6, 4, 3, 5] := rfl
  have step9 : afterEvent [[2], [0], [1, 3, 4, 6, 7], [5]] = [2, 0, 7, 6, 4, 3, 1, 5] := rfl
  have step10 : afterEvent [[2], [0, 1, 3, 4, 6, 7], [5]] = [2, 7, 6, 4, 3, 1, 0, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked564, checked483, checked593, checked501, checked594, checked595, checked596, checked597, checked504, checked598, checked599, out600, List.append_assoc]

def out604 : List Schedule := [] ++ (out601.map ([[2], [0, 4], [3], [1, 6], [7], [5]] :: ·) ++
  out602.map ([[2], [0, 4], [3], [1], [6, 7], [5]] :: ·) ++
  out603.map ([[2], [0], [4], [3], [1, 6, 7], [5]] :: ·) ++ [])

theorem checked604 : fastSearch 3 12 [2, 0, 4, 3, 1, 6, 7, 5] = out604 := by
  rewrite [fastSearch_step, next604]
  have terminal : [2, 0, 4, 3, 1, 6, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 4], [3], [1, 6], [7], [5]] = [2, 4, 0, 3, 6, 1, 7, 5] := rfl
  have step1 : afterEvent [[2], [0, 4], [3], [1], [6, 7], [5]] = [2, 4, 0, 3, 1, 7, 6, 5] := rfl
  have step2 : afterEvent [[2], [0], [4], [3], [1, 6, 7], [5]] = [2, 0, 4, 3, 7, 6, 1, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked601, checked602, checked603, out604, List.append_assoc]

def out617 : List Schedule := [] ++ (out607.map ([[2], [6], [0, 3, 7], [1], [4], [5]] :: ·) ++
  out608.map ([[2, 6], [0], [3], [7], [1, 4], [5]] :: ·) ++
  out609.map ([[2, 6], [0, 3, 7], [1, 4], [5]] :: ·) ++
  out610.map ([[2, 6], [0], [3], [7], [1], [4, 5]] :: ·) ++
  out611.map ([[2, 6], [0, 3, 7], [1], [4, 5]] :: ·) ++
  out612.map ([[2], [6], [0], [3], [7], [1, 4, 5]] :: ·) ++
  out613.map ([[2], [6], [0, 3], [7], [1, 4, 5]] :: ·) ++
  out614.map ([[2], [6], [0], [3, 7], [1, 4, 5]] :: ·) ++
  out615.map ([[2], [6], [0, 3, 7], [1, 4, 5]] :: ·) ++
  out616.map ([[2, 6], [0, 3, 7], [1, 4, 5]] :: ·) ++ [])

theorem checked617 : fastSearch 3 9 [2, 6, 0, 3, 7, 1, 4, 5] = out617 := by
  rewrite [fastSearch_step, next617]
  have terminal : [2, 6, 0, 3, 7, 1, 4, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [6], [0, 3, 7], [1], [4], [5]] = [2, 6, 7, 3, 0, 1, 4, 5] := rfl
  have step1 : afterEvent [[2, 6], [0], [3], [7], [1, 4], [5]] = [6, 2, 0, 3, 7, 4, 1, 5] := rfl
  have step2 : afterEvent [[2, 6], [0, 3, 7], [1, 4], [5]] = [6, 2, 7, 3, 0, 4, 1, 5] := rfl
  have step3 : afterEvent [[2, 6], [0], [3], [7], [1], [4, 5]] = [6, 2, 0, 3, 7, 1, 5, 4] := rfl
  have step4 : afterEvent [[2, 6], [0, 3, 7], [1], [4, 5]] = [6, 2, 7, 3, 0, 1, 5, 4] := rfl
  have step5 : afterEvent [[2], [6], [0], [3], [7], [1, 4, 5]] = [2, 6, 0, 3, 7, 5, 4, 1] := rfl
  have step6 : afterEvent [[2], [6], [0, 3], [7], [1, 4, 5]] = [2, 6, 3, 0, 7, 5, 4, 1] := rfl
  have step7 : afterEvent [[2], [6], [0], [3, 7], [1, 4, 5]] = [2, 6, 0, 7, 3, 5, 4, 1] := rfl
  have step8 : afterEvent [[2], [6], [0, 3, 7], [1, 4, 5]] = [2, 6, 7, 3, 0, 5, 4, 1] := rfl
  have step9 : afterEvent [[2, 6], [0, 3, 7], [1, 4, 5]] = [6, 2, 7, 3, 0, 5, 4, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked607, checked608, checked609, checked610, checked611, checked612, checked613, checked614, checked615, checked616, out617, List.append_assoc]

def out620 : List Schedule := [] ++ (out617.map ([[2], [0, 6], [3], [1, 7], [4], [5]] :: ·) ++
  out618.map ([[2], [0, 6], [3], [1], [7], [4, 5]] :: ·) ++
  out619.map ([[2], [0], [6], [3], [1, 7], [4, 5]] :: ·) ++ [])

theorem checked620 : fastSearch 3 10 [2, 0, 6, 3, 1, 7, 4, 5] = out620 := by
  rewrite [fastSearch_step, next620]
  have terminal : [2, 0, 6, 3, 1, 7, 4, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 6], [3], [1, 7], [4], [5]] = [2, 6, 0, 3, 7, 1, 4, 5] := rfl
  have step1 : afterEvent [[2], [0, 6], [3], [1], [7], [4, 5]] = [2, 6, 0, 3, 1, 7, 5, 4] := rfl
  have step2 : afterEvent [[2], [0], [6], [3], [1, 7], [4, 5]] = [2, 0, 6, 3, 7, 1, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked617, checked618, checked619, out620, List.append_assoc]

def out625 : List Schedule := [] ++ (out621.map ([[0, 6], [2], [3], [1, 7], [4], [5]] :: ·) ++
  out622.map ([[0, 6], [2], [3], [1], [7], [4, 5]] :: ·) ++
  out623.map ([[0], [6], [2], [3], [1, 7], [4, 5]] :: ·) ++
  out624.map ([[0, 6], [2, 3], [1, 7], [4, 5]] :: ·) ++ [])

theorem checked625 : fastSearch 3 10 [0, 6, 2, 3, 1, 7, 4, 5] = out625 := by
  rewrite [fastSearch_step, next625]
  have terminal : [0, 6, 2, 3, 1, 7, 4, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 6], [2], [3], [1, 7], [4], [5]] = [6, 0, 2, 3, 7, 1, 4, 5] := rfl
  have step1 : afterEvent [[0, 6], [2], [3], [1], [7], [4, 5]] = [6, 0, 2, 3, 1, 7, 5, 4] := rfl
  have step2 : afterEvent [[0], [6], [2], [3], [1, 7], [4, 5]] = [0, 6, 2, 3, 7, 1, 5, 4] := rfl
  have step3 : afterEvent [[0, 6], [2, 3], [1, 7], [4, 5]] = [6, 0, 3, 2, 7, 1, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked621, checked622, checked623, checked624, out625, List.append_assoc]

def out628 : List Schedule := [] ++ (out605.map ([[0, 2, 6], [3], [1], [4], [7], [5]] :: ·) ++
  out580.map ([[0, 2], [6], [3], [1, 4], [7], [5]] :: ·) ++
  out606.map ([[0], [2, 6], [3], [1, 4], [7], [5]] :: ·) ++
  out620.map ([[0, 2], [6], [3], [1], [4, 7], [5]] :: ·) ++
  out625.map ([[0], [2, 6], [3], [1], [4, 7], [5]] :: ·) ++
  out626.map ([[0], [2], [6], [3], [1, 4, 7], [5]] :: ·) ++
  out627.map ([[0, 2, 6], [3], [1, 4, 7], [5]] :: ·) ++ [])

theorem checked628 : fastSearch 3 11 [0, 2, 6, 3, 1, 4, 7, 5] = out628 := by
  rewrite [fastSearch_step, next628]
  have terminal : [0, 2, 6, 3, 1, 4, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 6], [3], [1], [4], [7], [5]] = [6, 2, 0, 3, 1, 4, 7, 5] := rfl
  have step1 : afterEvent [[0, 2], [6], [3], [1, 4], [7], [5]] = [2, 0, 6, 3, 4, 1, 7, 5] := rfl
  have step2 : afterEvent [[0], [2, 6], [3], [1, 4], [7], [5]] = [0, 6, 2, 3, 4, 1, 7, 5] := rfl
  have step3 : afterEvent [[0, 2], [6], [3], [1], [4, 7], [5]] = [2, 0, 6, 3, 1, 7, 4, 5] := rfl
  have step4 : afterEvent [[0], [2, 6], [3], [1], [4, 7], [5]] = [0, 6, 2, 3, 1, 7, 4, 5] := rfl
  have step5 : afterEvent [[0], [2], [6], [3], [1, 4, 7], [5]] = [0, 2, 6, 3, 7, 4, 1, 5] := rfl
  have step6 : afterEvent [[0, 2, 6], [3], [1, 4, 7], [5]] = [6, 2, 0, 3, 7, 4, 1, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked605, checked580, checked606, checked620, checked625, checked626, checked627, out628, List.append_assoc]

def out635 : List Schedule := [] ++ (out620.map ([[2], [0], [1, 3, 6], [7], [4], [5]] :: ·) ++
  out525.map ([[2], [0, 1], [3], [6, 7], [4], [5]] :: ·) ++
  out629.map ([[2], [0, 1, 3, 6, 7], [4], [5]] :: ·) ++
  out270.map ([[2], [0, 1], [3], [6], [7], [4, 5]] :: ·) ++
  out630.map ([[2], [0, 1, 3, 6], [7], [4, 5]] :: ·) ++
  out631.map ([[2], [0], [1], [3], [6, 7], [4, 5]] :: ·) ++
  out632.map ([[2], [0, 1, 3], [6, 7], [4, 5]] :: ·) ++
  out529.map ([[2], [0, 1], [3, 6, 7], [4, 5]] :: ·) ++
  out633.map ([[2], [0], [1, 3, 6, 7], [4, 5]] :: ·) ++
  out634.map ([[2], [0, 1, 3, 6, 7], [4, 5]] :: ·) ++ [])

theorem checked635 : fastSearch 3 11 [2, 0, 1, 3, 6, 7, 4, 5] = out635 := by
  rewrite [fastSearch_step, next635]
  have terminal : [2, 0, 1, 3, 6, 7, 4, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0], [1, 3, 6], [7], [4], [5]] = [2, 0, 6, 3, 1, 7, 4, 5] := rfl
  have step1 : afterEvent [[2], [0, 1], [3], [6, 7], [4], [5]] = [2, 1, 0, 3, 7, 6, 4, 5] := rfl
  have step2 : afterEvent [[2], [0, 1, 3, 6, 7], [4], [5]] = [2, 7, 6, 3, 1, 0, 4, 5] := rfl
  have step3 : afterEvent [[2], [0, 1], [3], [6], [7], [4, 5]] = [2, 1, 0, 3, 6, 7, 5, 4] := rfl
  have step4 : afterEvent [[2], [0, 1, 3, 6], [7], [4, 5]] = [2, 6, 3, 1, 0, 7, 5, 4] := rfl
  have step5 : afterEvent [[2], [0], [1], [3], [6, 7], [4, 5]] = [2, 0, 1, 3, 7, 6, 5, 4] := rfl
  have step6 : afterEvent [[2], [0, 1, 3], [6, 7], [4, 5]] = [2, 3, 1, 0, 7, 6, 5, 4] := rfl
  have step7 : afterEvent [[2], [0, 1], [3, 6, 7], [4, 5]] = [2, 1, 0, 7, 6, 3, 5, 4] := rfl
  have step8 : afterEvent [[2], [0], [1, 3, 6, 7], [4, 5]] = [2, 0, 7, 6, 3, 1, 5, 4] := rfl
  have step9 : afterEvent [[2], [0, 1, 3, 6, 7], [4, 5]] = [2, 7, 6, 3, 1, 0, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked620, checked525, checked629, checked270, checked630, checked631, checked632, checked529, checked633, checked634, out635, List.append_assoc]

def out646 : List Schedule := [] ++ (out636.map ([[2], [6], [0, 3, 7], [1], [4], [5]] :: ·) ++
  out637.map ([[2, 6], [0], [3], [7], [1, 4], [5]] :: ·) ++
  out638.map ([[2, 6], [0, 3, 7], [1, 4], [5]] :: ·) ++
  out639.map ([[2, 6], [0], [3], [7], [1], [4, 5]] :: ·) ++
  out640.map ([[2, 6], [0, 3, 7], [1], [4, 5]] :: ·) ++
  out641.map ([[2], [6], [0], [3], [7], [1, 4, 5]] :: ·) ++
  out642.map ([[2], [6], [0, 3], [7], [1, 4, 5]] :: ·) ++
  out643.map ([[2], [6], [0], [3, 7], [1, 4, 5]] :: ·) ++
  out644.map ([[2], [6], [0, 3, 7], [1, 4, 5]] :: ·) ++
  out645.map ([[2, 6], [0, 3, 7], [1, 4, 5]] :: ·) ++ [])

theorem checked646 : fastSearch 3 10 [2, 6, 0, 3, 7, 1, 4, 5] = out646 := by
  rewrite [fastSearch_step, next646]
  have terminal : [2, 6, 0, 3, 7, 1, 4, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [6], [0, 3, 7], [1], [4], [5]] = [2, 6, 7, 3, 0, 1, 4, 5] := rfl
  have step1 : afterEvent [[2, 6], [0], [3], [7], [1, 4], [5]] = [6, 2, 0, 3, 7, 4, 1, 5] := rfl
  have step2 : afterEvent [[2, 6], [0, 3, 7], [1, 4], [5]] = [6, 2, 7, 3, 0, 4, 1, 5] := rfl
  have step3 : afterEvent [[2, 6], [0], [3], [7], [1], [4, 5]] = [6, 2, 0, 3, 7, 1, 5, 4] := rfl
  have step4 : afterEvent [[2, 6], [0, 3, 7], [1], [4, 5]] = [6, 2, 7, 3, 0, 1, 5, 4] := rfl
  have step5 : afterEvent [[2], [6], [0], [3], [7], [1, 4, 5]] = [2, 6, 0, 3, 7, 5, 4, 1] := rfl
  have step6 : afterEvent [[2], [6], [0, 3], [7], [1, 4, 5]] = [2, 6, 3, 0, 7, 5, 4, 1] := rfl
  have step7 : afterEvent [[2], [6], [0], [3, 7], [1, 4, 5]] = [2, 6, 0, 7, 3, 5, 4, 1] := rfl
  have step8 : afterEvent [[2], [6], [0, 3, 7], [1, 4, 5]] = [2, 6, 7, 3, 0, 5, 4, 1] := rfl
  have step9 : afterEvent [[2, 6], [0, 3, 7], [1, 4, 5]] = [6, 2, 7, 3, 0, 5, 4, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked636, checked637, checked638, checked639, checked640, checked641, checked642, checked643, checked644, checked645, out646, List.append_assoc]

def out649 : List Schedule := [] ++ (out646.map ([[2], [0, 6], [3], [1, 7], [4], [5]] :: ·) ++
  out647.map ([[2], [0, 6], [3], [1], [7], [4, 5]] :: ·) ++
  out648.map ([[2], [0], [6], [3], [1, 7], [4, 5]] :: ·) ++ [])

theorem checked649 : fastSearch 3 11 [2, 0, 6, 3, 1, 7, 4, 5] = out649 := by
  rewrite [fastSearch_step, next649]
  have terminal : [2, 0, 6, 3, 1, 7, 4, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 6], [3], [1, 7], [4], [5]] = [2, 6, 0, 3, 7, 1, 4, 5] := rfl
  have step1 : afterEvent [[2], [0, 6], [3], [1], [7], [4, 5]] = [2, 6, 0, 3, 1, 7, 5, 4] := rfl
  have step2 : afterEvent [[2], [0], [6], [3], [1, 7], [4, 5]] = [2, 0, 6, 3, 7, 1, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked646, checked647, checked648, out649, List.append_assoc]

def out650 : List Schedule := [] ++ (out628.map ([[0], [2], [1, 3, 6], [4], [7], [5]] :: ·) ++
  out635.map ([[0, 2], [1], [3], [6], [4, 7], [5]] :: ·) ++
  out649.map ([[0, 2], [1, 3, 6], [4, 7], [5]] :: ·) ++ [])

theorem checked650 : fastSearch 3 12 [0, 2, 1, 3, 6, 4, 7, 5] = out650 := by
  rewrite [fastSearch_step, next650]
  have terminal : [0, 2, 1, 3, 6, 4, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [2], [1, 3, 6], [4], [7], [5]] = [0, 2, 6, 3, 1, 4, 7, 5] := rfl
  have step1 : afterEvent [[0, 2], [1], [3], [6], [4, 7], [5]] = [2, 0, 1, 3, 6, 7, 4, 5] := rfl
  have step2 : afterEvent [[0, 2], [1, 3, 6], [4, 7], [5]] = [2, 0, 6, 3, 1, 7, 4, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked628, checked635, checked649, out650, List.append_assoc]

def out654 : List Schedule := [] ++ (out651.map ([[2], [0, 3, 6], [1], [7], [4], [5]] :: ·) ++
  out652.map ([[2], [0], [3], [6], [1, 7], [4, 5]] :: ·) ++
  out653.map ([[2], [0, 3, 6], [1, 7], [4, 5]] :: ·) ++ [])

theorem checked654 : fastSearch 3 11 [2, 0, 3, 6, 1, 7, 4, 5] = out654 := by
  rewrite [fastSearch_step, next654]
  have terminal : [2, 0, 3, 6, 1, 7, 4, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 3, 6], [1], [7], [4], [5]] = [2, 6, 3, 0, 1, 7, 4, 5] := rfl
  have step1 : afterEvent [[2], [0], [3], [6], [1, 7], [4, 5]] = [2, 0, 3, 6, 7, 1, 5, 4] := rfl
  have step2 : afterEvent [[2], [0, 3, 6], [1, 7], [4, 5]] = [2, 6, 3, 0, 7, 1, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked651, checked652, checked653, out654, List.append_assoc]

def out655 : List Schedule := [] ++ (out654.map ([[2], [0], [3], [1, 6], [4, 7], [5]] :: ·) ++ [])

theorem checked655 : fastSearch 3 12 [2, 0, 3, 1, 6, 4, 7, 5] = out655 := by
  rewrite [fastSearch_step, next655]
  have terminal : [2, 0, 3, 1, 6, 4, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0], [3], [1, 6], [4, 7], [5]] = [2, 0, 3, 6, 1, 7, 4, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0]
  simp only [checked654, out655, List.append_assoc]

def out659 : List Schedule := [] ++ (out575.map ([[0], [2], [1, 3, 4], [6], [5], [7]] :: ·) ++
  out591.map ([[0, 2], [1], [3], [4, 6], [5], [7]] :: ·) ++
  out592.map ([[0, 2], [1, 3, 4, 6], [5], [7]] :: ·) ++
  out600.map ([[0, 2], [1], [3], [4], [6], [5, 7]] :: ·) ++
  out604.map ([[0, 2], [1, 3, 4], [6], [5, 7]] :: ·) ++
  out650.map ([[0], [2], [1], [3], [4, 6], [5, 7]] :: ·) ++
  out655.map ([[0, 2], [1, 3], [4, 6], [5, 7]] :: ·) ++
  out656.map ([[0, 2], [1], [3, 4, 6], [5, 7]] :: ·) ++
  out657.map ([[0], [2], [1, 3, 4, 6], [5, 7]] :: ·) ++
  out658.map ([[0, 2], [1, 3, 4, 6], [5, 7]] :: ·) ++ [])

theorem checked659 : fastSearch 3 13 [0, 2, 1, 3, 4, 6, 5, 7] = out659 := by
  rewrite [fastSearch_step, next659]
  have terminal : [0, 2, 1, 3, 4, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [2], [1, 3, 4], [6], [5], [7]] = [0, 2, 4, 3, 1, 6, 5, 7] := rfl
  have step1 : afterEvent [[0, 2], [1], [3], [4, 6], [5], [7]] = [2, 0, 1, 3, 6, 4, 5, 7] := rfl
  have step2 : afterEvent [[0, 2], [1, 3, 4, 6], [5], [7]] = [2, 0, 6, 4, 3, 1, 5, 7] := rfl
  have step3 : afterEvent [[0, 2], [1], [3], [4], [6], [5, 7]] = [2, 0, 1, 3, 4, 6, 7, 5] := rfl
  have step4 : afterEvent [[0, 2], [1, 3, 4], [6], [5, 7]] = [2, 0, 4, 3, 1, 6, 7, 5] := rfl
  have step5 : afterEvent [[0], [2], [1], [3], [4, 6], [5, 7]] = [0, 2, 1, 3, 6, 4, 7, 5] := rfl
  have step6 : afterEvent [[0, 2], [1, 3], [4, 6], [5, 7]] = [2, 0, 3, 1, 6, 4, 7, 5] := rfl
  have step7 : afterEvent [[0, 2], [1], [3, 4, 6], [5, 7]] = [2, 0, 1, 6, 4, 3, 7, 5] := rfl
  have step8 : afterEvent [[0], [2], [1, 3, 4, 6], [5, 7]] = [0, 2, 6, 4, 3, 1, 7, 5] := rfl
  have step9 : afterEvent [[0, 2], [1, 3, 4, 6], [5, 7]] = [2, 0, 6, 4, 3, 1, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked575, checked591, checked592, checked600, checked604, checked650, checked655, checked656, checked657, checked658, out659, List.append_assoc]

def out663 : List Schedule := [] ++ (out660.map ([[3], [2], [1], [0, 4, 6], [5], [7]] :: ·) ++
  out661.map ([[3], [2], [1], [0, 4], [6], [5, 7]] :: ·) ++
  out662.map ([[3], [2], [1], [0], [4, 6], [5, 7]] :: ·) ++ [])

theorem checked663 : fastSearch 3 13 [3, 2, 1, 0, 4, 6, 5, 7] = out663 := by
  rewrite [fastSearch_step, next663]
  have terminal : [3, 2, 1, 0, 4, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [2], [1], [0, 4, 6], [5], [7]] = [3, 2, 1, 6, 4, 0, 5, 7] := rfl
  have step1 : afterEvent [[3], [2], [1], [0, 4], [6], [5, 7]] = [3, 2, 1, 4, 0, 6, 7, 5] := rfl
  have step2 : afterEvent [[3], [2], [1], [0], [4, 6], [5, 7]] = [3, 2, 1, 0, 6, 4, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked660, checked661, checked662, out663, List.append_assoc]

def out675 : List Schedule := [] ++ (out664.map ([[1, 4, 6], [3], [0], [2], [5], [7]] :: ·) ++
  out665.map ([[1, 4], [6], [3], [0, 2], [5], [7]] :: ·) ++
  out666.map ([[1], [4, 6], [3], [0, 2], [5], [7]] :: ·) ++
  out109.map ([[1, 4], [6], [3], [0], [2, 5], [7]] :: ·) ++
  out667.map ([[1], [4, 6], [3], [0], [2, 5], [7]] :: ·) ++
  out668.map ([[1], [4], [6], [3], [0, 2, 5], [7]] :: ·) ++
  out669.map ([[1, 4, 6], [3], [0, 2, 5], [7]] :: ·) ++
  out111.map ([[1, 4], [6], [3], [0], [2], [5, 7]] :: ·) ++
  out670.map ([[1], [4, 6], [3], [0], [2], [5, 7]] :: ·) ++
  out671.map ([[1], [4], [6], [3], [0, 2], [5, 7]] :: ·) ++
  out672.map ([[1, 4, 6], [3], [0, 2], [5, 7]] :: ·) ++
  out115.map ([[1], [4], [6], [3], [0], [2, 5, 7]] :: ·) ++
  out673.map ([[1, 4, 6], [3], [0], [2, 5, 7]] :: ·) ++
  out674.map ([[1, 4, 6], [3], [0, 2, 5, 7]] :: ·) ++ [])

theorem checked675 : fastSearch 3 11 [1, 4, 6, 3, 0, 2, 5, 7] = out675 := by
  rewrite [fastSearch_step, next675]
  have terminal : [1, 4, 6, 3, 0, 2, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 4, 6], [3], [0], [2], [5], [7]] = [6, 4, 1, 3, 0, 2, 5, 7] := rfl
  have step1 : afterEvent [[1, 4], [6], [3], [0, 2], [5], [7]] = [4, 1, 6, 3, 2, 0, 5, 7] := rfl
  have step2 : afterEvent [[1], [4, 6], [3], [0, 2], [5], [7]] = [1, 6, 4, 3, 2, 0, 5, 7] := rfl
  have step3 : afterEvent [[1, 4], [6], [3], [0], [2, 5], [7]] = [4, 1, 6, 3, 0, 5, 2, 7] := rfl
  have step4 : afterEvent [[1], [4, 6], [3], [0], [2, 5], [7]] = [1, 6, 4, 3, 0, 5, 2, 7] := rfl
  have step5 : afterEvent [[1], [4], [6], [3], [0, 2, 5], [7]] = [1, 4, 6, 3, 5, 2, 0, 7] := rfl
  have step6 : afterEvent [[1, 4, 6], [3], [0, 2, 5], [7]] = [6, 4, 1, 3, 5, 2, 0, 7] := rfl
  have step7 : afterEvent [[1, 4], [6], [3], [0], [2], [5, 7]] = [4, 1, 6, 3, 0, 2, 7, 5] := rfl
  have step8 : afterEvent [[1], [4, 6], [3], [0], [2], [5, 7]] = [1, 6, 4, 3, 0, 2, 7, 5] := rfl
  have step9 : afterEvent [[1], [4], [6], [3], [0, 2], [5, 7]] = [1, 4, 6, 3, 2, 0, 7, 5] := rfl
  have step10 : afterEvent [[1, 4, 6], [3], [0, 2], [5, 7]] = [6, 4, 1, 3, 2, 0, 7, 5] := rfl
  have step11 : afterEvent [[1], [4], [6], [3], [0], [2, 5, 7]] = [1, 4, 6, 3, 0, 7, 5, 2] := rfl
  have step12 : afterEvent [[1, 4, 6], [3], [0], [2, 5, 7]] = [6, 4, 1, 3, 0, 7, 5, 2] := rfl
  have step13 : afterEvent [[1, 4, 6], [3], [0, 2, 5, 7]] = [6, 4, 1, 3, 7, 5, 2, 0] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]
  simp only [checked664, checked665, checked666, checked109, checked667, checked668, checked669, checked111, checked670, checked671, checked672, checked115, checked673, checked674, out675, List.append_assoc]

def out684 : List Schedule := [] ++ (out675.map ([[1], [4], [0, 3, 6], [2], [5], [7]] :: ·) ++
  out162.map ([[1, 4], [0], [3], [6], [2, 5], [7]] :: ·) ++
  out676.map ([[1, 4], [0, 3, 6], [2, 5], [7]] :: ·) ++
  out677.map ([[1, 4], [0], [3], [6], [2], [5, 7]] :: ·) ++
  out678.map ([[1, 4], [0, 3, 6], [2], [5, 7]] :: ·) ++
  out679.map ([[1], [4], [0], [3], [6], [2, 5, 7]] :: ·) ++
  out680.map ([[1], [4], [0, 3], [6], [2, 5, 7]] :: ·) ++
  out681.map ([[1], [4], [0], [3, 6], [2, 5, 7]] :: ·) ++
  out682.map ([[1], [4], [0, 3, 6], [2, 5, 7]] :: ·) ++
  out683.map ([[1, 4], [0, 3, 6], [2, 5, 7]] :: ·) ++ [])

theorem checked684 : fastSearch 3 12 [1, 4, 0, 3, 6, 2, 5, 7] = out684 := by
  rewrite [fastSearch_step, next684]
  have terminal : [1, 4, 0, 3, 6, 2, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [4], [0, 3, 6], [2], [5], [7]] = [1, 4, 6, 3, 0, 2, 5, 7] := rfl
  have step1 : afterEvent [[1, 4], [0], [3], [6], [2, 5], [7]] = [4, 1, 0, 3, 6, 5, 2, 7] := rfl
  have step2 : afterEvent [[1, 4], [0, 3, 6], [2, 5], [7]] = [4, 1, 6, 3, 0, 5, 2, 7] := rfl
  have step3 : afterEvent [[1, 4], [0], [3], [6], [2], [5, 7]] = [4, 1, 0, 3, 6, 2, 7, 5] := rfl
  have step4 : afterEvent [[1, 4], [0, 3, 6], [2], [5, 7]] = [4, 1, 6, 3, 0, 2, 7, 5] := rfl
  have step5 : afterEvent [[1], [4], [0], [3], [6], [2, 5, 7]] = [1, 4, 0, 3, 6, 7, 5, 2] := rfl
  have step6 : afterEvent [[1], [4], [0, 3], [6], [2, 5, 7]] = [1, 4, 3, 0, 6, 7, 5, 2] := rfl
  have step7 : afterEvent [[1], [4], [0], [3, 6], [2, 5, 7]] = [1, 4, 0, 6, 3, 7, 5, 2] := rfl
  have step8 : afterEvent [[1], [4], [0, 3, 6], [2, 5, 7]] = [1, 4, 6, 3, 0, 7, 5, 2] := rfl
  have step9 : afterEvent [[1, 4], [0, 3, 6], [2, 5, 7]] = [4, 1, 6, 3, 0, 7, 5, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked675, checked162, checked676, checked677, checked678, checked679, checked680, checked681, checked682, checked683, out684, List.append_assoc]

def out695 : List Schedule := [] ++ (out686.map ([[1], [4], [0, 3, 6], [7], [2], [5]] :: ·) ++
  out687.map ([[1, 4], [0], [3], [6, 7], [2], [5]] :: ·) ++
  out688.map ([[1, 4], [0, 3, 6, 7], [2], [5]] :: ·) ++
  out689.map ([[1, 4], [0], [3], [6], [7], [2, 5]] :: ·) ++
  out116.map ([[1, 4], [0, 3, 6], [7], [2, 5]] :: ·) ++
  out690.map ([[1], [4], [0], [3], [6, 7], [2, 5]] :: ·) ++
  out691.map ([[1, 4], [0, 3], [6, 7], [2, 5]] :: ·) ++
  out692.map ([[1, 4], [0], [3, 6, 7], [2, 5]] :: ·) ++
  out693.map ([[1], [4], [0, 3, 6, 7], [2, 5]] :: ·) ++
  out694.map ([[1, 4], [0, 3, 6, 7], [2, 5]] :: ·) ++ [])

theorem checked695 : fastSearch 3 11 [1, 4, 0, 3, 6, 7, 2, 5] = out695 := by
  rewrite [fastSearch_step, next695]
  have terminal : [1, 4, 0, 3, 6, 7, 2, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [4], [0, 3, 6], [7], [2], [5]] = [1, 4, 6, 3, 0, 7, 2, 5] := rfl
  have step1 : afterEvent [[1, 4], [0], [3], [6, 7], [2], [5]] = [4, 1, 0, 3, 7, 6, 2, 5] := rfl
  have step2 : afterEvent [[1, 4], [0, 3, 6, 7], [2], [5]] = [4, 1, 7, 6, 3, 0, 2, 5] := rfl
  have step3 : afterEvent [[1, 4], [0], [3], [6], [7], [2, 5]] = [4, 1, 0, 3, 6, 7, 5, 2] := rfl
  have step4 : afterEvent [[1, 4], [0, 3, 6], [7], [2, 5]] = [4, 1, 6, 3, 0, 7, 5, 2] := rfl
  have step5 : afterEvent [[1], [4], [0], [3], [6, 7], [2, 5]] = [1, 4, 0, 3, 7, 6, 5, 2] := rfl
  have step6 : afterEvent [[1, 4], [0, 3], [6, 7], [2, 5]] = [4, 1, 3, 0, 7, 6, 5, 2] := rfl
  have step7 : afterEvent [[1, 4], [0], [3, 6, 7], [2, 5]] = [4, 1, 0, 7, 6, 3, 5, 2] := rfl
  have step8 : afterEvent [[1], [4], [0, 3, 6, 7], [2, 5]] = [1, 4, 7, 6, 3, 0, 5, 2] := rfl
  have step9 : afterEvent [[1, 4], [0, 3, 6, 7], [2, 5]] = [4, 1, 7, 6, 3, 0, 5, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked686, checked687, checked688, checked689, checked116, checked690, checked691, checked692, checked693, checked694, out695, List.append_assoc]

end MarkedDeterminantCoverage3
