/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/Paths/Part03
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/Paths/Part03.checked481
   digest: Combine exact sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.Paths.Part02

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0

attribute [local irreducible] fastSearch

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out481 : List Schedule := [] ++ (out471.map ([[1, 2, 6], [0], [4], [7], [3], [5]] :: ·) ++
  out472.map ([[1, 2, 6], [0, 4], [7], [3], [5]] :: ·) ++
  out473.map ([[1, 2, 6], [0], [4, 7], [3], [5]] :: ·) ++
  out474.map ([[1], [2], [6], [0, 4, 7], [3], [5]] :: ·) ++
  out475.map ([[1, 2, 6], [0, 4, 7], [3], [5]] :: ·) ++
  out476.map ([[1, 2], [6], [0], [4], [7], [3, 5]] :: ·) ++
  out477.map ([[1], [2, 6], [0], [4], [7], [3, 5]] :: ·) ++
  out478.map ([[1, 2], [6], [0, 4, 7], [3, 5]] :: ·) ++
  out479.map ([[1], [2, 6], [0, 4, 7], [3, 5]] :: ·) ++
  out480.map ([[1, 2, 6], [0, 4, 7], [3, 5]] :: ·) ++ [])

theorem checked481 : fastSearch 4 10 [1, 2, 6, 0, 4, 7, 3, 5] = out481 := by
  rewrite [fastSearch_step, next481]
  have terminal : [1, 2, 6, 0, 4, 7, 3, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2, 6], [0], [4], [7], [3], [5]] = [6, 2, 1, 0, 4, 7, 3, 5] := rfl
  have step1 : afterEvent [[1, 2, 6], [0, 4], [7], [3], [5]] = [6, 2, 1, 4, 0, 7, 3, 5] := rfl
  have step2 : afterEvent [[1, 2, 6], [0], [4, 7], [3], [5]] = [6, 2, 1, 0, 7, 4, 3, 5] := rfl
  have step3 : afterEvent [[1], [2], [6], [0, 4, 7], [3], [5]] = [1, 2, 6, 7, 4, 0, 3, 5] := rfl
  have step4 : afterEvent [[1, 2, 6], [0, 4, 7], [3], [5]] = [6, 2, 1, 7, 4, 0, 3, 5] := rfl
  have step5 : afterEvent [[1, 2], [6], [0], [4], [7], [3, 5]] = [2, 1, 6, 0, 4, 7, 5, 3] := rfl
  have step6 : afterEvent [[1], [2, 6], [0], [4], [7], [3, 5]] = [1, 6, 2, 0, 4, 7, 5, 3] := rfl
  have step7 : afterEvent [[1, 2], [6], [0, 4, 7], [3, 5]] = [2, 1, 6, 7, 4, 0, 5, 3] := rfl
  have step8 : afterEvent [[1], [2, 6], [0, 4, 7], [3, 5]] = [1, 6, 2, 7, 4, 0, 5, 3] := rfl
  have step9 : afterEvent [[1, 2, 6], [0, 4, 7], [3, 5]] = [6, 2, 1, 7, 4, 0, 5, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked471, checked472, checked473, checked474, checked475, checked476, checked477, checked478, checked479, checked480, out481, List.append_assoc]

def out482 : List Schedule := [] ++ (out469.map ([[1, 2], [0, 6], [4], [3], [7], [5]] :: ·) ++
  out470.map ([[1, 2], [0], [6], [4], [3, 7], [5]] :: ·) ++
  out481.map ([[1], [2], [0, 6], [4], [3, 7], [5]] :: ·) ++ [])

theorem checked482 : fastSearch 4 11 [1, 2, 0, 6, 4, 3, 7, 5] = out482 := by
  rewrite [fastSearch_step, next482]
  have terminal : [1, 2, 0, 6, 4, 3, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2], [0, 6], [4], [3], [7], [5]] = [2, 1, 6, 0, 4, 3, 7, 5] := rfl
  have step1 : afterEvent [[1, 2], [0], [6], [4], [3, 7], [5]] = [2, 1, 0, 6, 4, 7, 3, 5] := rfl
  have step2 : afterEvent [[1], [2], [0, 6], [4], [3, 7], [5]] = [1, 2, 6, 0, 4, 7, 3, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked469, checked470, checked481, out482, List.append_assoc]

def out492 : List Schedule := [] ++ (out483.map ([[1, 6], [0, 2], [4], [7], [3], [5]] :: ·) ++
  out484.map ([[1], [6], [0], [2, 4, 7], [3], [5]] :: ·) ++
  out485.map ([[1, 6], [0, 2, 4, 7], [3], [5]] :: ·) ++
  out486.map ([[1, 6], [0], [2], [4], [7], [3, 5]] :: ·) ++
  out477.map ([[1], [6], [0, 2], [4], [7], [3, 5]] :: ·) ++
  out487.map ([[1, 6], [0, 2, 4], [7], [3, 5]] :: ·) ++
  out488.map ([[1, 6], [0, 2], [4, 7], [3, 5]] :: ·) ++
  out489.map ([[1, 6], [0], [2, 4, 7], [3, 5]] :: ·) ++
  out490.map ([[1], [6], [0, 2, 4, 7], [3, 5]] :: ·) ++
  out491.map ([[1, 6], [0, 2, 4, 7], [3, 5]] :: ·) ++ [])

theorem checked492 : fastSearch 4 10 [1, 6, 0, 2, 4, 7, 3, 5] = out492 := by
  rewrite [fastSearch_step, next492]
  have terminal : [1, 6, 0, 2, 4, 7, 3, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 6], [0, 2], [4], [7], [3], [5]] = [6, 1, 2, 0, 4, 7, 3, 5] := rfl
  have step1 : afterEvent [[1], [6], [0], [2, 4, 7], [3], [5]] = [1, 6, 0, 7, 4, 2, 3, 5] := rfl
  have step2 : afterEvent [[1, 6], [0, 2, 4, 7], [3], [5]] = [6, 1, 7, 4, 2, 0, 3, 5] := rfl
  have step3 : afterEvent [[1, 6], [0], [2], [4], [7], [3, 5]] = [6, 1, 0, 2, 4, 7, 5, 3] := rfl
  have step4 : afterEvent [[1], [6], [0, 2], [4], [7], [3, 5]] = [1, 6, 2, 0, 4, 7, 5, 3] := rfl
  have step5 : afterEvent [[1, 6], [0, 2, 4], [7], [3, 5]] = [6, 1, 4, 2, 0, 7, 5, 3] := rfl
  have step6 : afterEvent [[1, 6], [0, 2], [4, 7], [3, 5]] = [6, 1, 2, 0, 7, 4, 5, 3] := rfl
  have step7 : afterEvent [[1, 6], [0], [2, 4, 7], [3, 5]] = [6, 1, 0, 7, 4, 2, 5, 3] := rfl
  have step8 : afterEvent [[1], [6], [0, 2, 4, 7], [3, 5]] = [1, 6, 7, 4, 2, 0, 5, 3] := rfl
  have step9 : afterEvent [[1, 6], [0, 2, 4, 7], [3, 5]] = [6, 1, 7, 4, 2, 0, 5, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked483, checked484, checked485, checked486, checked477, checked487, checked488, checked489, checked490, checked491, out492, List.append_assoc]

def out493 : List Schedule := [] ++ (out492.map ([[1], [0, 6], [2], [4], [3, 7], [5]] :: ·) ++ [])

theorem checked493 : fastSearch 4 11 [1, 0, 6, 2, 4, 3, 7, 5] = out493 := by
  rewrite [fastSearch_step, next493]
  have terminal : [1, 0, 6, 2, 4, 3, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 6], [2], [4], [3, 7], [5]] = [1, 6, 0, 2, 4, 7, 3, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0]
  simp only [checked492, out493, List.append_assoc]

def out496 : List Schedule := [] ++ (out460.map ([[1], [0, 2, 6], [4], [3], [5], [7]] :: ·) ++
  out465.map ([[1], [0, 2], [6], [4], [3, 5], [7]] :: ·) ++
  out468.map ([[1], [0], [2, 6], [4], [3, 5], [7]] :: ·) ++
  out482.map ([[1], [0, 2], [6], [4], [3], [5, 7]] :: ·) ++
  out493.map ([[1], [0], [2, 6], [4], [3], [5, 7]] :: ·) ++
  out494.map ([[1], [0], [2], [6], [4], [3, 5, 7]] :: ·) ++
  out495.map ([[1], [0, 2, 6], [4], [3, 5, 7]] :: ·) ++ [])

theorem checked496 : fastSearch 4 12 [1, 0, 2, 6, 4, 3, 5, 7] = out496 := by
  rewrite [fastSearch_step, next496]
  have terminal : [1, 0, 2, 6, 4, 3, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 6], [4], [3], [5], [7]] = [1, 6, 2, 0, 4, 3, 5, 7] := rfl
  have step1 : afterEvent [[1], [0, 2], [6], [4], [3, 5], [7]] = [1, 2, 0, 6, 4, 5, 3, 7] := rfl
  have step2 : afterEvent [[1], [0], [2, 6], [4], [3, 5], [7]] = [1, 0, 6, 2, 4, 5, 3, 7] := rfl
  have step3 : afterEvent [[1], [0, 2], [6], [4], [3], [5, 7]] = [1, 2, 0, 6, 4, 3, 7, 5] := rfl
  have step4 : afterEvent [[1], [0], [2, 6], [4], [3], [5, 7]] = [1, 0, 6, 2, 4, 3, 7, 5] := rfl
  have step5 : afterEvent [[1], [0], [2], [6], [4], [3, 5, 7]] = [1, 0, 2, 6, 4, 7, 5, 3] := rfl
  have step6 : afterEvent [[1], [0, 2, 6], [4], [3, 5, 7]] = [1, 6, 2, 0, 4, 7, 5, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked460, checked465, checked468, checked482, checked493, checked494, checked495, out496, List.append_assoc]

def out510 : List Schedule := [] ++ (out504.map ([[1, 2, 3], [7], [4], [0], [6], [5]] :: ·) ++
  out505.map ([[1, 2], [3, 7], [4], [0], [6], [5]] :: ·) ++
  out506.map ([[1], [2, 3, 7], [4], [0], [6], [5]] :: ·) ++
  out507.map ([[1, 2], [3], [7], [4], [0, 6], [5]] :: ·) ++
  out508.map ([[1], [2, 3], [7], [4], [0, 6], [5]] :: ·) ++
  out509.map ([[1], [2], [3, 7], [4], [0, 6], [5]] :: ·) ++ [])

theorem checked510 : fastSearch 4 10 [1, 2, 3, 7, 4, 0, 6, 5] = out510 := by
  rewrite [fastSearch_step, next510]
  have terminal : [1, 2, 3, 7, 4, 0, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2, 3], [7], [4], [0], [6], [5]] = [3, 2, 1, 7, 4, 0, 6, 5] := rfl
  have step1 : afterEvent [[1, 2], [3, 7], [4], [0], [6], [5]] = [2, 1, 7, 3, 4, 0, 6, 5] := rfl
  have step2 : afterEvent [[1], [2, 3, 7], [4], [0], [6], [5]] = [1, 7, 3, 2, 4, 0, 6, 5] := rfl
  have step3 : afterEvent [[1, 2], [3], [7], [4], [0, 6], [5]] = [2, 1, 3, 7, 4, 6, 0, 5] := rfl
  have step4 : afterEvent [[1], [2, 3], [7], [4], [0, 6], [5]] = [1, 3, 2, 7, 4, 6, 0, 5] := rfl
  have step5 : afterEvent [[1], [2], [3, 7], [4], [0, 6], [5]] = [1, 2, 7, 3, 4, 6, 0, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5]
  simp only [checked504, checked505, checked506, checked507, checked508, checked509, out510, List.append_assoc]

def out512 : List Schedule := [] ++ (out501.map ([[1, 2, 3], [0], [4], [7], [6], [5]] :: ·) ++
  out502.map ([[1, 2, 3], [0, 4], [7], [6], [5]] :: ·) ++
  out503.map ([[1, 2, 3], [0], [4, 7], [6], [5]] :: ·) ++
  out510.map ([[1], [2], [3], [0, 4, 7], [6], [5]] :: ·) ++
  out511.map ([[1, 2, 3], [0, 4, 7], [6], [5]] :: ·) ++ [])

theorem checked512 : fastSearch 4 11 [1, 2, 3, 0, 4, 7, 6, 5] = out512 := by
  rewrite [fastSearch_step, next512]
  have terminal : [1, 2, 3, 0, 4, 7, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2, 3], [0], [4], [7], [6], [5]] = [3, 2, 1, 0, 4, 7, 6, 5] := rfl
  have step1 : afterEvent [[1, 2, 3], [0, 4], [7], [6], [5]] = [3, 2, 1, 4, 0, 7, 6, 5] := rfl
  have step2 : afterEvent [[1, 2, 3], [0], [4, 7], [6], [5]] = [3, 2, 1, 0, 7, 4, 6, 5] := rfl
  have step3 : afterEvent [[1], [2], [3], [0, 4, 7], [6], [5]] = [1, 2, 3, 7, 4, 0, 6, 5] := rfl
  have step4 : afterEvent [[1, 2, 3], [0, 4, 7], [6], [5]] = [3, 2, 1, 7, 4, 0, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4]
  simp only [checked501, checked502, checked503, checked510, checked511, out512, List.append_assoc]

def out518 : List Schedule := [] ++ (out498.map ([[1, 2], [0, 3], [4], [6], [7], [5]] :: ·) ++
  out482.map ([[1], [2], [0], [3, 4, 6], [7], [5]] :: ·) ++
  out499.map ([[1, 2], [0, 3, 4, 6], [7], [5]] :: ·) ++
  out500.map ([[1, 2], [0], [3], [4], [6, 7], [5]] :: ·) ++
  out512.map ([[1], [2], [0, 3], [4], [6, 7], [5]] :: ·) ++
  out513.map ([[1, 2], [0, 3, 4], [6, 7], [5]] :: ·) ++
  out514.map ([[1, 2], [0, 3], [4, 6, 7], [5]] :: ·) ++
  out515.map ([[1, 2], [0], [3, 4, 6, 7], [5]] :: ·) ++
  out516.map ([[1], [2], [0, 3, 4, 6, 7], [5]] :: ·) ++
  out517.map ([[1, 2], [0, 3, 4, 6, 7], [5]] :: ·) ++ [])

theorem checked518 : fastSearch 4 12 [1, 2, 0, 3, 4, 6, 7, 5] = out518 := by
  rewrite [fastSearch_step, next518]
  have terminal : [1, 2, 0, 3, 4, 6, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2], [0, 3], [4], [6], [7], [5]] = [2, 1, 3, 0, 4, 6, 7, 5] := rfl
  have step1 : afterEvent [[1], [2], [0], [3, 4, 6], [7], [5]] = [1, 2, 0, 6, 4, 3, 7, 5] := rfl
  have step2 : afterEvent [[1, 2], [0, 3, 4, 6], [7], [5]] = [2, 1, 6, 4, 3, 0, 7, 5] := rfl
  have step3 : afterEvent [[1, 2], [0], [3], [4], [6, 7], [5]] = [2, 1, 0, 3, 4, 7, 6, 5] := rfl
  have step4 : afterEvent [[1], [2], [0, 3], [4], [6, 7], [5]] = [1, 2, 3, 0, 4, 7, 6, 5] := rfl
  have step5 : afterEvent [[1, 2], [0, 3, 4], [6, 7], [5]] = [2, 1, 4, 3, 0, 7, 6, 5] := rfl
  have step6 : afterEvent [[1, 2], [0, 3], [4, 6, 7], [5]] = [2, 1, 3, 0, 7, 6, 4, 5] := rfl
  have step7 : afterEvent [[1, 2], [0], [3, 4, 6, 7], [5]] = [2, 1, 0, 7, 6, 4, 3, 5] := rfl
  have step8 : afterEvent [[1], [2], [0, 3, 4, 6, 7], [5]] = [1, 2, 7, 6, 4, 3, 0, 5] := rfl
  have step9 : afterEvent [[1, 2], [0, 3, 4, 6, 7], [5]] = [2, 1, 7, 6, 4, 3, 0, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked498, checked482, checked499, checked500, checked512, checked513, checked514, checked515, checked516, checked517, out518, List.append_assoc]

def out523 : List Schedule := [] ++ (out105.map ([[1, 3], [0, 6], [4], [7], [2], [5]] :: ·) ++
  out520.map ([[1, 3], [0], [6], [4], [7], [2, 5]] :: ·) ++
  out521.map ([[1], [3], [0, 6], [4], [7], [2, 5]] :: ·) ++
  out522.map ([[1, 3], [0, 6], [4, 7], [2, 5]] :: ·) ++ [])

theorem checked523 : fastSearch 4 10 [1, 3, 0, 6, 4, 7, 2, 5] = out523 := by
  rewrite [fastSearch_step, next523]
  have terminal : [1, 3, 0, 6, 4, 7, 2, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [0, 6], [4], [7], [2], [5]] = [3, 1, 6, 0, 4, 7, 2, 5] := rfl
  have step1 : afterEvent [[1, 3], [0], [6], [4], [7], [2, 5]] = [3, 1, 0, 6, 4, 7, 5, 2] := rfl
  have step2 : afterEvent [[1], [3], [0, 6], [4], [7], [2, 5]] = [1, 3, 6, 0, 4, 7, 5, 2] := rfl
  have step3 : afterEvent [[1, 3], [0, 6], [4, 7], [2, 5]] = [3, 1, 6, 0, 7, 4, 5, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked105, checked520, checked521, checked522, out523, List.append_assoc]

def out525 : List Schedule := [] ++ (out519.map ([[1], [0, 3, 6], [4], [2], [7], [5]] :: ·) ++
  out523.map ([[1], [0, 3], [6], [4], [2, 7], [5]] :: ·) ++
  out524.map ([[1], [0], [3, 6], [4], [2, 7], [5]] :: ·) ++ [])

theorem checked525 : fastSearch 4 11 [1, 0, 3, 6, 4, 2, 7, 5] = out525 := by
  rewrite [fastSearch_step, next525]
  have terminal : [1, 0, 3, 6, 4, 2, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 3, 6], [4], [2], [7], [5]] = [1, 6, 3, 0, 4, 2, 7, 5] := rfl
  have step1 : afterEvent [[1], [0, 3], [6], [4], [2, 7], [5]] = [1, 3, 0, 6, 4, 7, 2, 5] := rfl
  have step2 : afterEvent [[1], [0], [3, 6], [4], [2, 7], [5]] = [1, 0, 6, 3, 4, 7, 2, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked519, checked523, checked524, out525, List.append_assoc]

def out528 : List Schedule := [] ++ (out114.map ([[1, 3], [0, 2], [4], [7], [6], [5]] :: ·) ++
  out526.map ([[1], [3], [0], [2, 4, 7], [6], [5]] :: ·) ++
  out527.map ([[1, 3], [0, 2, 4, 7], [6], [5]] :: ·) ++ [])

theorem checked528 : fastSearch 4 11 [1, 3, 0, 2, 4, 7, 6, 5] = out528 := by
  rewrite [fastSearch_step, next528]
  have terminal : [1, 3, 0, 2, 4, 7, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [0, 2], [4], [7], [6], [5]] = [3, 1, 2, 0, 4, 7, 6, 5] := rfl
  have step1 : afterEvent [[1], [3], [0], [2, 4, 7], [6], [5]] = [1, 3, 0, 7, 4, 2, 6, 5] := rfl
  have step2 : afterEvent [[1, 3], [0, 2, 4, 7], [6], [5]] = [3, 1, 7, 4, 2, 0, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked114, checked526, checked527, out528, List.append_assoc]

def out530 : List Schedule := [] ++ (out525.map ([[1], [0], [3], [2, 4, 6], [7], [5]] :: ·) ++
  out528.map ([[1], [0, 3], [2], [4], [6, 7], [5]] :: ·) ++
  out529.map ([[1], [0, 3], [2, 4, 6, 7], [5]] :: ·) ++ [])

theorem checked530 : fastSearch 4 12 [1, 0, 3, 2, 4, 6, 7, 5] = out530 := by
  rewrite [fastSearch_step, next530]
  have terminal : [1, 0, 3, 2, 4, 6, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0], [3], [2, 4, 6], [7], [5]] = [1, 0, 3, 6, 4, 2, 7, 5] := rfl
  have step1 : afterEvent [[1], [0, 3], [2], [4], [6, 7], [5]] = [1, 3, 0, 2, 4, 7, 6, 5] := rfl
  have step2 : afterEvent [[1], [0, 3], [2, 4, 6, 7], [5]] = [1, 3, 0, 7, 6, 4, 2, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked525, checked528, checked529, out530, List.append_assoc]

def out544 : List Schedule := [] ++ (out534.map ([[1, 2, 6], [0], [4], [7], [3], [5]] :: ·) ++
  out535.map ([[1, 2, 6], [0, 4], [7], [3], [5]] :: ·) ++
  out536.map ([[1, 2, 6], [0], [4, 7], [3], [5]] :: ·) ++
  out537.map ([[1], [2], [6], [0, 4, 7], [3], [5]] :: ·) ++
  out538.map ([[1, 2, 6], [0, 4, 7], [3], [5]] :: ·) ++
  out539.map ([[1, 2], [6], [0], [4], [7], [3, 5]] :: ·) ++
  out540.map ([[1], [2, 6], [0], [4], [7], [3, 5]] :: ·) ++
  out541.map ([[1, 2], [6], [0, 4, 7], [3, 5]] :: ·) ++
  out542.map ([[1], [2, 6], [0, 4, 7], [3, 5]] :: ·) ++
  out543.map ([[1, 2, 6], [0, 4, 7], [3, 5]] :: ·) ++ [])

theorem checked544 : fastSearch 4 11 [1, 2, 6, 0, 4, 7, 3, 5] = out544 := by
  rewrite [fastSearch_step, next544]
  have terminal : [1, 2, 6, 0, 4, 7, 3, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2, 6], [0], [4], [7], [3], [5]] = [6, 2, 1, 0, 4, 7, 3, 5] := rfl
  have step1 : afterEvent [[1, 2, 6], [0, 4], [7], [3], [5]] = [6, 2, 1, 4, 0, 7, 3, 5] := rfl
  have step2 : afterEvent [[1, 2, 6], [0], [4, 7], [3], [5]] = [6, 2, 1, 0, 7, 4, 3, 5] := rfl
  have step3 : afterEvent [[1], [2], [6], [0, 4, 7], [3], [5]] = [1, 2, 6, 7, 4, 0, 3, 5] := rfl
  have step4 : afterEvent [[1, 2, 6], [0, 4, 7], [3], [5]] = [6, 2, 1, 7, 4, 0, 3, 5] := rfl
  have step5 : afterEvent [[1, 2], [6], [0], [4], [7], [3, 5]] = [2, 1, 6, 0, 4, 7, 5, 3] := rfl
  have step6 : afterEvent [[1], [2, 6], [0], [4], [7], [3, 5]] = [1, 6, 2, 0, 4, 7, 5, 3] := rfl
  have step7 : afterEvent [[1, 2], [6], [0, 4, 7], [3, 5]] = [2, 1, 6, 7, 4, 0, 5, 3] := rfl
  have step8 : afterEvent [[1], [2, 6], [0, 4, 7], [3, 5]] = [1, 6, 2, 7, 4, 0, 5, 3] := rfl
  have step9 : afterEvent [[1, 2, 6], [0, 4, 7], [3, 5]] = [6, 2, 1, 7, 4, 0, 5, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked534, checked535, checked536, checked537, checked538, checked539, checked540, checked541, checked542, checked543, out544, List.append_assoc]

def out545 : List Schedule := [] ++ (out532.map ([[1, 2], [0, 6], [4], [3], [7], [5]] :: ·) ++
  out533.map ([[1, 2], [0], [6], [4], [3, 7], [5]] :: ·) ++
  out544.map ([[1], [2], [0, 6], [4], [3, 7], [5]] :: ·) ++ [])

theorem checked545 : fastSearch 4 12 [1, 2, 0, 6, 4, 3, 7, 5] = out545 := by
  rewrite [fastSearch_step, next545]
  have terminal : [1, 2, 0, 6, 4, 3, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2], [0, 6], [4], [3], [7], [5]] = [2, 1, 6, 0, 4, 3, 7, 5] := rfl
  have step1 : afterEvent [[1, 2], [0], [6], [4], [3, 7], [5]] = [2, 1, 0, 6, 4, 7, 3, 5] := rfl
  have step2 : afterEvent [[1], [2], [0, 6], [4], [3, 7], [5]] = [1, 2, 6, 0, 4, 7, 3, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked532, checked533, checked544, out545, List.append_assoc]

def out548 : List Schedule := [] ++ (out452.map ([[1], [0, 2, 3], [4], [6], [5], [7]] :: ·) ++
  out459.map ([[1], [0, 2, 3], [4, 6], [5], [7]] :: ·) ++
  out496.map ([[1], [0], [2], [3, 4, 6], [5], [7]] :: ·) ++
  out497.map ([[1], [0, 2, 3, 4, 6], [5], [7]] :: ·) ++
  out518.map ([[1], [0, 2], [3], [4], [6], [5, 7]] :: ·) ++
  out530.map ([[1], [0], [2, 3], [4], [6], [5, 7]] :: ·) ++
  out531.map ([[1], [0, 2, 3, 4], [6], [5, 7]] :: ·) ++
  out545.map ([[1], [0, 2], [3, 4, 6], [5, 7]] :: ·) ++
  out546.map ([[1], [0], [2, 3, 4, 6], [5, 7]] :: ·) ++
  out547.map ([[1], [0, 2, 3, 4, 6], [5, 7]] :: ·) ++ [])

theorem checked548 : fastSearch 4 13 [1, 0, 2, 3, 4, 6, 5, 7] = out548 := by
  rewrite [fastSearch_step, next548]
  have terminal : [1, 0, 2, 3, 4, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 3], [4], [6], [5], [7]] = [1, 3, 2, 0, 4, 6, 5, 7] := rfl
  have step1 : afterEvent [[1], [0, 2, 3], [4, 6], [5], [7]] = [1, 3, 2, 0, 6, 4, 5, 7] := rfl
  have step2 : afterEvent [[1], [0], [2], [3, 4, 6], [5], [7]] = [1, 0, 2, 6, 4, 3, 5, 7] := rfl
  have step3 : afterEvent [[1], [0, 2, 3, 4, 6], [5], [7]] = [1, 6, 4, 3, 2, 0, 5, 7] := rfl
  have step4 : afterEvent [[1], [0, 2], [3], [4], [6], [5, 7]] = [1, 2, 0, 3, 4, 6, 7, 5] := rfl
  have step5 : afterEvent [[1], [0], [2, 3], [4], [6], [5, 7]] = [1, 0, 3, 2, 4, 6, 7, 5] := rfl
  have step6 : afterEvent [[1], [0, 2, 3, 4], [6], [5, 7]] = [1, 4, 3, 2, 0, 6, 7, 5] := rfl
  have step7 : afterEvent [[1], [0, 2], [3, 4, 6], [5, 7]] = [1, 2, 0, 6, 4, 3, 7, 5] := rfl
  have step8 : afterEvent [[1], [0], [2, 3, 4, 6], [5, 7]] = [1, 0, 6, 4, 3, 2, 7, 5] := rfl
  have step9 : afterEvent [[1], [0, 2, 3, 4, 6], [5, 7]] = [1, 6, 4, 3, 2, 0, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked452, checked459, checked496, checked497, checked518, checked530, checked531, checked545, checked546, checked547, out548, List.append_assoc]

def out554 : List Schedule := [] ++ (out550.map ([[2, 3], [0, 6], [4], [5], [1], [7]] :: ·) ++
  out551.map ([[2, 3], [0], [6], [4], [5], [1, 7]] :: ·) ++
  out552.map ([[2], [3], [0, 6], [4], [5], [1, 7]] :: ·) ++
  out553.map ([[2, 3], [0, 6], [4, 5], [1, 7]] :: ·) ++ [])

theorem checked554 : fastSearch 4 10 [2, 3, 0, 6, 4, 5, 1, 7] = out554 := by
  rewrite [fastSearch_step, next554]
  have terminal : [2, 3, 0, 6, 4, 5, 1, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2, 3], [0, 6], [4], [5], [1], [7]] = [3, 2, 6, 0, 4, 5, 1, 7] := rfl
  have step1 : afterEvent [[2, 3], [0], [6], [4], [5], [1, 7]] = [3, 2, 0, 6, 4, 5, 7, 1] := rfl
  have step2 : afterEvent [[2], [3], [0, 6], [4], [5], [1, 7]] = [2, 3, 6, 0, 4, 5, 7, 1] := rfl
  have step3 : afterEvent [[2, 3], [0, 6], [4, 5], [1, 7]] = [3, 2, 6, 0, 5, 4, 7, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked550, checked551, checked552, checked553, out554, List.append_assoc]

def out568 : List Schedule := [] ++ (out558.map ([[2, 3, 6], [0], [4], [7], [1], [5]] :: ·) ++
  out559.map ([[2, 3, 6], [0, 4], [7], [1], [5]] :: ·) ++
  out560.map ([[2, 3, 6], [0], [4, 7], [1], [5]] :: ·) ++
  out561.map ([[2], [3], [6], [0, 4, 7], [1], [5]] :: ·) ++
  out562.map ([[2, 3, 6], [0, 4, 7], [1], [5]] :: ·) ++
  out563.map ([[2, 3], [6], [0], [4], [7], [1, 5]] :: ·) ++
  out564.map ([[2], [3, 6], [0], [4], [7], [1, 5]] :: ·) ++
  out565.map ([[2, 3], [6], [0, 4, 7], [1, 5]] :: ·) ++
  out566.map ([[2], [3, 6], [0, 4, 7], [1, 5]] :: ·) ++
  out567.map ([[2, 3, 6], [0, 4, 7], [1, 5]] :: ·) ++ [])

theorem checked568 : fastSearch 4 9 [2, 3, 6, 0, 4, 7, 1, 5] = out568 := by
  rewrite [fastSearch_step, next568]
  have terminal : [2, 3, 6, 0, 4, 7, 1, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2, 3, 6], [0], [4], [7], [1], [5]] = [6, 3, 2, 0, 4, 7, 1, 5] := rfl
  have step1 : afterEvent [[2, 3, 6], [0, 4], [7], [1], [5]] = [6, 3, 2, 4, 0, 7, 1, 5] := rfl
  have step2 : afterEvent [[2, 3, 6], [0], [4, 7], [1], [5]] = [6, 3, 2, 0, 7, 4, 1, 5] := rfl
  have step3 : afterEvent [[2], [3], [6], [0, 4, 7], [1], [5]] = [2, 3, 6, 7, 4, 0, 1, 5] := rfl
  have step4 : afterEvent [[2, 3, 6], [0, 4, 7], [1], [5]] = [6, 3, 2, 7, 4, 0, 1, 5] := rfl
  have step5 : afterEvent [[2, 3], [6], [0], [4], [7], [1, 5]] = [3, 2, 6, 0, 4, 7, 5, 1] := rfl
  have step6 : afterEvent [[2], [3, 6], [0], [4], [7], [1, 5]] = [2, 6, 3, 0, 4, 7, 5, 1] := rfl
  have step7 : afterEvent [[2, 3], [6], [0, 4, 7], [1, 5]] = [3, 2, 6, 7, 4, 0, 5, 1] := rfl
  have step8 : afterEvent [[2], [3, 6], [0, 4, 7], [1, 5]] = [2, 6, 3, 7, 4, 0, 5, 1] := rfl
  have step9 : afterEvent [[2, 3, 6], [0, 4, 7], [1, 5]] = [6, 3, 2, 7, 4, 0, 5, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked558, checked559, checked560, checked561, checked562, checked563, checked564, checked565, checked566, checked567, out568, List.append_assoc]

def out569 : List Schedule := [] ++ (out556.map ([[2, 3], [0, 6], [4], [1], [7], [5]] :: ·) ++
  out557.map ([[2, 3], [0], [6], [4], [1, 7], [5]] :: ·) ++
  out568.map ([[2], [3], [0, 6], [4], [1, 7], [5]] :: ·) ++ [])

theorem checked569 : fastSearch 4 10 [2, 3, 0, 6, 4, 1, 7, 5] = out569 := by
  rewrite [fastSearch_step, next569]
  have terminal : [2, 3, 0, 6, 4, 1, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2, 3], [0, 6], [4], [1], [7], [5]] = [3, 2, 6, 0, 4, 1, 7, 5] := rfl
  have step1 : afterEvent [[2, 3], [0], [6], [4], [1, 7], [5]] = [3, 2, 0, 6, 4, 7, 1, 5] := rfl
  have step2 : afterEvent [[2], [3], [0, 6], [4], [1, 7], [5]] = [2, 3, 6, 0, 4, 7, 1, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked556, checked557, checked568, out569, List.append_assoc]

def out573 : List Schedule := [] ++ (out549.map ([[2], [0, 3, 6], [4], [1], [5], [7]] :: ·) ++
  out554.map ([[2], [0, 3], [6], [4], [1, 5], [7]] :: ·) ++
  out555.map ([[2], [0], [3, 6], [4], [1, 5], [7]] :: ·) ++
  out569.map ([[2], [0, 3], [6], [4], [1], [5, 7]] :: ·) ++
  out570.map ([[2], [0], [3, 6], [4], [1], [5, 7]] :: ·) ++
  out571.map ([[2], [0], [3], [6], [4], [1, 5, 7]] :: ·) ++
  out572.map ([[2], [0, 3, 6], [4], [1, 5, 7]] :: ·) ++ [])

theorem checked573 : fastSearch 4 11 [2, 0, 3, 6, 4, 1, 5, 7] = out573 := by
  rewrite [fastSearch_step, next573]
  have terminal : [2, 0, 3, 6, 4, 1, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 3, 6], [4], [1], [5], [7]] = [2, 6, 3, 0, 4, 1, 5, 7] := rfl
  have step1 : afterEvent [[2], [0, 3], [6], [4], [1, 5], [7]] = [2, 3, 0, 6, 4, 5, 1, 7] := rfl
  have step2 : afterEvent [[2], [0], [3, 6], [4], [1, 5], [7]] = [2, 0, 6, 3, 4, 5, 1, 7] := rfl
  have step3 : afterEvent [[2], [0, 3], [6], [4], [1], [5, 7]] = [2, 3, 0, 6, 4, 1, 7, 5] := rfl
  have step4 : afterEvent [[2], [0], [3, 6], [4], [1], [5, 7]] = [2, 0, 6, 3, 4, 1, 7, 5] := rfl
  have step5 : afterEvent [[2], [0], [3], [6], [4], [1, 5, 7]] = [2, 0, 3, 6, 4, 7, 5, 1] := rfl
  have step6 : afterEvent [[2], [0, 3, 6], [4], [1, 5, 7]] = [2, 6, 3, 0, 4, 7, 5, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked549, checked554, checked555, checked569, checked570, checked571, checked572, out573, List.append_assoc]

def out582 : List Schedule := [] ++ (out86.map ([[2, 3], [0, 1], [4], [6], [7], [5]] :: ·) ++
  out569.map ([[2], [3], [0], [1, 4, 6], [7], [5]] :: ·) ++
  out574.map ([[2, 3], [0, 1, 4, 6], [7], [5]] :: ·) ++
  out575.map ([[2, 3], [0], [1], [4], [6, 7], [5]] :: ·) ++
  out576.map ([[2], [3], [0, 1], [4], [6, 7], [5]] :: ·) ++
  out577.map ([[2, 3], [0, 1, 4], [6, 7], [5]] :: ·) ++
  out578.map ([[2, 3], [0, 1], [4, 6, 7], [5]] :: ·) ++
  out579.map ([[2, 3], [0], [1, 4, 6, 7], [5]] :: ·) ++
  out580.map ([[2], [3], [0, 1, 4, 6, 7], [5]] :: ·) ++
  out581.map ([[2, 3], [0, 1, 4, 6, 7], [5]] :: ·) ++ [])

theorem checked582 : fastSearch 4 11 [2, 3, 0, 1, 4, 6, 7, 5] = out582 := by
  rewrite [fastSearch_step, next582]
  have terminal : [2, 3, 0, 1, 4, 6, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2, 3], [0, 1], [4], [6], [7], [5]] = [3, 2, 1, 0, 4, 6, 7, 5] := rfl
  have step1 : afterEvent [[2], [3], [0], [1, 4, 6], [7], [5]] = [2, 3, 0, 6, 4, 1, 7, 5] := rfl
  have step2 : afterEvent [[2, 3], [0, 1, 4, 6], [7], [5]] = [3, 2, 6, 4, 1, 0, 7, 5] := rfl
  have step3 : afterEvent [[2, 3], [0], [1], [4], [6, 7], [5]] = [3, 2, 0, 1, 4, 7, 6, 5] := rfl
  have step4 : afterEvent [[2], [3], [0, 1], [4], [6, 7], [5]] = [2, 3, 1, 0, 4, 7, 6, 5] := rfl
  have step5 : afterEvent [[2, 3], [0, 1, 4], [6, 7], [5]] = [3, 2, 4, 1, 0, 7, 6, 5] := rfl
  have step6 : afterEvent [[2, 3], [0, 1], [4, 6, 7], [5]] = [3, 2, 1, 0, 7, 6, 4, 5] := rfl
  have step7 : afterEvent [[2, 3], [0], [1, 4, 6, 7], [5]] = [3, 2, 0, 7, 6, 4, 1, 5] := rfl
  have step8 : afterEvent [[2], [3], [0, 1, 4, 6, 7], [5]] = [2, 3, 7, 6, 4, 1, 0, 5] := rfl
  have step9 : afterEvent [[2, 3], [0, 1, 4, 6, 7], [5]] = [3, 2, 7, 6, 4, 1, 0, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked86, checked569, checked574, checked575, checked576, checked577, checked578, checked579, checked580, checked581, out582, List.append_assoc]

def out595 : List Schedule := [] ++ (out585.map ([[2, 3, 6], [0], [4], [7], [1], [5]] :: ·) ++
  out586.map ([[2, 3, 6], [0, 4], [7], [1], [5]] :: ·) ++
  out587.map ([[2, 3, 6], [0], [4, 7], [1], [5]] :: ·) ++
  out588.map ([[2], [3], [6], [0, 4, 7], [1], [5]] :: ·) ++
  out589.map ([[2, 3, 6], [0, 4, 7], [1], [5]] :: ·) ++
  out590.map ([[2, 3], [6], [0], [4], [7], [1, 5]] :: ·) ++
  out591.map ([[2], [3, 6], [0], [4], [7], [1, 5]] :: ·) ++
  out592.map ([[2, 3], [6], [0, 4, 7], [1, 5]] :: ·) ++
  out593.map ([[2], [3, 6], [0, 4, 7], [1, 5]] :: ·) ++
  out594.map ([[2, 3, 6], [0, 4, 7], [1, 5]] :: ·) ++ [])

theorem checked595 : fastSearch 4 10 [2, 3, 6, 0, 4, 7, 1, 5] = out595 := by
  rewrite [fastSearch_step, next595]
  have terminal : [2, 3, 6, 0, 4, 7, 1, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2, 3, 6], [0], [4], [7], [1], [5]] = [6, 3, 2, 0, 4, 7, 1, 5] := rfl
  have step1 : afterEvent [[2, 3, 6], [0, 4], [7], [1], [5]] = [6, 3, 2, 4, 0, 7, 1, 5] := rfl
  have step2 : afterEvent [[2, 3, 6], [0], [4, 7], [1], [5]] = [6, 3, 2, 0, 7, 4, 1, 5] := rfl
  have step3 : afterEvent [[2], [3], [6], [0, 4, 7], [1], [5]] = [2, 3, 6, 7, 4, 0, 1, 5] := rfl
  have step4 : afterEvent [[2, 3, 6], [0, 4, 7], [1], [5]] = [6, 3, 2, 7, 4, 0, 1, 5] := rfl
  have step5 : afterEvent [[2, 3], [6], [0], [4], [7], [1, 5]] = [3, 2, 6, 0, 4, 7, 5, 1] := rfl
  have step6 : afterEvent [[2], [3, 6], [0], [4], [7], [1, 5]] = [2, 6, 3, 0, 4, 7, 5, 1] := rfl
  have step7 : afterEvent [[2, 3], [6], [0, 4, 7], [1, 5]] = [3, 2, 6, 7, 4, 0, 5, 1] := rfl
  have step8 : afterEvent [[2], [3, 6], [0, 4, 7], [1, 5]] = [2, 6, 3, 7, 4, 0, 5, 1] := rfl
  have step9 : afterEvent [[2, 3, 6], [0, 4, 7], [1, 5]] = [6, 3, 2, 7, 4, 0, 5, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked585, checked586, checked587, checked588, checked589, checked590, checked591, checked592, checked593, checked594, out595, List.append_assoc]

def out596 : List Schedule := [] ++ (out583.map ([[2, 3], [0, 6], [4], [1], [7], [5]] :: ·) ++
  out584.map ([[2, 3], [0], [6], [4], [1, 7], [5]] :: ·) ++
  out595.map ([[2], [3], [0, 6], [4], [1, 7], [5]] :: ·) ++ [])

theorem checked596 : fastSearch 4 11 [2, 3, 0, 6, 4, 1, 7, 5] = out596 := by
  rewrite [fastSearch_step, next596]
  have terminal : [2, 3, 0, 6, 4, 1, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2, 3], [0, 6], [4], [1], [7], [5]] = [3, 2, 6, 0, 4, 1, 7, 5] := rfl
  have step1 : afterEvent [[2, 3], [0], [6], [4], [1, 7], [5]] = [3, 2, 0, 6, 4, 7, 1, 5] := rfl
  have step2 : afterEvent [[2], [3], [0, 6], [4], [1, 7], [5]] = [2, 3, 6, 0, 4, 7, 1, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked583, checked584, checked595, out596, List.append_assoc]

def out597 : List Schedule := [] ++ (out573.map ([[2], [0], [3], [1, 4, 6], [5], [7]] :: ·) ++
  out582.map ([[2], [0, 3], [1], [4], [6], [5, 7]] :: ·) ++
  out596.map ([[2], [0, 3], [1, 4, 6], [5, 7]] :: ·) ++ [])

theorem checked597 : fastSearch 4 12 [2, 0, 3, 1, 4, 6, 5, 7] = out597 := by
  rewrite [fastSearch_step, next597]
  have terminal : [2, 0, 3, 1, 4, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0], [3], [1, 4, 6], [5], [7]] = [2, 0, 3, 6, 4, 1, 5, 7] := rfl
  have step1 : afterEvent [[2], [0, 3], [1], [4], [6], [5, 7]] = [2, 3, 0, 1, 4, 6, 7, 5] := rfl
  have step2 : afterEvent [[2], [0, 3], [1, 4, 6], [5, 7]] = [2, 3, 0, 6, 4, 1, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked573, checked582, checked596, out597, List.append_assoc]

def out602 : List Schedule := [] ++ (out598.map ([[2], [0, 6], [1], [4], [3, 5], [7]] :: ·) ++
  out599.map ([[2], [0, 6], [1], [4], [3], [5, 7]] :: ·) ++
  out600.map ([[2], [0], [6], [1], [4], [3, 5, 7]] :: ·) ++
  out601.map ([[2], [0], [6], [1, 4], [3, 5, 7]] :: ·) ++ [])

theorem checked602 : fastSearch 4 11 [2, 0, 6, 1, 4, 3, 5, 7] = out602 := by
  rewrite [fastSearch_step, next602]
  have terminal : [2, 0, 6, 1, 4, 3, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 6], [1], [4], [3, 5], [7]] = [2, 6, 0, 1, 4, 5, 3, 7] := rfl
  have step1 : afterEvent [[2], [0, 6], [1], [4], [3], [5, 7]] = [2, 6, 0, 1, 4, 3, 7, 5] := rfl
  have step2 : afterEvent [[2], [0], [6], [1], [4], [3, 5, 7]] = [2, 0, 6, 1, 4, 7, 5, 3] := rfl
  have step3 : afterEvent [[2], [0], [6], [1, 4], [3, 5, 7]] = [2, 0, 6, 4, 1, 7, 5, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked598, checked599, checked600, checked601, out602, List.append_assoc]

def out606 : List Schedule := [] ++ (out603.map ([[2], [0, 1, 6], [4], [5], [3], [7]] :: ·) ++
  out604.map ([[2], [0, 1, 6], [4, 5], [3], [7]] :: ·) ++
  out462.map ([[2], [0, 1], [6], [4], [5], [3, 7]] :: ·) ++
  out605.map ([[2], [0], [1, 6], [4], [5], [3, 7]] :: ·) ++ [])

theorem checked606 : fastSearch 4 11 [2, 0, 1, 6, 4, 5, 3, 7] = out606 := by
  rewrite [fastSearch_step, next606]
  have terminal : [2, 0, 1, 6, 4, 5, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 1, 6], [4], [5], [3], [7]] = [2, 6, 1, 0, 4, 5, 3, 7] := rfl
  have step1 : afterEvent [[2], [0, 1, 6], [4, 5], [3], [7]] = [2, 6, 1, 0, 5, 4, 3, 7] := rfl
  have step2 : afterEvent [[2], [0, 1], [6], [4], [5], [3, 7]] = [2, 1, 0, 6, 4, 5, 7, 3] := rfl
  have step3 : afterEvent [[2], [0], [1, 6], [4], [5], [3, 7]] = [2, 0, 6, 1, 4, 5, 7, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked603, checked604, checked462, checked605, out606, List.append_assoc]

def out616 : List Schedule := [] ++ (out607.map ([[0, 2, 6], [1], [4], [5], [3], [7]] :: ·) ++
  out608.map ([[0, 2, 6], [1, 4], [5], [3], [7]] :: ·) ++
  out609.map ([[0, 2, 6], [1], [4, 5], [3], [7]] :: ·) ++
  out610.map ([[0], [2], [6], [1, 4, 5], [3], [7]] :: ·) ++
  out611.map ([[0, 2, 6], [1, 4, 5], [3], [7]] :: ·) ++
  out605.map ([[0, 2], [6], [1], [4], [5], [3, 7]] :: ·) ++
  out612.map ([[0], [2, 6], [1], [4], [5], [3, 7]] :: ·) ++
  out613.map ([[0, 2], [6], [1, 4, 5], [3, 7]] :: ·) ++
  out614.map ([[0], [2, 6], [1, 4, 5], [3, 7]] :: ·) ++
  out615.map ([[0, 2, 6], [1, 4, 5], [3, 7]] :: ·) ++ [])

theorem checked616 : fastSearch 4 11 [0, 2, 6, 1, 4, 5, 3, 7] = out616 := by
  rewrite [fastSearch_step, next616]
  have terminal : [0, 2, 6, 1, 4, 5, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 6], [1], [4], [5], [3], [7]] = [6, 2, 0, 1, 4, 5, 3, 7] := rfl
  have step1 : afterEvent [[0, 2, 6], [1, 4], [5], [3], [7]] = [6, 2, 0, 4, 1, 5, 3, 7] := rfl
  have step2 : afterEvent [[0, 2, 6], [1], [4, 5], [3], [7]] = [6, 2, 0, 1, 5, 4, 3, 7] := rfl
  have step3 : afterEvent [[0], [2], [6], [1, 4, 5], [3], [7]] = [0, 2, 6, 5, 4, 1, 3, 7] := rfl
  have step4 : afterEvent [[0, 2, 6], [1, 4, 5], [3], [7]] = [6, 2, 0, 5, 4, 1, 3, 7] := rfl
  have step5 : afterEvent [[0, 2], [6], [1], [4], [5], [3, 7]] = [2, 0, 6, 1, 4, 5, 7, 3] := rfl
  have step6 : afterEvent [[0], [2, 6], [1], [4], [5], [3, 7]] = [0, 6, 2, 1, 4, 5, 7, 3] := rfl
  have step7 : afterEvent [[0, 2], [6], [1, 4, 5], [3, 7]] = [2, 0, 6, 5, 4, 1, 7, 3] := rfl
  have step8 : afterEvent [[0], [2, 6], [1, 4, 5], [3, 7]] = [0, 6, 2, 5, 4, 1, 7, 3] := rfl
  have step9 : afterEvent [[0, 2, 6], [1, 4, 5], [3, 7]] = [6, 2, 0, 5, 4, 1, 7, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked607, checked608, checked609, checked610, checked611, checked605, checked612, checked613, checked614, checked615, out616, List.append_assoc]

def out619 : List Schedule := [] ++ (out617.map ([[2], [0, 1, 6], [4], [3], [7], [5]] :: ·) ++
  out470.map ([[2], [0, 1], [6], [4], [3, 7], [5]] :: ·) ++
  out618.map ([[2], [0], [1, 6], [4], [3, 7], [5]] :: ·) ++ [])

theorem checked619 : fastSearch 4 11 [2, 0, 1, 6, 4, 3, 7, 5] = out619 := by
  rewrite [fastSearch_step, next619]
  have terminal : [2, 0, 1, 6, 4, 3, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 1, 6], [4], [3], [7], [5]] = [2, 6, 1, 0, 4, 3, 7, 5] := rfl
  have step1 : afterEvent [[2], [0, 1], [6], [4], [3, 7], [5]] = [2, 1, 0, 6, 4, 7, 3, 5] := rfl
  have step2 : afterEvent [[2], [0], [1, 6], [4], [3, 7], [5]] = [2, 0, 6, 1, 4, 7, 3, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked617, checked470, checked618, out619, List.append_assoc]

def out623 : List Schedule := [] ++ (out620.map ([[0, 2, 6], [1], [4], [3], [7], [5]] :: ·) ++
  out621.map ([[0, 2, 6], [1, 4], [3], [7], [5]] :: ·) ++
  out618.map ([[0, 2], [6], [1], [4], [3, 7], [5]] :: ·) ++
  out622.map ([[0], [2, 6], [1], [4], [3, 7], [5]] :: ·) ++ [])

theorem checked623 : fastSearch 4 11 [0, 2, 6, 1, 4, 3, 7, 5] = out623 := by
  rewrite [fastSearch_step, next623]
  have terminal : [0, 2, 6, 1, 4, 3, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 6], [1], [4], [3], [7], [5]] = [6, 2, 0, 1, 4, 3, 7, 5] := rfl
  have step1 : afterEvent [[0, 2, 6], [1, 4], [3], [7], [5]] = [6, 2, 0, 4, 1, 3, 7, 5] := rfl
  have step2 : afterEvent [[0, 2], [6], [1], [4], [3, 7], [5]] = [2, 0, 6, 1, 4, 7, 3, 5] := rfl
  have step3 : afterEvent [[0], [2, 6], [1], [4], [3, 7], [5]] = [0, 6, 2, 1, 4, 7, 3, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked620, checked621, checked618, checked622, out623, List.append_assoc]

def out626 : List Schedule := [] ++ (out602.map ([[0, 2], [1, 6], [4], [3], [5], [7]] :: ·) ++
  out606.map ([[0, 2], [1], [6], [4], [3, 5], [7]] :: ·) ++
  out616.map ([[0], [2], [1, 6], [4], [3, 5], [7]] :: ·) ++
  out619.map ([[0, 2], [1], [6], [4], [3], [5, 7]] :: ·) ++
  out623.map ([[0], [2], [1, 6], [4], [3], [5, 7]] :: ·) ++
  out624.map ([[0], [2], [1], [6], [4], [3, 5, 7]] :: ·) ++
  out625.map ([[0, 2], [1, 6], [4], [3, 5, 7]] :: ·) ++ [])

theorem checked626 : fastSearch 4 12 [0, 2, 1, 6, 4, 3, 5, 7] = out626 := by
  rewrite [fastSearch_step, next626]
  have terminal : [0, 2, 1, 6, 4, 3, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2], [1, 6], [4], [3], [5], [7]] = [2, 0, 6, 1, 4, 3, 5, 7] := rfl
  have step1 : afterEvent [[0, 2], [1], [6], [4], [3, 5], [7]] = [2, 0, 1, 6, 4, 5, 3, 7] := rfl
  have step2 : afterEvent [[0], [2], [1, 6], [4], [3, 5], [7]] = [0, 2, 6, 1, 4, 5, 3, 7] := rfl
  have step3 : afterEvent [[0, 2], [1], [6], [4], [3], [5, 7]] = [2, 0, 1, 6, 4, 3, 7, 5] := rfl
  have step4 : afterEvent [[0], [2], [1, 6], [4], [3], [5, 7]] = [0, 2, 6, 1, 4, 3, 7, 5] := rfl
  have step5 : afterEvent [[0], [2], [1], [6], [4], [3, 5, 7]] = [0, 2, 1, 6, 4, 7, 5, 3] := rfl
  have step6 : afterEvent [[0, 2], [1, 6], [4], [3, 5, 7]] = [2, 0, 6, 1, 4, 7, 5, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked602, checked606, checked616, checked619, checked623, checked624, checked625, out626, List.append_assoc]

def out635 : List Schedule := [] ++ (out15.map ([[2], [0, 1, 3], [4], [6], [7], [5]] :: ·) ++
  out628.map ([[2], [0, 1, 3], [4, 6], [7], [5]] :: ·) ++
  out619.map ([[2], [0], [1], [3, 4, 6], [7], [5]] :: ·) ++
  out629.map ([[2], [0, 1, 3, 4, 6], [7], [5]] :: ·) ++
  out500.map ([[2], [0, 1], [3], [4], [6, 7], [5]] :: ·) ++
  out630.map ([[2], [0], [1, 3], [4], [6, 7], [5]] :: ·) ++
  out631.map ([[2], [0, 1, 3, 4], [6, 7], [5]] :: ·) ++
  out632.map ([[2], [0, 1, 3], [4, 6, 7], [5]] :: ·) ++
  out515.map ([[2], [0, 1], [3, 4, 6, 7], [5]] :: ·) ++
  out633.map ([[2], [0], [1, 3, 4, 6, 7], [5]] :: ·) ++
  out634.map ([[2], [0, 1, 3, 4, 6, 7], [5]] :: ·) ++ [])

theorem checked635 : fastSearch 4 12 [2, 0, 1, 3, 4, 6, 7, 5] = out635 := by
  rewrite [fastSearch_step, next635]
  have terminal : [2, 0, 1, 3, 4, 6, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 1, 3], [4], [6], [7], [5]] = [2, 3, 1, 0, 4, 6, 7, 5] := rfl
  have step1 : afterEvent [[2], [0, 1, 3], [4, 6], [7], [5]] = [2, 3, 1, 0, 6, 4, 7, 5] := rfl
  have step2 : afterEvent [[2], [0], [1], [3, 4, 6], [7], [5]] = [2, 0, 1, 6, 4, 3, 7, 5] := rfl
  have step3 : afterEvent [[2], [0, 1, 3, 4, 6], [7], [5]] = [2, 6, 4, 3, 1, 0, 7, 5] := rfl
  have step4 : afterEvent [[2], [0, 1], [3], [4], [6, 7], [5]] = [2, 1, 0, 3, 4, 7, 6, 5] := rfl
  have step5 : afterEvent [[2], [0], [1, 3], [4], [6, 7], [5]] = [2, 0, 3, 1, 4, 7, 6, 5] := rfl
  have step6 : afterEvent [[2], [0, 1, 3, 4], [6, 7], [5]] = [2, 4, 3, 1, 0, 7, 6, 5] := rfl
  have step7 : afterEvent [[2], [0, 1, 3], [4, 6, 7], [5]] = [2, 3, 1, 0, 7, 6, 4, 5] := rfl
  have step8 : afterEvent [[2], [0, 1], [3, 4, 6, 7], [5]] = [2, 1, 0, 7, 6, 4, 3, 5] := rfl
  have step9 : afterEvent [[2], [0], [1, 3, 4, 6, 7], [5]] = [2, 0, 7, 6, 4, 3, 1, 5] := rfl
  have step10 : afterEvent [[2], [0, 1, 3, 4, 6, 7], [5]] = [2, 7, 6, 4, 3, 1, 0, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked15, checked628, checked619, checked629, checked500, checked630, checked631, checked632, checked515, checked633, checked634, out635, List.append_assoc]

def out642 : List Schedule := [] ++ (out203.map ([[0, 2, 3], [6], [4], [1], [7], [5]] :: ·) ++
  out570.map ([[0, 2], [3, 6], [4], [1], [7], [5]] :: ·) ++
  out638.map ([[0], [2, 3, 6], [4], [1], [7], [5]] :: ·) ++
  out639.map ([[0, 2], [3], [6], [4], [1, 7], [5]] :: ·) ++
  out640.map ([[0], [2, 3], [6], [4], [1, 7], [5]] :: ·) ++
  out641.map ([[0], [2], [3, 6], [4], [1, 7], [5]] :: ·) ++ [])

theorem checked642 : fastSearch 4 11 [0, 2, 3, 6, 4, 1, 7, 5] = out642 := by
  rewrite [fastSearch_step, next642]
  have terminal : [0, 2, 3, 6, 4, 1, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 3], [6], [4], [1], [7], [5]] = [3, 2, 0, 6, 4, 1, 7, 5] := rfl
  have step1 : afterEvent [[0, 2], [3, 6], [4], [1], [7], [5]] = [2, 0, 6, 3, 4, 1, 7, 5] := rfl
  have step2 : afterEvent [[0], [2, 3, 6], [4], [1], [7], [5]] = [0, 6, 3, 2, 4, 1, 7, 5] := rfl
  have step3 : afterEvent [[0, 2], [3], [6], [4], [1, 7], [5]] = [2, 0, 3, 6, 4, 7, 1, 5] := rfl
  have step4 : afterEvent [[0], [2, 3], [6], [4], [1, 7], [5]] = [0, 3, 2, 6, 4, 7, 1, 5] := rfl
  have step5 : afterEvent [[0], [2], [3, 6], [4], [1, 7], [5]] = [0, 2, 6, 3, 4, 7, 1, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5]
  simp only [checked203, checked570, checked638, checked639, checked640, checked641, out642, List.append_assoc]

def out648 : List Schedule := [] ++ (out208.map ([[0, 2, 3], [1], [4], [6], [7], [5]] :: ·) ++
  out636.map ([[0, 2, 3], [1, 4], [6], [7], [5]] :: ·) ++
  out637.map ([[0, 2, 3], [1], [4, 6], [7], [5]] :: ·) ++
  out642.map ([[0], [2], [3], [1, 4, 6], [7], [5]] :: ·) ++
  out209.map ([[0, 2, 3], [1, 4, 6], [7], [5]] :: ·) ++
  out630.map ([[0, 2], [3], [1], [4], [6, 7], [5]] :: ·) ++
  out643.map ([[0], [2, 3], [1], [4], [6, 7], [5]] :: ·) ++
  out644.map ([[0, 2, 3], [1], [4, 6, 7], [5]] :: ·) ++
  out645.map ([[0, 2], [3], [1, 4, 6, 7], [5]] :: ·) ++
  out646.map ([[0], [2, 3], [1, 4, 6, 7], [5]] :: ·) ++
  out647.map ([[0, 2, 3], [1, 4, 6, 7], [5]] :: ·) ++ [])

theorem checked648 : fastSearch 4 12 [0, 2, 3, 1, 4, 6, 7, 5] = out648 := by
  rewrite [fastSearch_step, next648]
  have terminal : [0, 2, 3, 1, 4, 6, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 3], [1], [4], [6], [7], [5]] = [3, 2, 0, 1, 4, 6, 7, 5] := rfl
  have step1 : afterEvent [[0, 2, 3], [1, 4], [6], [7], [5]] = [3, 2, 0, 4, 1, 6, 7, 5] := rfl
  have step2 : afterEvent [[0, 2, 3], [1], [4, 6], [7], [5]] = [3, 2, 0, 1, 6, 4, 7, 5] := rfl
  have step3 : afterEvent [[0], [2], [3], [1, 4, 6], [7], [5]] = [0, 2, 3, 6, 4, 1, 7, 5] := rfl
  have step4 : afterEvent [[0, 2, 3], [1, 4, 6], [7], [5]] = [3, 2, 0, 6, 4, 1, 7, 5] := rfl
  have step5 : afterEvent [[0, 2], [3], [1], [4], [6, 7], [5]] = [2, 0, 3, 1, 4, 7, 6, 5] := rfl
  have step6 : afterEvent [[0], [2, 3], [1], [4], [6, 7], [5]] = [0, 3, 2, 1, 4, 7, 6, 5] := rfl
  have step7 : afterEvent [[0, 2, 3], [1], [4, 6, 7], [5]] = [3, 2, 0, 1, 7, 6, 4, 5] := rfl
  have step8 : afterEvent [[0, 2], [3], [1, 4, 6, 7], [5]] = [2, 0, 3, 7, 6, 4, 1, 5] := rfl
  have step9 : afterEvent [[0], [2, 3], [1, 4, 6, 7], [5]] = [0, 3, 2, 7, 6, 4, 1, 5] := rfl
  have step10 : afterEvent [[0, 2, 3], [1, 4, 6, 7], [5]] = [3, 2, 0, 7, 6, 4, 1, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked208, checked636, checked637, checked642, checked209, checked630, checked643, checked644, checked645, checked646, checked647, out648, List.append_assoc]

def out653 : List Schedule := [] ++ (out650.map ([[2, 3], [0, 6], [1], [4], [7], [5]] :: ·) ++
  out651.map ([[2], [3], [0], [6], [1, 4, 7], [5]] :: ·) ++
  out652.map ([[2, 3], [0, 6], [1, 4, 7], [5]] :: ·) ++ [])

theorem checked653 : fastSearch 4 11 [2, 3, 0, 6, 1, 4, 7, 5] = out653 := by
  rewrite [fastSearch_step, next653]
  have terminal : [2, 3, 0, 6, 1, 4, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2, 3], [0, 6], [1], [4], [7], [5]] = [3, 2, 6, 0, 1, 4, 7, 5] := rfl
  have step1 : afterEvent [[2], [3], [0], [6], [1, 4, 7], [5]] = [2, 3, 0, 6, 7, 4, 1, 5] := rfl
  have step2 : afterEvent [[2, 3], [0, 6], [1, 4, 7], [5]] = [3, 2, 6, 0, 7, 4, 1, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked650, checked651, checked652, out653, List.append_assoc]

def out654 : List Schedule := [] ++ (out653.map ([[2], [0, 3], [1, 6], [4], [7], [5]] :: ·) ++ [])

theorem checked654 : fastSearch 4 12 [2, 0, 3, 1, 6, 4, 7, 5] = out654 := by
  rewrite [fastSearch_step, next654]
  have terminal : [2, 0, 3, 1, 6, 4, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 3], [1, 6], [4], [7], [5]] = [2, 3, 0, 6, 1, 4, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0]
  simp only [checked653, out654, List.append_assoc]

def out657 : List Schedule := [] ++ (out655.map ([[2], [0, 1, 6], [4], [3], [7], [5]] :: ·) ++
  out533.map ([[2], [0, 1], [6], [4], [3, 7], [5]] :: ·) ++
  out656.map ([[2], [0], [1, 6], [4], [3, 7], [5]] :: ·) ++ [])

theorem checked657 : fastSearch 4 12 [2, 0, 1, 6, 4, 3, 7, 5] = out657 := by
  rewrite [fastSearch_step, next657]
  have terminal : [2, 0, 1, 6, 4, 3, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 1, 6], [4], [3], [7], [5]] = [2, 6, 1, 0, 4, 3, 7, 5] := rfl
  have step1 : afterEvent [[2], [0, 1], [6], [4], [3, 7], [5]] = [2, 1, 0, 6, 4, 7, 3, 5] := rfl
  have step2 : afterEvent [[2], [0], [1, 6], [4], [3, 7], [5]] = [2, 0, 6, 1, 4, 7, 3, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked655, checked533, checked656, out657, List.append_assoc]

def out660 : List Schedule := [] ++ (out597.map ([[0, 2], [1, 3], [4], [6], [5], [7]] :: ·) ++
  out626.map ([[0], [2], [1], [3, 4, 6], [5], [7]] :: ·) ++
  out627.map ([[0, 2], [1, 3, 4, 6], [5], [7]] :: ·) ++
  out635.map ([[0, 2], [1], [3], [4], [6], [5, 7]] :: ·) ++
  out648.map ([[0], [2], [1, 3], [4], [6], [5, 7]] :: ·) ++
  out649.map ([[0, 2], [1, 3, 4], [6], [5, 7]] :: ·) ++
  out654.map ([[0, 2], [1, 3], [4, 6], [5, 7]] :: ·) ++
  out657.map ([[0, 2], [1], [3, 4, 6], [5, 7]] :: ·) ++
  out658.map ([[0], [2], [1, 3, 4, 6], [5, 7]] :: ·) ++
  out659.map ([[0, 2], [1, 3, 4, 6], [5, 7]] :: ·) ++ [])

theorem checked660 : fastSearch 4 13 [0, 2, 1, 3, 4, 6, 5, 7] = out660 := by
  rewrite [fastSearch_step, next660]
  have terminal : [0, 2, 1, 3, 4, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2], [1, 3], [4], [6], [5], [7]] = [2, 0, 3, 1, 4, 6, 5, 7] := rfl
  have step1 : afterEvent [[0], [2], [1], [3, 4, 6], [5], [7]] = [0, 2, 1, 6, 4, 3, 5, 7] := rfl
  have step2 : afterEvent [[0, 2], [1, 3, 4, 6], [5], [7]] = [2, 0, 6, 4, 3, 1, 5, 7] := rfl
  have step3 : afterEvent [[0, 2], [1], [3], [4], [6], [5, 7]] = [2, 0, 1, 3, 4, 6, 7, 5] := rfl
  have step4 : afterEvent [[0], [2], [1, 3], [4], [6], [5, 7]] = [0, 2, 3, 1, 4, 6, 7, 5] := rfl
  have step5 : afterEvent [[0, 2], [1, 3, 4], [6], [5, 7]] = [2, 0, 4, 3, 1, 6, 7, 5] := rfl
  have step6 : afterEvent [[0, 2], [1, 3], [4, 6], [5, 7]] = [2, 0, 3, 1, 6, 4, 7, 5] := rfl
  have step7 : afterEvent [[0, 2], [1], [3, 4, 6], [5, 7]] = [2, 0, 1, 6, 4, 3, 7, 5] := rfl
  have step8 : afterEvent [[0], [2], [1, 3, 4, 6], [5, 7]] = [0, 2, 6, 4, 3, 1, 7, 5] := rfl
  have step9 : afterEvent [[0, 2], [1, 3, 4, 6], [5, 7]] = [2, 0, 6, 4, 3, 1, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked597, checked626, checked627, checked635, checked648, checked649, checked654, checked657, checked658, checked659, out660, List.append_assoc]

def out662 : List Schedule := [] ++ (out661.map ([[3], [1], [0], [2, 4, 6], [5], [7]] :: ·) ++
  out450.map ([[3], [1], [0, 2], [4], [6], [5, 7]] :: ·) ++
  out121.map ([[3], [1], [0, 2, 4, 6], [5, 7]] :: ·) ++ [])

theorem checked662 : fastSearch 4 12 [3, 1, 0, 2, 4, 6, 5, 7] = out662 := by
  rewrite [fastSearch_step, next662]
  have terminal : [3, 1, 0, 2, 4, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [1], [0], [2, 4, 6], [5], [7]] = [3, 1, 0, 6, 4, 2, 5, 7] := rfl
  have step1 : afterEvent [[3], [1], [0, 2], [4], [6], [5, 7]] = [3, 1, 2, 0, 4, 6, 7, 5] := rfl
  have step2 : afterEvent [[3], [1], [0, 2, 4, 6], [5, 7]] = [3, 1, 6, 4, 2, 0, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked661, checked450, checked121, out662, List.append_assoc]

def out668 : List Schedule := [] ++ (out664.map ([[3], [1], [0, 2, 6], [4], [5], [7]] :: ·) ++
  out665.map ([[3], [1], [0, 2, 6], [4, 5], [7]] :: ·) ++
  out118.map ([[3], [1], [0, 2], [6], [4], [5, 7]] :: ·) ++
  out666.map ([[3], [1], [0], [2, 6], [4], [5, 7]] :: ·) ++
  out667.map ([[3], [1], [0, 2, 6], [4, 5, 7]] :: ·) ++ [])

theorem checked668 : fastSearch 4 12 [3, 1, 0, 2, 6, 4, 5, 7] = out668 := by
  rewrite [fastSearch_step, next668]
  have terminal : [3, 1, 0, 2, 6, 4, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [1], [0, 2, 6], [4], [5], [7]] = [3, 1, 6, 2, 0, 4, 5, 7] := rfl
  have step1 : afterEvent [[3], [1], [0, 2, 6], [4, 5], [7]] = [3, 1, 6, 2, 0, 5, 4, 7] := rfl
  have step2 : afterEvent [[3], [1], [0, 2], [6], [4], [5, 7]] = [3, 1, 2, 0, 6, 4, 7, 5] := rfl
  have step3 : afterEvent [[3], [1], [0], [2, 6], [4], [5, 7]] = [3, 1, 0, 6, 2, 4, 7, 5] := rfl
  have step4 : afterEvent [[3], [1], [0, 2, 6], [4, 5, 7]] = [3, 1, 6, 2, 0, 7, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4]
  simp only [checked664, checked665, checked118, checked666, checked667, out668, List.append_assoc]

def out673 : List Schedule := [] ++ (out669.map ([[1], [0, 6], [3], [4], [2, 5], [7]] :: ·) ++
  out670.map ([[1], [0, 6], [3], [4], [2], [5, 7]] :: ·) ++
  out671.map ([[1], [0], [6], [3], [4], [2, 5, 7]] :: ·) ++
  out672.map ([[1], [0], [6], [3, 4], [2, 5, 7]] :: ·) ++ [])

theorem checked673 : fastSearch 4 11 [1, 0, 6, 3, 4, 2, 5, 7] = out673 := by
  rewrite [fastSearch_step, next673]
  have terminal : [1, 0, 6, 3, 4, 2, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 6], [3], [4], [2, 5], [7]] = [1, 6, 0, 3, 4, 5, 2, 7] := rfl
  have step1 : afterEvent [[1], [0, 6], [3], [4], [2], [5, 7]] = [1, 6, 0, 3, 4, 2, 7, 5] := rfl
  have step2 : afterEvent [[1], [0], [6], [3], [4], [2, 5, 7]] = [1, 0, 6, 3, 4, 7, 5, 2] := rfl
  have step3 : afterEvent [[1], [0], [6], [3, 4], [2, 5, 7]] = [1, 0, 6, 4, 3, 7, 5, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked669, checked670, checked671, checked672, out673, List.append_assoc]

def out678 : List Schedule := [] ++ (out674.map ([[0, 6], [3], [1], [4], [2, 5], [7]] :: ·) ++
  out675.map ([[0, 6], [3], [1], [4], [2], [5, 7]] :: ·) ++
  out676.map ([[0], [6], [3], [1], [4], [2, 5, 7]] :: ·) ++
  out677.map ([[0], [6], [3], [1, 4], [2, 5, 7]] :: ·) ++ [])

theorem checked678 : fastSearch 4 11 [0, 6, 3, 1, 4, 2, 5, 7] = out678 := by
  rewrite [fastSearch_step, next678]
  have terminal : [0, 6, 3, 1, 4, 2, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 6], [3], [1], [4], [2, 5], [7]] = [6, 0, 3, 1, 4, 5, 2, 7] := rfl
  have step1 : afterEvent [[0, 6], [3], [1], [4], [2], [5, 7]] = [6, 0, 3, 1, 4, 2, 7, 5] := rfl
  have step2 : afterEvent [[0], [6], [3], [1], [4], [2, 5, 7]] = [0, 6, 3, 1, 4, 7, 5, 2] := rfl
  have step3 : afterEvent [[0], [6], [3], [1, 4], [2, 5, 7]] = [0, 6, 3, 4, 1, 7, 5, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked674, checked675, checked676, checked677, out678, List.append_assoc]

def out683 : List Schedule := [] ++ (out679.map ([[1], [0, 3, 6], [4], [5], [2], [7]] :: ·) ++
  out680.map ([[1], [0, 3, 6], [4, 5], [2], [7]] :: ·) ++
  out681.map ([[1], [0, 3], [6], [4], [5], [2, 7]] :: ·) ++
  out682.map ([[1], [0], [3, 6], [4], [5], [2, 7]] :: ·) ++ [])

theorem checked683 : fastSearch 4 11 [1, 0, 3, 6, 4, 5, 2, 7] = out683 := by
  rewrite [fastSearch_step, next683]
  have terminal : [1, 0, 3, 6, 4, 5, 2, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 3, 6], [4], [5], [2], [7]] = [1, 6, 3, 0, 4, 5, 2, 7] := rfl
  have step1 : afterEvent [[1], [0, 3, 6], [4, 5], [2], [7]] = [1, 6, 3, 0, 5, 4, 2, 7] := rfl
  have step2 : afterEvent [[1], [0, 3], [6], [4], [5], [2, 7]] = [1, 3, 0, 6, 4, 5, 7, 2] := rfl
  have step3 : afterEvent [[1], [0], [3, 6], [4], [5], [2, 7]] = [1, 0, 6, 3, 4, 5, 7, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked679, checked680, checked681, checked682, out683, List.append_assoc]

def out687 : List Schedule := [] ++ (out684.map ([[3], [0], [6], [1, 4, 5], [2], [7]] :: ·) ++
  out685.map ([[3], [0, 6], [1], [4], [5], [2, 7]] :: ·) ++
  out686.map ([[3], [0, 6], [1, 4, 5], [2, 7]] :: ·) ++ [])

theorem checked687 : fastSearch 4 10 [3, 0, 6, 1, 4, 5, 2, 7] = out687 := by
  rewrite [fastSearch_step, next687]
  have terminal : [3, 0, 6, 1, 4, 5, 2, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [0], [6], [1, 4, 5], [2], [7]] = [3, 0, 6, 5, 4, 1, 2, 7] := rfl
  have step1 : afterEvent [[3], [0, 6], [1], [4], [5], [2, 7]] = [3, 6, 0, 1, 4, 5, 7, 2] := rfl
  have step2 : afterEvent [[3], [0, 6], [1, 4, 5], [2, 7]] = [3, 6, 0, 5, 4, 1, 7, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked684, checked685, checked686, out687, List.append_assoc]

end MarkedDeterminantCoverage4
