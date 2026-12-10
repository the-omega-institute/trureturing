/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/Paths/Part03
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/Paths/Part03.checked498
   digest: Combine exact sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.Paths.Part02

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0

attribute [local irreducible] fastSearch

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out498 : List Schedule := [] ++ (out496.map ([[2], [1, 4], [0, 7], [3], [6], [5]] :: ·) ++
  out287.map ([[2], [1, 4], [0], [7], [3, 6], [5]] :: ·) ++
  out497.map ([[2], [1], [4], [0, 7], [3, 6], [5]] :: ·) ++ [])

theorem checked498 : fastSearch 2 11 [2, 1, 4, 0, 7, 3, 6, 5] = out498 := by
  rewrite [fastSearch_step, next498]
  have terminal : [2, 1, 4, 0, 7, 3, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 4], [0, 7], [3], [6], [5]] = [2, 4, 1, 7, 0, 3, 6, 5] := rfl
  have step1 : afterEvent [[2], [1, 4], [0], [7], [3, 6], [5]] = [2, 4, 1, 0, 7, 6, 3, 5] := rfl
  have step2 : afterEvent [[2], [1], [4], [0, 7], [3, 6], [5]] = [2, 1, 4, 7, 0, 6, 3, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked496, checked287, checked497, out498, List.append_assoc]

def out500 : List Schedule := [] ++ (out493.map ([[2], [1, 4], [0, 3], [7], [5], [6]] :: ·) ++
  out494.map ([[2], [1, 4], [0], [3, 7], [5], [6]] :: ·) ++
  out495.map ([[2], [1], [4], [0, 3, 7], [5], [6]] :: ·) ++
  out346.map ([[2], [1, 4], [0], [3], [7], [5, 6]] :: ·) ++
  out347.map ([[2], [1], [4], [0, 3], [7], [5, 6]] :: ·) ++
  out498.map ([[2], [1], [4], [0], [3, 7], [5, 6]] :: ·) ++
  out499.map ([[2], [1, 4], [0, 3, 7], [5, 6]] :: ·) ++ [])

theorem checked500 : fastSearch 2 12 [2, 1, 4, 0, 3, 7, 5, 6] = out500 := by
  rewrite [fastSearch_step, next500]
  have terminal : [2, 1, 4, 0, 3, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 4], [0, 3], [7], [5], [6]] = [2, 4, 1, 3, 0, 7, 5, 6] := rfl
  have step1 : afterEvent [[2], [1, 4], [0], [3, 7], [5], [6]] = [2, 4, 1, 0, 7, 3, 5, 6] := rfl
  have step2 : afterEvent [[2], [1], [4], [0, 3, 7], [5], [6]] = [2, 1, 4, 7, 3, 0, 5, 6] := rfl
  have step3 : afterEvent [[2], [1, 4], [0], [3], [7], [5, 6]] = [2, 4, 1, 0, 3, 7, 6, 5] := rfl
  have step4 : afterEvent [[2], [1], [4], [0, 3], [7], [5, 6]] = [2, 1, 4, 3, 0, 7, 6, 5] := rfl
  have step5 : afterEvent [[2], [1], [4], [0], [3, 7], [5, 6]] = [2, 1, 4, 0, 7, 3, 6, 5] := rfl
  have step6 : afterEvent [[2], [1, 4], [0, 3, 7], [5, 6]] = [2, 4, 1, 7, 3, 0, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked493, checked494, checked495, checked346, checked347, checked498, checked499, out500, List.append_assoc]

def out501 : List Schedule := [] ++ (out492.map ([[2], [1], [0, 4], [3, 5], [7], [6]] :: ·) ++
  out500.map ([[2], [1], [0, 4], [3], [5, 7], [6]] :: ·) ++
  out473.map ([[2], [1], [0], [4], [3, 5, 7], [6]] :: ·) ++ [])

theorem checked501 : fastSearch 2 13 [2, 1, 0, 4, 3, 5, 7, 6] = out501 := by
  rewrite [fastSearch_step, next501]
  have terminal : [2, 1, 0, 4, 3, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0, 4], [3, 5], [7], [6]] = [2, 1, 4, 0, 5, 3, 7, 6] := rfl
  have step1 : afterEvent [[2], [1], [0, 4], [3], [5, 7], [6]] = [2, 1, 4, 0, 3, 7, 5, 6] := rfl
  have step2 : afterEvent [[2], [1], [0], [4], [3, 5, 7], [6]] = [2, 1, 0, 4, 7, 5, 3, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked492, checked500, checked473, out501, List.append_assoc]

def out516 : List Schedule := [] ++ (out506.map ([[1], [0, 2, 3], [5], [7], [4], [6]] :: ·) ++
  out507.map ([[1], [0], [2], [3, 5, 7], [4], [6]] :: ·) ++
  out508.map ([[1], [0, 2], [3, 5, 7], [4], [6]] :: ·) ++
  out509.map ([[1], [0, 2, 3, 5, 7], [4], [6]] :: ·) ++
  out510.map ([[1], [0], [2], [3, 5], [7], [4, 6]] :: ·) ++
  out511.map ([[1], [0, 2, 3, 5], [7], [4, 6]] :: ·) ++
  out512.map ([[1], [0], [2], [3], [5, 7], [4, 6]] :: ·) ++
  out513.map ([[1], [0, 2, 3], [5, 7], [4, 6]] :: ·) ++
  out514.map ([[1], [0], [2, 3, 5, 7], [4, 6]] :: ·) ++
  out515.map ([[1], [0, 2, 3, 5, 7], [4, 6]] :: ·) ++ [])

theorem checked516 : fastSearch 2 12 [1, 0, 2, 3, 5, 7, 4, 6] = out516 := by
  rewrite [fastSearch_step, next516]
  have terminal : [1, 0, 2, 3, 5, 7, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 3], [5], [7], [4], [6]] = [1, 3, 2, 0, 5, 7, 4, 6] := rfl
  have step1 : afterEvent [[1], [0], [2], [3, 5, 7], [4], [6]] = [1, 0, 2, 7, 5, 3, 4, 6] := rfl
  have step2 : afterEvent [[1], [0, 2], [3, 5, 7], [4], [6]] = [1, 2, 0, 7, 5, 3, 4, 6] := rfl
  have step3 : afterEvent [[1], [0, 2, 3, 5, 7], [4], [6]] = [1, 7, 5, 3, 2, 0, 4, 6] := rfl
  have step4 : afterEvent [[1], [0], [2], [3, 5], [7], [4, 6]] = [1, 0, 2, 5, 3, 7, 6, 4] := rfl
  have step5 : afterEvent [[1], [0, 2, 3, 5], [7], [4, 6]] = [1, 5, 3, 2, 0, 7, 6, 4] := rfl
  have step6 : afterEvent [[1], [0], [2], [3], [5, 7], [4, 6]] = [1, 0, 2, 3, 7, 5, 6, 4] := rfl
  have step7 : afterEvent [[1], [0, 2, 3], [5, 7], [4, 6]] = [1, 3, 2, 0, 7, 5, 6, 4] := rfl
  have step8 : afterEvent [[1], [0], [2, 3, 5, 7], [4, 6]] = [1, 0, 7, 5, 3, 2, 6, 4] := rfl
  have step9 : afterEvent [[1], [0, 2, 3, 5, 7], [4, 6]] = [1, 7, 5, 3, 2, 0, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked506, checked507, checked508, checked509, checked510, checked511, checked512, checked513, checked514, checked515, out516, List.append_assoc]

def out525 : List Schedule := [] ++ (out518.map ([[0, 5], [2], [1, 3], [7], [4], [6]] :: ·) ++
  out519.map ([[0, 5], [2], [1], [3, 7], [4], [6]] :: ·) ++
  out520.map ([[0], [5], [2], [1, 3, 7], [4], [6]] :: ·) ++
  out521.map ([[0, 5], [2], [1], [3], [7], [4, 6]] :: ·) ++
  out522.map ([[0], [5], [2], [1, 3], [7], [4, 6]] :: ·) ++
  out523.map ([[0], [5], [2], [1], [3, 7], [4, 6]] :: ·) ++
  out524.map ([[0, 5], [2], [1, 3, 7], [4, 6]] :: ·) ++ [])

theorem checked525 : fastSearch 2 11 [0, 5, 2, 1, 3, 7, 4, 6] = out525 := by
  rewrite [fastSearch_step, next525]
  have terminal : [0, 5, 2, 1, 3, 7, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 5], [2], [1, 3], [7], [4], [6]] = [5, 0, 2, 3, 1, 7, 4, 6] := rfl
  have step1 : afterEvent [[0, 5], [2], [1], [3, 7], [4], [6]] = [5, 0, 2, 1, 7, 3, 4, 6] := rfl
  have step2 : afterEvent [[0], [5], [2], [1, 3, 7], [4], [6]] = [0, 5, 2, 7, 3, 1, 4, 6] := rfl
  have step3 : afterEvent [[0, 5], [2], [1], [3], [7], [4, 6]] = [5, 0, 2, 1, 3, 7, 6, 4] := rfl
  have step4 : afterEvent [[0], [5], [2], [1, 3], [7], [4, 6]] = [0, 5, 2, 3, 1, 7, 6, 4] := rfl
  have step5 : afterEvent [[0], [5], [2], [1], [3, 7], [4, 6]] = [0, 5, 2, 1, 7, 3, 6, 4] := rfl
  have step6 : afterEvent [[0, 5], [2], [1, 3, 7], [4, 6]] = [5, 0, 2, 7, 3, 1, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked518, checked519, checked520, checked521, checked522, checked523, checked524, out525, List.append_assoc]

def out533 : List Schedule := [] ++ (out526.map ([[1, 5], [2], [0, 7], [3], [4], [6]] :: ·) ++
  out527.map ([[1, 5], [2], [0], [7], [3, 4], [6]] :: ·) ++
  out528.map ([[1], [5], [2], [0, 7], [3, 4], [6]] :: ·) ++
  out529.map ([[1, 5], [2], [0], [7], [3], [4, 6]] :: ·) ++
  out530.map ([[1], [5], [2], [0, 7], [3], [4, 6]] :: ·) ++
  out531.map ([[1], [5], [2], [0], [7], [3, 4, 6]] :: ·) ++
  out532.map ([[1, 5], [2], [0, 7], [3, 4, 6]] :: ·) ++ [])

theorem checked533 : fastSearch 2 10 [1, 5, 2, 0, 7, 3, 4, 6] = out533 := by
  rewrite [fastSearch_step, next533]
  have terminal : [1, 5, 2, 0, 7, 3, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 5], [2], [0, 7], [3], [4], [6]] = [5, 1, 2, 7, 0, 3, 4, 6] := rfl
  have step1 : afterEvent [[1, 5], [2], [0], [7], [3, 4], [6]] = [5, 1, 2, 0, 7, 4, 3, 6] := rfl
  have step2 : afterEvent [[1], [5], [2], [0, 7], [3, 4], [6]] = [1, 5, 2, 7, 0, 4, 3, 6] := rfl
  have step3 : afterEvent [[1, 5], [2], [0], [7], [3], [4, 6]] = [5, 1, 2, 0, 7, 3, 6, 4] := rfl
  have step4 : afterEvent [[1], [5], [2], [0, 7], [3], [4, 6]] = [1, 5, 2, 7, 0, 3, 6, 4] := rfl
  have step5 : afterEvent [[1], [5], [2], [0], [7], [3, 4, 6]] = [1, 5, 2, 0, 7, 6, 4, 3] := rfl
  have step6 : afterEvent [[1, 5], [2], [0, 7], [3, 4, 6]] = [5, 1, 2, 7, 0, 6, 4, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked526, checked527, checked528, checked529, checked530, checked531, checked532, out533, List.append_assoc]

def out544 : List Schedule := [] ++ (out533.map ([[1], [0, 2, 5], [7], [3], [4], [6]] :: ·) ++
  out534.map ([[1], [0], [2], [5, 7], [3, 4], [6]] :: ·) ++
  out535.map ([[1], [0, 2, 5, 7], [3, 4], [6]] :: ·) ++
  out536.map ([[1], [0], [2], [5, 7], [3], [4, 6]] :: ·) ++
  out537.map ([[1], [0, 2, 5, 7], [3], [4, 6]] :: ·) ++
  out538.map ([[1], [0], [2], [5], [7], [3, 4, 6]] :: ·) ++
  out539.map ([[1], [0, 2], [5], [7], [3, 4, 6]] :: ·) ++
  out540.map ([[1], [0], [2, 5], [7], [3, 4, 6]] :: ·) ++
  out541.map ([[1], [0, 2, 5], [7], [3, 4, 6]] :: ·) ++
  out542.map ([[1], [0], [2, 5, 7], [3, 4, 6]] :: ·) ++
  out543.map ([[1], [0, 2, 5, 7], [3, 4, 6]] :: ·) ++ [])

theorem checked544 : fastSearch 2 11 [1, 0, 2, 5, 7, 3, 4, 6] = out544 := by
  rewrite [fastSearch_step, next544]
  have terminal : [1, 0, 2, 5, 7, 3, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 5], [7], [3], [4], [6]] = [1, 5, 2, 0, 7, 3, 4, 6] := rfl
  have step1 : afterEvent [[1], [0], [2], [5, 7], [3, 4], [6]] = [1, 0, 2, 7, 5, 4, 3, 6] := rfl
  have step2 : afterEvent [[1], [0, 2, 5, 7], [3, 4], [6]] = [1, 7, 5, 2, 0, 4, 3, 6] := rfl
  have step3 : afterEvent [[1], [0], [2], [5, 7], [3], [4, 6]] = [1, 0, 2, 7, 5, 3, 6, 4] := rfl
  have step4 : afterEvent [[1], [0, 2, 5, 7], [3], [4, 6]] = [1, 7, 5, 2, 0, 3, 6, 4] := rfl
  have step5 : afterEvent [[1], [0], [2], [5], [7], [3, 4, 6]] = [1, 0, 2, 5, 7, 6, 4, 3] := rfl
  have step6 : afterEvent [[1], [0, 2], [5], [7], [3, 4, 6]] = [1, 2, 0, 5, 7, 6, 4, 3] := rfl
  have step7 : afterEvent [[1], [0], [2, 5], [7], [3, 4, 6]] = [1, 0, 5, 2, 7, 6, 4, 3] := rfl
  have step8 : afterEvent [[1], [0, 2, 5], [7], [3, 4, 6]] = [1, 5, 2, 0, 7, 6, 4, 3] := rfl
  have step9 : afterEvent [[1], [0], [2, 5, 7], [3, 4, 6]] = [1, 0, 7, 5, 2, 6, 4, 3] := rfl
  have step10 : afterEvent [[1], [0, 2, 5, 7], [3, 4, 6]] = [1, 7, 5, 2, 0, 6, 4, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked533, checked534, checked535, checked536, checked537, checked538, checked539, checked540, checked541, checked542, checked543, out544, List.append_assoc]

def out555 : List Schedule := [] ++ (out523.map ([[0], [1, 2, 5], [7], [3], [6], [4]] :: ·) ++
  out536.map ([[0, 1], [2], [5, 7], [3], [6], [4]] :: ·) ++
  out547.map ([[0, 1, 2, 5, 7], [3], [6], [4]] :: ·) ++
  out548.map ([[0, 1], [2], [5], [7], [3, 6], [4]] :: ·) ++
  out549.map ([[0, 1, 2, 5], [7], [3, 6], [4]] :: ·) ++
  out550.map ([[0], [1], [2], [5, 7], [3, 6], [4]] :: ·) ++
  out551.map ([[0, 1, 2], [5, 7], [3, 6], [4]] :: ·) ++
  out552.map ([[0, 1], [2, 5, 7], [3, 6], [4]] :: ·) ++
  out553.map ([[0], [1, 2, 5, 7], [3, 6], [4]] :: ·) ++
  out554.map ([[0, 1, 2, 5, 7], [3, 6], [4]] :: ·) ++ [])

theorem checked555 : fastSearch 2 11 [0, 1, 2, 5, 7, 3, 6, 4] = out555 := by
  rewrite [fastSearch_step, next555]
  have terminal : [0, 1, 2, 5, 7, 3, 6, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [1, 2, 5], [7], [3], [6], [4]] = [0, 5, 2, 1, 7, 3, 6, 4] := rfl
  have step1 : afterEvent [[0, 1], [2], [5, 7], [3], [6], [4]] = [1, 0, 2, 7, 5, 3, 6, 4] := rfl
  have step2 : afterEvent [[0, 1, 2, 5, 7], [3], [6], [4]] = [7, 5, 2, 1, 0, 3, 6, 4] := rfl
  have step3 : afterEvent [[0, 1], [2], [5], [7], [3, 6], [4]] = [1, 0, 2, 5, 7, 6, 3, 4] := rfl
  have step4 : afterEvent [[0, 1, 2, 5], [7], [3, 6], [4]] = [5, 2, 1, 0, 7, 6, 3, 4] := rfl
  have step5 : afterEvent [[0], [1], [2], [5, 7], [3, 6], [4]] = [0, 1, 2, 7, 5, 6, 3, 4] := rfl
  have step6 : afterEvent [[0, 1, 2], [5, 7], [3, 6], [4]] = [2, 1, 0, 7, 5, 6, 3, 4] := rfl
  have step7 : afterEvent [[0, 1], [2, 5, 7], [3, 6], [4]] = [1, 0, 7, 5, 2, 6, 3, 4] := rfl
  have step8 : afterEvent [[0], [1, 2, 5, 7], [3, 6], [4]] = [0, 7, 5, 2, 1, 6, 3, 4] := rfl
  have step9 : afterEvent [[0, 1, 2, 5, 7], [3, 6], [4]] = [7, 5, 2, 1, 0, 6, 3, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked523, checked536, checked547, checked548, checked549, checked550, checked551, checked552, checked553, checked554, out555, List.append_assoc]

def out560 : List Schedule := [] ++ (out525.map ([[0], [1, 2, 5], [3], [7], [4], [6]] :: ·) ++
  out544.map ([[0, 1], [2], [5], [3, 7], [4], [6]] :: ·) ++
  out545.map ([[0, 1, 2, 5], [3, 7], [4], [6]] :: ·) ++
  out510.map ([[0, 1], [2], [5], [3], [7], [4, 6]] :: ·) ++
  out546.map ([[0, 1, 2, 5], [3], [7], [4, 6]] :: ·) ++
  out555.map ([[0], [1], [2], [5], [3, 7], [4, 6]] :: ·) ++
  out556.map ([[0, 1, 2], [5], [3, 7], [4, 6]] :: ·) ++
  out557.map ([[0, 1], [2, 5], [3, 7], [4, 6]] :: ·) ++
  out558.map ([[0], [1, 2, 5], [3, 7], [4, 6]] :: ·) ++
  out559.map ([[0, 1, 2, 5], [3, 7], [4, 6]] :: ·) ++ [])

theorem checked560 : fastSearch 2 12 [0, 1, 2, 5, 3, 7, 4, 6] = out560 := by
  rewrite [fastSearch_step, next560]
  have terminal : [0, 1, 2, 5, 3, 7, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [1, 2, 5], [3], [7], [4], [6]] = [0, 5, 2, 1, 3, 7, 4, 6] := rfl
  have step1 : afterEvent [[0, 1], [2], [5], [3, 7], [4], [6]] = [1, 0, 2, 5, 7, 3, 4, 6] := rfl
  have step2 : afterEvent [[0, 1, 2, 5], [3, 7], [4], [6]] = [5, 2, 1, 0, 7, 3, 4, 6] := rfl
  have step3 : afterEvent [[0, 1], [2], [5], [3], [7], [4, 6]] = [1, 0, 2, 5, 3, 7, 6, 4] := rfl
  have step4 : afterEvent [[0, 1, 2, 5], [3], [7], [4, 6]] = [5, 2, 1, 0, 3, 7, 6, 4] := rfl
  have step5 : afterEvent [[0], [1], [2], [5], [3, 7], [4, 6]] = [0, 1, 2, 5, 7, 3, 6, 4] := rfl
  have step6 : afterEvent [[0, 1, 2], [5], [3, 7], [4, 6]] = [2, 1, 0, 5, 7, 3, 6, 4] := rfl
  have step7 : afterEvent [[0, 1], [2, 5], [3, 7], [4, 6]] = [1, 0, 5, 2, 7, 3, 6, 4] := rfl
  have step8 : afterEvent [[0], [1, 2, 5], [3, 7], [4, 6]] = [0, 5, 2, 1, 7, 3, 6, 4] := rfl
  have step9 : afterEvent [[0, 1, 2, 5], [3, 7], [4, 6]] = [5, 2, 1, 0, 7, 3, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked525, checked544, checked545, checked510, checked546, checked555, checked556, checked557, checked558, checked559, out560, List.append_assoc]

def out568 : List Schedule := [] ++ (out561.map ([[2], [1, 5], [0, 7], [3], [4], [6]] :: ·) ++
  out562.map ([[2], [1, 5], [0], [7], [3, 4], [6]] :: ·) ++
  out563.map ([[2], [1], [5], [0, 7], [3, 4], [6]] :: ·) ++
  out564.map ([[2], [1, 5], [0], [7], [3], [4, 6]] :: ·) ++
  out565.map ([[2], [1], [5], [0, 7], [3], [4, 6]] :: ·) ++
  out566.map ([[2], [1], [5], [0], [7], [3, 4, 6]] :: ·) ++
  out567.map ([[2], [1, 5], [0, 7], [3, 4, 6]] :: ·) ++ [])

theorem checked568 : fastSearch 2 11 [2, 1, 5, 0, 7, 3, 4, 6] = out568 := by
  rewrite [fastSearch_step, next568]
  have terminal : [2, 1, 5, 0, 7, 3, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 5], [0, 7], [3], [4], [6]] = [2, 5, 1, 7, 0, 3, 4, 6] := rfl
  have step1 : afterEvent [[2], [1, 5], [0], [7], [3, 4], [6]] = [2, 5, 1, 0, 7, 4, 3, 6] := rfl
  have step2 : afterEvent [[2], [1], [5], [0, 7], [3, 4], [6]] = [2, 1, 5, 7, 0, 4, 3, 6] := rfl
  have step3 : afterEvent [[2], [1, 5], [0], [7], [3], [4, 6]] = [2, 5, 1, 0, 7, 3, 6, 4] := rfl
  have step4 : afterEvent [[2], [1], [5], [0, 7], [3], [4, 6]] = [2, 1, 5, 7, 0, 3, 6, 4] := rfl
  have step5 : afterEvent [[2], [1], [5], [0], [7], [3, 4, 6]] = [2, 1, 5, 0, 7, 6, 4, 3] := rfl
  have step6 : afterEvent [[2], [1, 5], [0, 7], [3, 4, 6]] = [2, 5, 1, 7, 0, 6, 4, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked561, checked562, checked563, checked564, checked565, checked566, checked567, out568, List.append_assoc]

def out570 : List Schedule := [] ++ (out568.map ([[2], [1], [0, 5], [3, 7], [4], [6]] :: ·) ++
  out569.map ([[2], [1], [0, 5], [3], [7], [4, 6]] :: ·) ++
  out556.map ([[2], [1], [0], [5], [3, 7], [4, 6]] :: ·) ++ [])

theorem checked570 : fastSearch 2 12 [2, 1, 0, 5, 3, 7, 4, 6] = out570 := by
  rewrite [fastSearch_step, next570]
  have terminal : [2, 1, 0, 5, 3, 7, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0, 5], [3, 7], [4], [6]] = [2, 1, 5, 0, 7, 3, 4, 6] := rfl
  have step1 : afterEvent [[2], [1], [0, 5], [3], [7], [4, 6]] = [2, 1, 5, 0, 3, 7, 6, 4] := rfl
  have step2 : afterEvent [[2], [1], [0], [5], [3, 7], [4, 6]] = [2, 1, 0, 5, 7, 3, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked568, checked569, checked556, out570, List.append_assoc]

def out574 : List Schedule := [] ++ (out38.map ([[0], [1, 2, 3], [5], [4], [7], [6]] :: ·) ++
  out121.map ([[0, 1], [2], [3, 5], [4], [7], [6]] :: ·) ++
  out505.map ([[0, 1, 2, 3, 5], [4], [7], [6]] :: ·) ++
  out516.map ([[0, 1], [2], [3], [5], [4, 7], [6]] :: ·) ++
  out517.map ([[0, 1, 2, 3], [5], [4, 7], [6]] :: ·) ++
  out560.map ([[0], [1], [2], [3, 5], [4, 7], [6]] :: ·) ++
  out570.map ([[0, 1, 2], [3, 5], [4, 7], [6]] :: ·) ++
  out571.map ([[0, 1], [2, 3, 5], [4, 7], [6]] :: ·) ++
  out572.map ([[0], [1, 2, 3, 5], [4, 7], [6]] :: ·) ++
  out573.map ([[0, 1, 2, 3, 5], [4, 7], [6]] :: ·) ++ [])

theorem checked574 : fastSearch 2 13 [0, 1, 2, 3, 5, 4, 7, 6] = out574 := by
  rewrite [fastSearch_step, next574]
  have terminal : [0, 1, 2, 3, 5, 4, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [1, 2, 3], [5], [4], [7], [6]] = [0, 3, 2, 1, 5, 4, 7, 6] := rfl
  have step1 : afterEvent [[0, 1], [2], [3, 5], [4], [7], [6]] = [1, 0, 2, 5, 3, 4, 7, 6] := rfl
  have step2 : afterEvent [[0, 1, 2, 3, 5], [4], [7], [6]] = [5, 3, 2, 1, 0, 4, 7, 6] := rfl
  have step3 : afterEvent [[0, 1], [2], [3], [5], [4, 7], [6]] = [1, 0, 2, 3, 5, 7, 4, 6] := rfl
  have step4 : afterEvent [[0, 1, 2, 3], [5], [4, 7], [6]] = [3, 2, 1, 0, 5, 7, 4, 6] := rfl
  have step5 : afterEvent [[0], [1], [2], [3, 5], [4, 7], [6]] = [0, 1, 2, 5, 3, 7, 4, 6] := rfl
  have step6 : afterEvent [[0, 1, 2], [3, 5], [4, 7], [6]] = [2, 1, 0, 5, 3, 7, 4, 6] := rfl
  have step7 : afterEvent [[0, 1], [2, 3, 5], [4, 7], [6]] = [1, 0, 5, 3, 2, 7, 4, 6] := rfl
  have step8 : afterEvent [[0], [1, 2, 3, 5], [4, 7], [6]] = [0, 5, 3, 2, 1, 7, 4, 6] := rfl
  have step9 : afterEvent [[0, 1, 2, 3, 5], [4, 7], [6]] = [5, 3, 2, 1, 0, 7, 4, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked38, checked121, checked505, checked516, checked517, checked560, checked570, checked571, checked572, checked573, out574, List.append_assoc]

def out578 : List Schedule := [] ++ (out575.map ([[2], [1, 5], [3], [0, 4], [7], [6]] :: ·) ++
  out576.map ([[2], [1, 5], [3], [0], [4, 7], [6]] :: ·) ++
  out577.map ([[2], [1], [5], [3], [0, 4, 7], [6]] :: ·) ++ [])

theorem checked578 : fastSearch 2 12 [2, 1, 5, 3, 0, 4, 7, 6] = out578 := by
  rewrite [fastSearch_step, next578]
  have terminal : [2, 1, 5, 3, 0, 4, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 5], [3], [0, 4], [7], [6]] = [2, 5, 1, 3, 4, 0, 7, 6] := rfl
  have step1 : afterEvent [[2], [1, 5], [3], [0], [4, 7], [6]] = [2, 5, 1, 3, 0, 7, 4, 6] := rfl
  have step2 : afterEvent [[2], [1], [5], [3], [0, 4, 7], [6]] = [2, 1, 5, 3, 7, 4, 0, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked575, checked576, checked577, out578, List.append_assoc]

def out583 : List Schedule := [] ++ (out579.map ([[2], [3], [1, 5], [0, 7], [4], [6]] :: ·) ++
  out580.map ([[2], [3], [1, 5], [0], [7], [4, 6]] :: ·) ++
  out581.map ([[2], [3], [1], [5], [0, 7], [4, 6]] :: ·) ++
  out582.map ([[2, 3], [1, 5], [0, 7], [4, 6]] :: ·) ++ [])

theorem checked583 : fastSearch 2 11 [2, 3, 1, 5, 0, 7, 4, 6] = out583 := by
  rewrite [fastSearch_step, next583]
  have terminal : [2, 3, 1, 5, 0, 7, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [3], [1, 5], [0, 7], [4], [6]] = [2, 3, 5, 1, 7, 0, 4, 6] := rfl
  have step1 : afterEvent [[2], [3], [1, 5], [0], [7], [4, 6]] = [2, 3, 5, 1, 0, 7, 6, 4] := rfl
  have step2 : afterEvent [[2], [3], [1], [5], [0, 7], [4, 6]] = [2, 3, 1, 5, 7, 0, 6, 4] := rfl
  have step3 : afterEvent [[2, 3], [1, 5], [0, 7], [4, 6]] = [3, 2, 5, 1, 7, 0, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked579, checked580, checked581, checked582, out583, List.append_assoc]

def out590 : List Schedule := [] ++ (out583.map ([[2], [1, 3], [0, 5], [7], [4], [6]] :: ·) ++
  out584.map ([[2], [1, 3], [0], [5, 7], [4], [6]] :: ·) ++
  out585.map ([[2], [1], [3], [0, 5, 7], [4], [6]] :: ·) ++
  out586.map ([[2], [1, 3], [0], [5], [7], [4, 6]] :: ·) ++
  out587.map ([[2], [1], [3], [0, 5], [7], [4, 6]] :: ·) ++
  out588.map ([[2], [1], [3], [0], [5, 7], [4, 6]] :: ·) ++
  out589.map ([[2], [1, 3], [0, 5, 7], [4, 6]] :: ·) ++ [])

theorem checked590 : fastSearch 2 12 [2, 1, 3, 0, 5, 7, 4, 6] = out590 := by
  rewrite [fastSearch_step, next590]
  have terminal : [2, 1, 3, 0, 5, 7, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 3], [0, 5], [7], [4], [6]] = [2, 3, 1, 5, 0, 7, 4, 6] := rfl
  have step1 : afterEvent [[2], [1, 3], [0], [5, 7], [4], [6]] = [2, 3, 1, 0, 7, 5, 4, 6] := rfl
  have step2 : afterEvent [[2], [1], [3], [0, 5, 7], [4], [6]] = [2, 1, 3, 7, 5, 0, 4, 6] := rfl
  have step3 : afterEvent [[2], [1, 3], [0], [5], [7], [4, 6]] = [2, 3, 1, 0, 5, 7, 6, 4] := rfl
  have step4 : afterEvent [[2], [1], [3], [0, 5], [7], [4, 6]] = [2, 1, 3, 5, 0, 7, 6, 4] := rfl
  have step5 : afterEvent [[2], [1], [3], [0], [5, 7], [4, 6]] = [2, 1, 3, 0, 7, 5, 6, 4] := rfl
  have step6 : afterEvent [[2], [1, 3], [0, 5, 7], [4, 6]] = [2, 3, 1, 7, 5, 0, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked583, checked584, checked585, checked586, checked587, checked588, checked589, out590, List.append_assoc]

def out591 : List Schedule := [] ++ (out578.map ([[2], [1], [0, 3, 5], [4], [7], [6]] :: ·) ++
  out590.map ([[2], [1], [0, 3], [5], [4, 7], [6]] :: ·) ++
  out570.map ([[2], [1], [0], [3, 5], [4, 7], [6]] :: ·) ++ [])

theorem checked591 : fastSearch 2 13 [2, 1, 0, 3, 5, 4, 7, 6] = out591 := by
  rewrite [fastSearch_step, next591]
  have terminal : [2, 1, 0, 3, 5, 4, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0, 3, 5], [4], [7], [6]] = [2, 1, 5, 3, 0, 4, 7, 6] := rfl
  have step1 : afterEvent [[2], [1], [0, 3], [5], [4, 7], [6]] = [2, 1, 3, 0, 5, 7, 4, 6] := rfl
  have step2 : afterEvent [[2], [1], [0], [3, 5], [4, 7], [6]] = [2, 1, 0, 5, 3, 7, 4, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked578, checked590, checked570, out591, List.append_assoc]

def out602 : List Schedule := [] ++ (out592.map ([[1], [3], [0, 2, 5], [7], [4], [6]] :: ·) ++
  out593.map ([[1, 3], [0], [2], [5, 7], [4], [6]] :: ·) ++
  out594.map ([[1, 3], [0, 2, 5, 7], [4], [6]] :: ·) ++
  out595.map ([[1, 3], [0], [2], [5], [7], [4, 6]] :: ·) ++
  out596.map ([[1, 3], [0, 2, 5], [7], [4, 6]] :: ·) ++
  out597.map ([[1], [3], [0], [2], [5, 7], [4, 6]] :: ·) ++
  out598.map ([[1, 3], [0, 2], [5, 7], [4, 6]] :: ·) ++
  out599.map ([[1, 3], [0], [2, 5, 7], [4, 6]] :: ·) ++
  out600.map ([[1], [3], [0, 2, 5, 7], [4, 6]] :: ·) ++
  out601.map ([[1, 3], [0, 2, 5, 7], [4, 6]] :: ·) ++ [])

theorem checked602 : fastSearch 2 12 [1, 3, 0, 2, 5, 7, 4, 6] = out602 := by
  rewrite [fastSearch_step, next602]
  have terminal : [1, 3, 0, 2, 5, 7, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [3], [0, 2, 5], [7], [4], [6]] = [1, 3, 5, 2, 0, 7, 4, 6] := rfl
  have step1 : afterEvent [[1, 3], [0], [2], [5, 7], [4], [6]] = [3, 1, 0, 2, 7, 5, 4, 6] := rfl
  have step2 : afterEvent [[1, 3], [0, 2, 5, 7], [4], [6]] = [3, 1, 7, 5, 2, 0, 4, 6] := rfl
  have step3 : afterEvent [[1, 3], [0], [2], [5], [7], [4, 6]] = [3, 1, 0, 2, 5, 7, 6, 4] := rfl
  have step4 : afterEvent [[1, 3], [0, 2, 5], [7], [4, 6]] = [3, 1, 5, 2, 0, 7, 6, 4] := rfl
  have step5 : afterEvent [[1], [3], [0], [2], [5, 7], [4, 6]] = [1, 3, 0, 2, 7, 5, 6, 4] := rfl
  have step6 : afterEvent [[1, 3], [0, 2], [5, 7], [4, 6]] = [3, 1, 2, 0, 7, 5, 6, 4] := rfl
  have step7 : afterEvent [[1, 3], [0], [2, 5, 7], [4, 6]] = [3, 1, 0, 7, 5, 2, 6, 4] := rfl
  have step8 : afterEvent [[1], [3], [0, 2, 5, 7], [4, 6]] = [1, 3, 7, 5, 2, 0, 6, 4] := rfl
  have step9 : afterEvent [[1, 3], [0, 2, 5, 7], [4, 6]] = [3, 1, 7, 5, 2, 0, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked592, checked593, checked594, checked595, checked596, checked597, checked598, checked599, checked600, checked601, out602, List.append_assoc]

def out603 : List Schedule := [] ++ (out602.map ([[1], [0, 3], [2], [5], [4, 7], [6]] :: ·) ++ [])

theorem checked603 : fastSearch 2 13 [1, 0, 3, 2, 5, 4, 7, 6] = out603 := by
  rewrite [fastSearch_step, next603]
  have terminal : [1, 0, 3, 2, 5, 4, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 3], [2], [5], [4, 7], [6]] = [1, 3, 0, 2, 5, 7, 4, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0]
  simp only [checked602, out603, List.append_assoc]

def out607 : List Schedule := [] ++ (out604.map ([[0, 3], [2], [1, 5], [4], [7], [6]] :: ·) ++
  out605.map ([[0, 3], [2], [1], [5], [4, 7], [6]] :: ·) ++
  out606.map ([[0], [3], [2], [1, 5], [4, 7], [6]] :: ·) ++ [])

theorem checked607 : fastSearch 2 13 [0, 3, 2, 1, 5, 4, 7, 6] = out607 := by
  rewrite [fastSearch_step, next607]
  have terminal : [0, 3, 2, 1, 5, 4, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [2], [1, 5], [4], [7], [6]] = [3, 0, 2, 5, 1, 4, 7, 6] := rfl
  have step1 : afterEvent [[0, 3], [2], [1], [5], [4, 7], [6]] = [3, 0, 2, 1, 5, 7, 4, 6] := rfl
  have step2 : afterEvent [[0], [3], [2], [1, 5], [4, 7], [6]] = [0, 3, 2, 5, 1, 7, 4, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked604, checked605, checked606, out607, List.append_assoc]

def out617 : List Schedule := [] ++ (out610.map ([[2], [1, 5], [0, 4], [7], [3], [6]] :: ·) ++
  out611.map ([[2], [1, 5], [0], [4, 7], [3], [6]] :: ·) ++
  out612.map ([[2], [1], [5], [0, 4, 7], [3], [6]] :: ·) ++
  out613.map ([[2], [1, 5], [0], [4], [7], [3, 6]] :: ·) ++
  out614.map ([[2], [1], [5], [0, 4], [7], [3, 6]] :: ·) ++
  out615.map ([[2], [1], [5], [0], [4, 7], [3, 6]] :: ·) ++
  out616.map ([[2], [1, 5], [0, 4, 7], [3, 6]] :: ·) ++ [])

theorem checked617 : fastSearch 2 12 [2, 1, 5, 0, 4, 7, 3, 6] = out617 := by
  rewrite [fastSearch_step, next617]
  have terminal : [2, 1, 5, 0, 4, 7, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 5], [0, 4], [7], [3], [6]] = [2, 5, 1, 4, 0, 7, 3, 6] := rfl
  have step1 : afterEvent [[2], [1, 5], [0], [4, 7], [3], [6]] = [2, 5, 1, 0, 7, 4, 3, 6] := rfl
  have step2 : afterEvent [[2], [1], [5], [0, 4, 7], [3], [6]] = [2, 1, 5, 7, 4, 0, 3, 6] := rfl
  have step3 : afterEvent [[2], [1, 5], [0], [4], [7], [3, 6]] = [2, 5, 1, 0, 4, 7, 6, 3] := rfl
  have step4 : afterEvent [[2], [1], [5], [0, 4], [7], [3, 6]] = [2, 1, 5, 4, 0, 7, 6, 3] := rfl
  have step5 : afterEvent [[2], [1], [5], [0], [4, 7], [3, 6]] = [2, 1, 5, 0, 7, 4, 6, 3] := rfl
  have step6 : afterEvent [[2], [1, 5], [0, 4, 7], [3, 6]] = [2, 5, 1, 7, 4, 0, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked610, checked611, checked612, checked613, checked614, checked615, checked616, out617, List.append_assoc]

def out618 : List Schedule := [] ++ (out617.map ([[2], [1], [0, 5], [4], [3, 7], [6]] :: ·) ++ [])

theorem checked618 : fastSearch 2 13 [2, 1, 0, 5, 4, 3, 7, 6] = out618 := by
  rewrite [fastSearch_step, next618]
  have terminal : [2, 1, 0, 5, 4, 3, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0, 5], [4], [3, 7], [6]] = [2, 1, 5, 0, 4, 7, 3, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0]
  simp only [checked617, out618, List.append_assoc]

def out627 : List Schedule := [] ++ (out624.map ([[1], [0, 2, 3], [7], [4], [6], [5]] :: ·) ++
  out625.map ([[1], [0], [2], [3, 7], [4, 6], [5]] :: ·) ++
  out626.map ([[1], [0, 2, 3, 7], [4, 6], [5]] :: ·) ++ [])

theorem checked627 : fastSearch 2 12 [1, 0, 2, 3, 7, 4, 6, 5] = out627 := by
  rewrite [fastSearch_step, next627]
  have terminal : [1, 0, 2, 3, 7, 4, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 3], [7], [4], [6], [5]] = [1, 3, 2, 0, 7, 4, 6, 5] := rfl
  have step1 : afterEvent [[1], [0], [2], [3, 7], [4, 6], [5]] = [1, 0, 2, 7, 3, 6, 4, 5] := rfl
  have step2 : afterEvent [[1], [0, 2, 3, 7], [4, 6], [5]] = [1, 7, 3, 2, 0, 6, 4, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked624, checked625, checked626, out627, List.append_assoc]

def out635 : List Schedule := [] ++ (out40.map ([[0], [1, 2, 3], [4], [7], [6], [5]] :: ·) ++
  out79.map ([[0, 1], [2], [3, 4], [7], [6], [5]] :: ·) ++
  out623.map ([[0, 1, 2, 3, 4], [7], [6], [5]] :: ·) ++
  out627.map ([[0, 1], [2], [3], [4, 7], [6], [5]] :: ·) ++
  out628.map ([[0, 1, 2, 3], [4, 7], [6], [5]] :: ·) ++
  out629.map ([[0], [1], [2], [3, 4, 7], [6], [5]] :: ·) ++
  out630.map ([[0], [1, 2], [3, 4, 7], [6], [5]] :: ·) ++
  out631.map ([[0, 1, 2], [3, 4, 7], [6], [5]] :: ·) ++
  out632.map ([[0, 1], [2, 3, 4, 7], [6], [5]] :: ·) ++
  out633.map ([[0], [1, 2, 3, 4, 7], [6], [5]] :: ·) ++
  out634.map ([[0, 1, 2, 3, 4, 7], [6], [5]] :: ·) ++ [])

theorem checked635 : fastSearch 2 13 [0, 1, 2, 3, 4, 7, 6, 5] = out635 := by
  rewrite [fastSearch_step, next635]
  have terminal : [0, 1, 2, 3, 4, 7, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [1, 2, 3], [4], [7], [6], [5]] = [0, 3, 2, 1, 4, 7, 6, 5] := rfl
  have step1 : afterEvent [[0, 1], [2], [3, 4], [7], [6], [5]] = [1, 0, 2, 4, 3, 7, 6, 5] := rfl
  have step2 : afterEvent [[0, 1, 2, 3, 4], [7], [6], [5]] = [4, 3, 2, 1, 0, 7, 6, 5] := rfl
  have step3 : afterEvent [[0, 1], [2], [3], [4, 7], [6], [5]] = [1, 0, 2, 3, 7, 4, 6, 5] := rfl
  have step4 : afterEvent [[0, 1, 2, 3], [4, 7], [6], [5]] = [3, 2, 1, 0, 7, 4, 6, 5] := rfl
  have step5 : afterEvent [[0], [1], [2], [3, 4, 7], [6], [5]] = [0, 1, 2, 7, 4, 3, 6, 5] := rfl
  have step6 : afterEvent [[0], [1, 2], [3, 4, 7], [6], [5]] = [0, 2, 1, 7, 4, 3, 6, 5] := rfl
  have step7 : afterEvent [[0, 1, 2], [3, 4, 7], [6], [5]] = [2, 1, 0, 7, 4, 3, 6, 5] := rfl
  have step8 : afterEvent [[0, 1], [2, 3, 4, 7], [6], [5]] = [1, 0, 7, 4, 3, 2, 6, 5] := rfl
  have step9 : afterEvent [[0], [1, 2, 3, 4, 7], [6], [5]] = [0, 7, 4, 3, 2, 1, 6, 5] := rfl
  have step10 : afterEvent [[0, 1, 2, 3, 4, 7], [6], [5]] = [7, 4, 3, 2, 1, 0, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked40, checked79, checked623, checked627, checked628, checked629, checked630, checked631, checked632, checked633, checked634, out635, List.append_assoc]

def out642 : List Schedule := [] ++ (out639.map ([[2], [0, 1, 7], [4], [3], [6], [5]] :: ·) ++
  out640.map ([[2], [0, 1], [7], [4], [3, 6], [5]] :: ·) ++
  out641.map ([[2], [0], [1, 7], [4], [3, 6], [5]] :: ·) ++ [])

theorem checked642 : fastSearch 2 12 [2, 0, 1, 7, 4, 3, 6, 5] = out642 := by
  rewrite [fastSearch_step, next642]
  have terminal : [2, 0, 1, 7, 4, 3, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 1, 7], [4], [3], [6], [5]] = [2, 7, 1, 0, 4, 3, 6, 5] := rfl
  have step1 : afterEvent [[2], [0, 1], [7], [4], [3, 6], [5]] = [2, 1, 0, 7, 4, 6, 3, 5] := rfl
  have step2 : afterEvent [[2], [0], [1, 7], [4], [3, 6], [5]] = [2, 0, 7, 1, 4, 6, 3, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked639, checked640, checked641, out642, List.append_assoc]

def out644 : List Schedule := [] ++ (out636.map ([[0], [2], [1, 3, 4], [7], [6], [5]] :: ·) ++
  out637.map ([[0, 2], [1, 3, 4], [7], [6], [5]] :: ·) ++
  out638.map ([[0], [2], [1, 3], [4, 7], [6], [5]] :: ·) ++
  out630.map ([[0], [2], [1], [3, 4, 7], [6], [5]] :: ·) ++
  out642.map ([[0, 2], [1], [3, 4, 7], [6], [5]] :: ·) ++
  out643.map ([[0, 2], [1, 3, 4, 7], [6], [5]] :: ·) ++ [])

theorem checked644 : fastSearch 2 13 [0, 2, 1, 3, 4, 7, 6, 5] = out644 := by
  rewrite [fastSearch_step, next644]
  have terminal : [0, 2, 1, 3, 4, 7, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [2], [1, 3, 4], [7], [6], [5]] = [0, 2, 4, 3, 1, 7, 6, 5] := rfl
  have step1 : afterEvent [[0, 2], [1, 3, 4], [7], [6], [5]] = [2, 0, 4, 3, 1, 7, 6, 5] := rfl
  have step2 : afterEvent [[0], [2], [1, 3], [4, 7], [6], [5]] = [0, 2, 3, 1, 7, 4, 6, 5] := rfl
  have step3 : afterEvent [[0], [2], [1], [3, 4, 7], [6], [5]] = [0, 2, 1, 7, 4, 3, 6, 5] := rfl
  have step4 : afterEvent [[0, 2], [1], [3, 4, 7], [6], [5]] = [2, 0, 1, 7, 4, 3, 6, 5] := rfl
  have step5 : afterEvent [[0, 2], [1, 3, 4, 7], [6], [5]] = [2, 0, 7, 4, 3, 1, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5]
  simp only [checked636, checked637, checked638, checked630, checked642, checked643, out644, List.append_assoc]

def out649 : List Schedule := [] ++ (out646.map ([[2], [1, 3], [0, 7], [4], [6], [5]] :: ·) ++
  out647.map ([[2], [1, 3], [0], [7], [4, 6], [5]] :: ·) ++
  out648.map ([[2], [1], [3], [0, 7], [4, 6], [5]] :: ·) ++ [])

theorem checked649 : fastSearch 2 12 [2, 1, 3, 0, 7, 4, 6, 5] = out649 := by
  rewrite [fastSearch_step, next649]
  have terminal : [2, 1, 3, 0, 7, 4, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 3], [0, 7], [4], [6], [5]] = [2, 3, 1, 7, 0, 4, 6, 5] := rfl
  have step1 : afterEvent [[2], [1, 3], [0], [7], [4, 6], [5]] = [2, 3, 1, 0, 7, 6, 4, 5] := rfl
  have step2 : afterEvent [[2], [1], [3], [0, 7], [4, 6], [5]] = [2, 1, 3, 7, 0, 6, 4, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked646, checked647, checked648, out649, List.append_assoc]

def out650 : List Schedule := [] ++ (out645.map ([[2], [1], [0, 3, 4], [7], [6], [5]] :: ·) ++
  out649.map ([[2], [1], [0, 3], [4, 7], [6], [5]] :: ·) ++
  out631.map ([[2], [1], [0], [3, 4, 7], [6], [5]] :: ·) ++ [])

theorem checked650 : fastSearch 2 13 [2, 1, 0, 3, 4, 7, 6, 5] = out650 := by
  rewrite [fastSearch_step, next650]
  have terminal : [2, 1, 0, 3, 4, 7, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0, 3, 4], [7], [6], [5]] = [2, 1, 4, 3, 0, 7, 6, 5] := rfl
  have step1 : afterEvent [[2], [1], [0, 3], [4, 7], [6], [5]] = [2, 1, 3, 0, 7, 4, 6, 5] := rfl
  have step2 : afterEvent [[2], [1], [0], [3, 4, 7], [6], [5]] = [2, 1, 0, 7, 4, 3, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked645, checked649, checked631, out650, List.append_assoc]

def out657 : List Schedule := [] ++ (out654.map ([[0], [3], [1, 2, 7], [4], [6], [5]] :: ·) ++
  out655.map ([[0, 3], [1], [2], [7], [4, 6], [5]] :: ·) ++
  out656.map ([[0, 3], [1, 2, 7], [4, 6], [5]] :: ·) ++ [])

theorem checked657 : fastSearch 2 12 [0, 3, 1, 2, 7, 4, 6, 5] = out657 := by
  rewrite [fastSearch_step, next657]
  have terminal : [0, 3, 1, 2, 7, 4, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [3], [1, 2, 7], [4], [6], [5]] = [0, 3, 7, 2, 1, 4, 6, 5] := rfl
  have step1 : afterEvent [[0, 3], [1], [2], [7], [4, 6], [5]] = [3, 0, 1, 2, 7, 6, 4, 5] := rfl
  have step2 : afterEvent [[0, 3], [1, 2, 7], [4, 6], [5]] = [3, 0, 7, 2, 1, 6, 4, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked654, checked655, checked656, out657, List.append_assoc]

def out659 : List Schedule := [] ++ (out651.map ([[0, 1, 3], [2], [4], [7], [6], [5]] :: ·) ++
  out652.map ([[0, 1, 3], [2, 4], [7], [6], [5]] :: ·) ++
  out653.map ([[0, 1], [3], [2], [4, 7], [6], [5]] :: ·) ++
  out657.map ([[0], [1, 3], [2], [4, 7], [6], [5]] :: ·) ++
  out658.map ([[0, 1, 3], [2, 4, 7], [6], [5]] :: ·) ++ [])

theorem checked659 : fastSearch 2 13 [0, 1, 3, 2, 4, 7, 6, 5] = out659 := by
  rewrite [fastSearch_step, next659]
  have terminal : [0, 1, 3, 2, 4, 7, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 3], [2], [4], [7], [6], [5]] = [3, 1, 0, 2, 4, 7, 6, 5] := rfl
  have step1 : afterEvent [[0, 1, 3], [2, 4], [7], [6], [5]] = [3, 1, 0, 4, 2, 7, 6, 5] := rfl
  have step2 : afterEvent [[0, 1], [3], [2], [4, 7], [6], [5]] = [1, 0, 3, 2, 7, 4, 6, 5] := rfl
  have step3 : afterEvent [[0], [1, 3], [2], [4, 7], [6], [5]] = [0, 3, 1, 2, 7, 4, 6, 5] := rfl
  have step4 : afterEvent [[0, 1, 3], [2, 4, 7], [6], [5]] = [3, 1, 0, 7, 4, 2, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4]
  simp only [checked651, checked652, checked653, checked657, checked658, out659, List.append_assoc]

def out666 : List Schedule := [] ++ (out663.map ([[2], [1, 4], [0, 7], [3], [6], [5]] :: ·) ++
  out664.map ([[2], [1, 4], [0], [7], [3, 6], [5]] :: ·) ++
  out665.map ([[2], [1], [4], [0, 7], [3, 6], [5]] :: ·) ++ [])

theorem checked666 : fastSearch 2 12 [2, 1, 4, 0, 7, 3, 6, 5] = out666 := by
  rewrite [fastSearch_step, next666]
  have terminal : [2, 1, 4, 0, 7, 3, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 4], [0, 7], [3], [6], [5]] = [2, 4, 1, 7, 0, 3, 6, 5] := rfl
  have step1 : afterEvent [[2], [1, 4], [0], [7], [3, 6], [5]] = [2, 4, 1, 0, 7, 6, 3, 5] := rfl
  have step2 : afterEvent [[2], [1], [4], [0, 7], [3, 6], [5]] = [2, 1, 4, 7, 0, 6, 3, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked663, checked664, checked665, out666, List.append_assoc]

def out667 : List Schedule := [] ++ (out666.map ([[2], [1], [0, 4], [3, 7], [6], [5]] :: ·) ++ [])

theorem checked667 : fastSearch 2 13 [2, 1, 0, 4, 3, 7, 6, 5] = out667 := by
  rewrite [fastSearch_step, next667]
  have terminal : [2, 1, 0, 4, 3, 7, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0, 4], [3, 7], [6], [5]] = [2, 1, 4, 0, 7, 3, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0]
  simp only [checked666, out667, List.append_assoc]

def out684 : List Schedule := [] ++ (out43.map ([[0], [1, 2, 3], [4], [5], [6], [7]] :: ·) ++
  out86.map ([[0, 1], [2], [3, 4], [5], [6], [7]] :: ·) ++
  out87.map ([[0, 1, 2, 3, 4], [5], [6], [7]] :: ·) ++
  out129.map ([[0, 1], [2], [3], [4, 5], [6], [7]] :: ·) ++
  out130.map ([[0, 1, 2, 3], [4, 5], [6], [7]] :: ·) ++
  out152.map ([[0], [1], [2], [3, 4, 5], [6], [7]] :: ·) ++
  out166.map ([[0], [1, 2], [3, 4, 5], [6], [7]] :: ·) ++
  out179.map ([[0, 1, 2], [3, 4, 5], [6], [7]] :: ·) ++
  out180.map ([[0, 1], [2, 3, 4, 5], [6], [7]] :: ·) ++
  out181.map ([[0], [1, 2, 3, 4, 5], [6], [7]] :: ·) ++
  out182.map ([[0, 1, 2, 3, 4, 5], [6], [7]] :: ·) ++
  out232.map ([[0, 1], [2], [3], [4], [5, 6], [7]] :: ·) ++
  out233.map ([[0, 1, 2, 3], [4], [5, 6], [7]] :: ·) ++
  out312.map ([[0], [1], [2], [3, 4], [5, 6], [7]] :: ·) ++
  out350.map ([[0, 1, 2], [3, 4], [5, 6], [7]] :: ·) ++
  out351.map ([[0, 1], [2, 3, 4], [5, 6], [7]] :: ·) ++
  out352.map ([[0], [1, 2, 3, 4], [5, 6], [7]] :: ·) ++
  out353.map ([[0, 1, 2, 3, 4], [5, 6], [7]] :: ·) ++
  out385.map ([[0], [1], [2], [3], [4, 5, 6], [7]] :: ·) ++
  out396.map ([[0], [1, 2], [3], [4, 5, 6], [7]] :: ·) ++
  out399.map ([[0, 1, 2], [3], [4, 5, 6], [7]] :: ·) ++
  out407.map ([[0], [1], [2, 3], [4, 5, 6], [7]] :: ·) ++
  out408.map ([[0], [1, 2, 3], [4, 5, 6], [7]] :: ·) ++
  out409.map ([[0, 1, 2, 3], [4, 5, 6], [7]] :: ·) ++
  out410.map ([[0], [1, 2], [3, 4, 5, 6], [7]] :: ·) ++
  out411.map ([[0, 1, 2], [3, 4, 5, 6], [7]] :: ·) ++
  out412.map ([[0], [1], [2, 3, 4, 5, 6], [7]] :: ·) ++
  out413.map ([[0, 1], [2, 3, 4, 5, 6], [7]] :: ·) ++
  out414.map ([[0], [1, 2, 3, 4, 5, 6], [7]] :: ·) ++
  out415.map ([[0, 1, 2, 3, 4, 5, 6], [7]] :: ·) ++
  out447.map ([[0, 1], [2], [3], [4], [5], [6, 7]] :: ·) ++
  out448.map ([[0, 1, 2, 3], [4], [5], [6, 7]] :: ·) ++
  out481.map ([[0], [1], [2], [3, 4], [5], [6, 7]] :: ·) ++
  out501.map ([[0, 1, 2], [3, 4], [5], [6, 7]] :: ·) ++
  out502.map ([[0, 1], [2, 3, 4], [5], [6, 7]] :: ·) ++
  out503.map ([[0], [1, 2, 3, 4], [5], [6, 7]] :: ·) ++
  out504.map ([[0, 1, 2, 3, 4], [5], [6, 7]] :: ·) ++
  out574.map ([[0], [1], [2], [3], [4, 5], [6, 7]] :: ·) ++
  out591.map ([[0, 1, 2], [3], [4, 5], [6, 7]] :: ·) ++
  out603.map ([[0, 1], [2, 3], [4, 5], [6, 7]] :: ·) ++
  out607.map ([[0], [1, 2, 3], [4, 5], [6, 7]] :: ·) ++
  out608.map ([[0, 1, 2, 3], [4, 5], [6, 7]] :: ·) ++
  out609.map ([[0, 1], [2], [3, 4, 5], [6, 7]] :: ·) ++
  out618.map ([[0, 1, 2], [3, 4, 5], [6, 7]] :: ·) ++
  out619.map ([[0], [1], [2, 3, 4, 5], [6, 7]] :: ·) ++
  out620.map ([[0, 1], [2, 3, 4, 5], [6, 7]] :: ·) ++
  out621.map ([[0], [1, 2, 3, 4, 5], [6, 7]] :: ·) ++
  out622.map ([[0, 1, 2, 3, 4, 5], [6, 7]] :: ·) ++
  out635.map ([[0], [1], [2], [3], [4], [5, 6, 7]] :: ·) ++
  out644.map ([[0], [1, 2], [3], [4], [5, 6, 7]] :: ·) ++
  out650.map ([[0, 1, 2], [3], [4], [5, 6, 7]] :: ·) ++
  out659.map ([[0], [1], [2, 3], [4], [5, 6, 7]] :: ·) ++
  out660.map ([[0], [1, 2, 3], [4], [5, 6, 7]] :: ·) ++
  out661.map ([[0, 1, 2, 3], [4], [5, 6, 7]] :: ·) ++
  out662.map ([[0, 1], [2], [3, 4], [5, 6, 7]] :: ·) ++
  out667.map ([[0, 1, 2], [3, 4], [5, 6, 7]] :: ·) ++
  out668.map ([[0], [1], [2, 3, 4], [5, 6, 7]] :: ·) ++
  out669.map ([[0, 1], [2, 3, 4], [5, 6, 7]] :: ·) ++
  out670.map ([[0], [1, 2, 3, 4], [5, 6, 7]] :: ·) ++
  out671.map ([[0, 1, 2, 3, 4], [5, 6, 7]] :: ·) ++
  out672.map ([[0], [1, 2], [3], [4, 5, 6, 7]] :: ·) ++
  out673.map ([[0, 1, 2], [3], [4, 5, 6, 7]] :: ·) ++
  out674.map ([[0], [1], [2, 3], [4, 5, 6, 7]] :: ·) ++
  out675.map ([[0, 1], [2, 3], [4, 5, 6, 7]] :: ·) ++
  out676.map ([[0], [1, 2, 3], [4, 5, 6, 7]] :: ·) ++
  out677.map ([[0, 1, 2, 3], [4, 5, 6, 7]] :: ·) ++
  out678.map ([[0], [1], [2], [3, 4, 5, 6, 7]] :: ·) ++
  out679.map ([[0], [1, 2], [3, 4, 5, 6, 7]] :: ·) ++
  out680.map ([[0, 1, 2], [3, 4, 5, 6, 7]] :: ·) ++
  out681.map ([[0], [1], [2, 3, 4, 5, 6, 7]] :: ·) ++
  out682.map ([[0, 1], [2, 3, 4, 5, 6, 7]] :: ·) ++
  out683.map ([[0], [1, 2, 3, 4, 5, 6, 7]] :: ·) ++ [])

theorem checked684 : fastSearch 2 14 (List.range 8) = out684 := by
  rewrite [fastSearch_step, next684]
  have terminal : (List.range 8) ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [1, 2, 3], [4], [5], [6], [7]] = [0, 3, 2, 1, 4, 5, 6, 7] := rfl
  have step1 : afterEvent [[0, 1], [2], [3, 4], [5], [6], [7]] = [1, 0, 2, 4, 3, 5, 6, 7] := rfl
  have step2 : afterEvent [[0, 1, 2, 3, 4], [5], [6], [7]] = [4, 3, 2, 1, 0, 5, 6, 7] := rfl
  have step3 : afterEvent [[0, 1], [2], [3], [4, 5], [6], [7]] = [1, 0, 2, 3, 5, 4, 6, 7] := rfl
  have step4 : afterEvent [[0, 1, 2, 3], [4, 5], [6], [7]] = [3, 2, 1, 0, 5, 4, 6, 7] := rfl
  have step5 : afterEvent [[0], [1], [2], [3, 4, 5], [6], [7]] = [0, 1, 2, 5, 4, 3, 6, 7] := rfl
  have step6 : afterEvent [[0], [1, 2], [3, 4, 5], [6], [7]] = [0, 2, 1, 5, 4, 3, 6, 7] := rfl
  have step7 : afterEvent [[0, 1, 2], [3, 4, 5], [6], [7]] = [2, 1, 0, 5, 4, 3, 6, 7] := rfl
  have step8 : afterEvent [[0, 1], [2, 3, 4, 5], [6], [7]] = [1, 0, 5, 4, 3, 2, 6, 7] := rfl
  have step9 : afterEvent [[0], [1, 2, 3, 4, 5], [6], [7]] = [0, 5, 4, 3, 2, 1, 6, 7] := rfl
  have step10 : afterEvent [[0, 1, 2, 3, 4, 5], [6], [7]] = [5, 4, 3, 2, 1, 0, 6, 7] := rfl
  have step11 : afterEvent [[0, 1], [2], [3], [4], [5, 6], [7]] = [1, 0, 2, 3, 4, 6, 5, 7] := rfl
  have step12 : afterEvent [[0, 1, 2, 3], [4], [5, 6], [7]] = [3, 2, 1, 0, 4, 6, 5, 7] := rfl
  have step13 : afterEvent [[0], [1], [2], [3, 4], [5, 6], [7]] = [0, 1, 2, 4, 3, 6, 5, 7] := rfl
  have step14 : afterEvent [[0, 1, 2], [3, 4], [5, 6], [7]] = [2, 1, 0, 4, 3, 6, 5, 7] := rfl
  have step15 : afterEvent [[0, 1], [2, 3, 4], [5, 6], [7]] = [1, 0, 4, 3, 2, 6, 5, 7] := rfl
  have step16 : afterEvent [[0], [1, 2, 3, 4], [5, 6], [7]] = [0, 4, 3, 2, 1, 6, 5, 7] := rfl
  have step17 : afterEvent [[0, 1, 2, 3, 4], [5, 6], [7]] = [4, 3, 2, 1, 0, 6, 5, 7] := rfl
  have step18 : afterEvent [[0], [1], [2], [3], [4, 5, 6], [7]] = [0, 1, 2, 3, 6, 5, 4, 7] := rfl
  have step19 : afterEvent [[0], [1, 2], [3], [4, 5, 6], [7]] = [0, 2, 1, 3, 6, 5, 4, 7] := rfl
  have step20 : afterEvent [[0, 1, 2], [3], [4, 5, 6], [7]] = [2, 1, 0, 3, 6, 5, 4, 7] := rfl
  have step21 : afterEvent [[0], [1], [2, 3], [4, 5, 6], [7]] = [0, 1, 3, 2, 6, 5, 4, 7] := rfl
  have step22 : afterEvent [[0], [1, 2, 3], [4, 5, 6], [7]] = [0, 3, 2, 1, 6, 5, 4, 7] := rfl
  have step23 : afterEvent [[0, 1, 2, 3], [4, 5, 6], [7]] = [3, 2, 1, 0, 6, 5, 4, 7] := rfl
  have step24 : afterEvent [[0], [1, 2], [3, 4, 5, 6], [7]] = [0, 2, 1, 6, 5, 4, 3, 7] := rfl
  have step25 : afterEvent [[0, 1, 2], [3, 4, 5, 6], [7]] = [2, 1, 0, 6, 5, 4, 3, 7] := rfl
  have step26 : afterEvent [[0], [1], [2, 3, 4, 5, 6], [7]] = [0, 1, 6, 5, 4, 3, 2, 7] := rfl
  have step27 : afterEvent [[0, 1], [2, 3, 4, 5, 6], [7]] = [1, 0, 6, 5, 4, 3, 2, 7] := rfl
  have step28 : afterEvent [[0], [1, 2, 3, 4, 5, 6], [7]] = [0, 6, 5, 4, 3, 2, 1, 7] := rfl
  have step29 : afterEvent [[0, 1, 2, 3, 4, 5, 6], [7]] = [6, 5, 4, 3, 2, 1, 0, 7] := rfl
  have step30 : afterEvent [[0, 1], [2], [3], [4], [5], [6, 7]] = [1, 0, 2, 3, 4, 5, 7, 6] := rfl
  have step31 : afterEvent [[0, 1, 2, 3], [4], [5], [6, 7]] = [3, 2, 1, 0, 4, 5, 7, 6] := rfl
  have step32 : afterEvent [[0], [1], [2], [3, 4], [5], [6, 7]] = [0, 1, 2, 4, 3, 5, 7, 6] := rfl
  have step33 : afterEvent [[0, 1, 2], [3, 4], [5], [6, 7]] = [2, 1, 0, 4, 3, 5, 7, 6] := rfl
  have step34 : afterEvent [[0, 1], [2, 3, 4], [5], [6, 7]] = [1, 0, 4, 3, 2, 5, 7, 6] := rfl
  have step35 : afterEvent [[0], [1, 2, 3, 4], [5], [6, 7]] = [0, 4, 3, 2, 1, 5, 7, 6] := rfl
  have step36 : afterEvent [[0, 1, 2, 3, 4], [5], [6, 7]] = [4, 3, 2, 1, 0, 5, 7, 6] := rfl
  have step37 : afterEvent [[0], [1], [2], [3], [4, 5], [6, 7]] = [0, 1, 2, 3, 5, 4, 7, 6] := rfl
  have step38 : afterEvent [[0, 1, 2], [3], [4, 5], [6, 7]] = [2, 1, 0, 3, 5, 4, 7, 6] := rfl
  have step39 : afterEvent [[0, 1], [2, 3], [4, 5], [6, 7]] = [1, 0, 3, 2, 5, 4, 7, 6] := rfl
  have step40 : afterEvent [[0], [1, 2, 3], [4, 5], [6, 7]] = [0, 3, 2, 1, 5, 4, 7, 6] := rfl
  have step41 : afterEvent [[0, 1, 2, 3], [4, 5], [6, 7]] = [3, 2, 1, 0, 5, 4, 7, 6] := rfl
  have step42 : afterEvent [[0, 1], [2], [3, 4, 5], [6, 7]] = [1, 0, 2, 5, 4, 3, 7, 6] := rfl
  have step43 : afterEvent [[0, 1, 2], [3, 4, 5], [6, 7]] = [2, 1, 0, 5, 4, 3, 7, 6] := rfl
  have step44 : afterEvent [[0], [1], [2, 3, 4, 5], [6, 7]] = [0, 1, 5, 4, 3, 2, 7, 6] := rfl
  have step45 : afterEvent [[0, 1], [2, 3, 4, 5], [6, 7]] = [1, 0, 5, 4, 3, 2, 7, 6] := rfl
  have step46 : afterEvent [[0], [1, 2, 3, 4, 5], [6, 7]] = [0, 5, 4, 3, 2, 1, 7, 6] := rfl
  have step47 : afterEvent [[0, 1, 2, 3, 4, 5], [6, 7]] = [5, 4, 3, 2, 1, 0, 7, 6] := rfl
  have step48 : afterEvent [[0], [1], [2], [3], [4], [5, 6, 7]] = [0, 1, 2, 3, 4, 7, 6, 5] := rfl
  have step49 : afterEvent [[0], [1, 2], [3], [4], [5, 6, 7]] = [0, 2, 1, 3, 4, 7, 6, 5] := rfl
  have step50 : afterEvent [[0, 1, 2], [3], [4], [5, 6, 7]] = [2, 1, 0, 3, 4, 7, 6, 5] := rfl
  have step51 : afterEvent [[0], [1], [2, 3], [4], [5, 6, 7]] = [0, 1, 3, 2, 4, 7, 6, 5] := rfl
  have step52 : afterEvent [[0], [1, 2, 3], [4], [5, 6, 7]] = [0, 3, 2, 1, 4, 7, 6, 5] := rfl
  have step53 : afterEvent [[0, 1, 2, 3], [4], [5, 6, 7]] = [3, 2, 1, 0, 4, 7, 6, 5] := rfl
  have step54 : afterEvent [[0, 1], [2], [3, 4], [5, 6, 7]] = [1, 0, 2, 4, 3, 7, 6, 5] := rfl
  have step55 : afterEvent [[0, 1, 2], [3, 4], [5, 6, 7]] = [2, 1, 0, 4, 3, 7, 6, 5] := rfl
  have step56 : afterEvent [[0], [1], [2, 3, 4], [5, 6, 7]] = [0, 1, 4, 3, 2, 7, 6, 5] := rfl
  have step57 : afterEvent [[0, 1], [2, 3, 4], [5, 6, 7]] = [1, 0, 4, 3, 2, 7, 6, 5] := rfl
  have step58 : afterEvent [[0], [1, 2, 3, 4], [5, 6, 7]] = [0, 4, 3, 2, 1, 7, 6, 5] := rfl
  have step59 : afterEvent [[0, 1, 2, 3, 4], [5, 6, 7]] = [4, 3, 2, 1, 0, 7, 6, 5] := rfl
  have step60 : afterEvent [[0], [1, 2], [3], [4, 5, 6, 7]] = [0, 2, 1, 3, 7, 6, 5, 4] := rfl
  have step61 : afterEvent [[0, 1, 2], [3], [4, 5, 6, 7]] = [2, 1, 0, 3, 7, 6, 5, 4] := rfl
  have step62 : afterEvent [[0], [1], [2, 3], [4, 5, 6, 7]] = [0, 1, 3, 2, 7, 6, 5, 4] := rfl
  have step63 : afterEvent [[0, 1], [2, 3], [4, 5, 6, 7]] = [1, 0, 3, 2, 7, 6, 5, 4] := rfl
  have step64 : afterEvent [[0], [1, 2, 3], [4, 5, 6, 7]] = [0, 3, 2, 1, 7, 6, 5, 4] := rfl
  have step65 : afterEvent [[0, 1, 2, 3], [4, 5, 6, 7]] = [3, 2, 1, 0, 7, 6, 5, 4] := rfl
  have step66 : afterEvent [[0], [1], [2], [3, 4, 5, 6, 7]] = [0, 1, 2, 7, 6, 5, 4, 3] := rfl
  have step67 : afterEvent [[0], [1, 2], [3, 4, 5, 6, 7]] = [0, 2, 1, 7, 6, 5, 4, 3] := rfl
  have step68 : afterEvent [[0, 1, 2], [3, 4, 5, 6, 7]] = [2, 1, 0, 7, 6, 5, 4, 3] := rfl
  have step69 : afterEvent [[0], [1], [2, 3, 4, 5, 6, 7]] = [0, 1, 7, 6, 5, 4, 3, 2] := rfl
  have step70 : afterEvent [[0, 1], [2, 3, 4, 5, 6, 7]] = [1, 0, 7, 6, 5, 4, 3, 2] := rfl
  have step71 : afterEvent [[0], [1, 2, 3, 4, 5, 6, 7]] = [0, 7, 6, 5, 4, 3, 2, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13, step14, step15, step16, step17, step18, step19, step20, step21, step22, step23, step24, step25, step26, step27, step28, step29, step30, step31, step32, step33, step34, step35, step36, step37, step38, step39, step40, step41, step42, step43, step44, step45, step46, step47, step48, step49, step50, step51, step52, step53, step54, step55, step56, step57, step58, step59, step60, step61, step62, step63, step64, step65, step66, step67, step68, step69, step70, step71]
  simp only [checked43, checked86, checked87, checked129, checked130, checked152, checked166, checked179, checked180, checked181, checked182, checked232, checked233, checked312, checked350, checked351, checked352, checked353, checked385, checked396, checked399, checked407, checked408, checked409, checked410, checked411, checked412, checked413, checked414, checked415, checked447, checked448, checked481, checked501, checked502, checked503, checked504, checked574, checked591, checked603, checked607, checked608, checked609, checked618, checked619, checked620, checked621, checked622, checked635, checked644, checked650, checked659, checked660, checked661, checked662, checked667, checked668, checked669, checked670, checked671, checked672, checked673, checked674, checked675, checked676, checked677, checked678, checked679, checked680, checked681, checked682, checked683, out684, List.append_assoc]

end MarkedDeterminantCoverage2
