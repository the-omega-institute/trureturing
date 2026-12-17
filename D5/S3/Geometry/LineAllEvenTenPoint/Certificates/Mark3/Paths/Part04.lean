/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/Paths/Part04
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/Paths/Part04.checked696
   digest: Combine exact sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.Paths.Part03

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0

attribute [local irreducible] fastSearch

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out696 : List Schedule := [] ++ (out695.map ([[1], [0, 4], [3], [6], [2, 7], [5]] :: ·) ++ [])

theorem checked696 : fastSearch 3 12 [1, 0, 4, 3, 6, 2, 7, 5] = out696 := by
  rewrite [fastSearch_step, next696]
  have terminal : [1, 0, 4, 3, 6, 2, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 4], [3], [6], [2, 7], [5]] = [1, 4, 0, 3, 6, 7, 2, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0]
  simp only [checked695, out696, List.append_assoc]

def out697 : List Schedule := [] ++ (out684.map ([[1], [0, 4], [3], [2, 6], [5], [7]] :: ·) ++
  out685.map ([[1], [0, 4], [3], [2], [6], [5, 7]] :: ·) ++
  out696.map ([[1], [0], [4], [3], [2, 6], [5, 7]] :: ·) ++ [])

theorem checked697 : fastSearch 3 13 [1, 0, 4, 3, 2, 6, 5, 7] = out697 := by
  rewrite [fastSearch_step, next697]
  have terminal : [1, 0, 4, 3, 2, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 4], [3], [2, 6], [5], [7]] = [1, 4, 0, 3, 6, 2, 5, 7] := rfl
  have step1 : afterEvent [[1], [0, 4], [3], [2], [6], [5, 7]] = [1, 4, 0, 3, 2, 6, 7, 5] := rfl
  have step2 : afterEvent [[1], [0], [4], [3], [2, 6], [5, 7]] = [1, 0, 4, 3, 6, 2, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked684, checked685, checked696, out697, List.append_assoc]

def out713 : List Schedule := [] ++ (out703.map ([[0], [6], [1, 3, 5], [2], [4], [7]] :: ·) ++
  out704.map ([[0, 6], [1], [3], [5], [2, 4], [7]] :: ·) ++
  out705.map ([[0, 6], [1, 3, 5], [2, 4], [7]] :: ·) ++
  out706.map ([[0, 6], [1], [3], [5], [2], [4, 7]] :: ·) ++
  out707.map ([[0, 6], [1, 3, 5], [2], [4, 7]] :: ·) ++
  out708.map ([[0], [6], [1], [3], [5], [2, 4, 7]] :: ·) ++
  out709.map ([[0], [6], [1, 3], [5], [2, 4, 7]] :: ·) ++
  out710.map ([[0], [6], [1], [3, 5], [2, 4, 7]] :: ·) ++
  out711.map ([[0], [6], [1, 3, 5], [2, 4, 7]] :: ·) ++
  out712.map ([[0, 6], [1, 3, 5], [2, 4, 7]] :: ·) ++ [])

theorem checked713 : fastSearch 3 11 [0, 6, 1, 3, 5, 2, 4, 7] = out713 := by
  rewrite [fastSearch_step, next713]
  have terminal : [0, 6, 1, 3, 5, 2, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [6], [1, 3, 5], [2], [4], [7]] = [0, 6, 5, 3, 1, 2, 4, 7] := rfl
  have step1 : afterEvent [[0, 6], [1], [3], [5], [2, 4], [7]] = [6, 0, 1, 3, 5, 4, 2, 7] := rfl
  have step2 : afterEvent [[0, 6], [1, 3, 5], [2, 4], [7]] = [6, 0, 5, 3, 1, 4, 2, 7] := rfl
  have step3 : afterEvent [[0, 6], [1], [3], [5], [2], [4, 7]] = [6, 0, 1, 3, 5, 2, 7, 4] := rfl
  have step4 : afterEvent [[0, 6], [1, 3, 5], [2], [4, 7]] = [6, 0, 5, 3, 1, 2, 7, 4] := rfl
  have step5 : afterEvent [[0], [6], [1], [3], [5], [2, 4, 7]] = [0, 6, 1, 3, 5, 7, 4, 2] := rfl
  have step6 : afterEvent [[0], [6], [1, 3], [5], [2, 4, 7]] = [0, 6, 3, 1, 5, 7, 4, 2] := rfl
  have step7 : afterEvent [[0], [6], [1], [3, 5], [2, 4, 7]] = [0, 6, 1, 5, 3, 7, 4, 2] := rfl
  have step8 : afterEvent [[0], [6], [1, 3, 5], [2, 4, 7]] = [0, 6, 5, 3, 1, 7, 4, 2] := rfl
  have step9 : afterEvent [[0, 6], [1, 3, 5], [2, 4, 7]] = [6, 0, 5, 3, 1, 7, 4, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked703, checked704, checked705, checked706, checked707, checked708, checked709, checked710, checked711, checked712, out713, List.append_assoc]

def out720 : List Schedule := [] ++ (out716.map ([[0, 1, 6], [3], [5], [2], [7], [4]] :: ·) ++
  out717.map ([[0, 1, 6], [3, 5], [2], [7], [4]] :: ·) ++
  out718.map ([[0, 1], [6], [3], [5], [2, 7], [4]] :: ·) ++
  out719.map ([[0], [1, 6], [3], [5], [2, 7], [4]] :: ·) ++ [])

theorem checked720 : fastSearch 3 11 [0, 1, 6, 3, 5, 2, 7, 4] = out720 := by
  rewrite [fastSearch_step, next720]
  have terminal : [0, 1, 6, 3, 5, 2, 7, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 6], [3], [5], [2], [7], [4]] = [6, 1, 0, 3, 5, 2, 7, 4] := rfl
  have step1 : afterEvent [[0, 1, 6], [3, 5], [2], [7], [4]] = [6, 1, 0, 5, 3, 2, 7, 4] := rfl
  have step2 : afterEvent [[0, 1], [6], [3], [5], [2, 7], [4]] = [1, 0, 6, 3, 5, 7, 2, 4] := rfl
  have step3 : afterEvent [[0], [1, 6], [3], [5], [2, 7], [4]] = [0, 6, 1, 3, 5, 7, 2, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked716, checked717, checked718, checked719, out720, List.append_assoc]

def out722 : List Schedule := [] ++ (out701.map ([[0, 1, 6], [3], [2], [5], [4], [7]] :: ·) ++
  out702.map ([[0, 1], [6], [3], [2, 5], [4], [7]] :: ·) ++
  out713.map ([[0], [1, 6], [3], [2, 5], [4], [7]] :: ·) ++
  out714.map ([[0, 1], [6], [3], [2], [5], [4, 7]] :: ·) ++
  out715.map ([[0], [1, 6], [3], [2], [5], [4, 7]] :: ·) ++
  out720.map ([[0], [1], [6], [3], [2, 5], [4, 7]] :: ·) ++
  out721.map ([[0, 1, 6], [3], [2, 5], [4, 7]] :: ·) ++ [])

theorem checked722 : fastSearch 3 12 [0, 1, 6, 3, 2, 5, 4, 7] = out722 := by
  rewrite [fastSearch_step, next722]
  have terminal : [0, 1, 6, 3, 2, 5, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 6], [3], [2], [5], [4], [7]] = [6, 1, 0, 3, 2, 5, 4, 7] := rfl
  have step1 : afterEvent [[0, 1], [6], [3], [2, 5], [4], [7]] = [1, 0, 6, 3, 5, 2, 4, 7] := rfl
  have step2 : afterEvent [[0], [1, 6], [3], [2, 5], [4], [7]] = [0, 6, 1, 3, 5, 2, 4, 7] := rfl
  have step3 : afterEvent [[0, 1], [6], [3], [2], [5], [4, 7]] = [1, 0, 6, 3, 2, 5, 7, 4] := rfl
  have step4 : afterEvent [[0], [1, 6], [3], [2], [5], [4, 7]] = [0, 6, 1, 3, 2, 5, 7, 4] := rfl
  have step5 : afterEvent [[0], [1], [6], [3], [2, 5], [4, 7]] = [0, 1, 6, 3, 5, 2, 7, 4] := rfl
  have step6 : afterEvent [[0, 1, 6], [3], [2, 5], [4, 7]] = [6, 1, 0, 3, 5, 2, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked701, checked702, checked713, checked714, checked715, checked720, checked721, out722, List.append_assoc]

def out725 : List Schedule := [] ++ (out714.map ([[1], [0], [2, 3, 6], [5], [7], [4]] :: ·) ++
  out485.map ([[1], [0, 2], [3], [6], [5, 7], [4]] :: ·) ++
  out724.map ([[1], [0, 2, 3, 6], [5, 7], [4]] :: ·) ++ [])

theorem checked725 : fastSearch 3 12 [1, 0, 2, 3, 6, 5, 7, 4] = out725 := by
  rewrite [fastSearch_step, next725]
  have terminal : [1, 0, 2, 3, 6, 5, 7, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0], [2, 3, 6], [5], [7], [4]] = [1, 0, 6, 3, 2, 5, 7, 4] := rfl
  have step1 : afterEvent [[1], [0, 2], [3], [6], [5, 7], [4]] = [1, 2, 0, 3, 6, 7, 5, 4] := rfl
  have step2 : afterEvent [[1], [0, 2, 3, 6], [5, 7], [4]] = [1, 6, 3, 2, 0, 7, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked714, checked485, checked724, out725, List.append_assoc]

def out732 : List Schedule := [] ++ (out726.map ([[0, 2, 6], [3], [1], [5], [7], [4]] :: ·) ++
  out727.map ([[0, 2], [6], [3], [1, 5], [7], [4]] :: ·) ++
  out728.map ([[0], [2, 6], [3], [1, 5], [7], [4]] :: ·) ++
  out581.map ([[0, 2], [6], [3], [1], [5, 7], [4]] :: ·) ++
  out729.map ([[0], [2, 6], [3], [1], [5, 7], [4]] :: ·) ++
  out730.map ([[0], [2], [6], [3], [1, 5, 7], [4]] :: ·) ++
  out731.map ([[0, 2, 6], [3], [1, 5, 7], [4]] :: ·) ++ [])

theorem checked732 : fastSearch 3 11 [0, 2, 6, 3, 1, 5, 7, 4] = out732 := by
  rewrite [fastSearch_step, next732]
  have terminal : [0, 2, 6, 3, 1, 5, 7, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 6], [3], [1], [5], [7], [4]] = [6, 2, 0, 3, 1, 5, 7, 4] := rfl
  have step1 : afterEvent [[0, 2], [6], [3], [1, 5], [7], [4]] = [2, 0, 6, 3, 5, 1, 7, 4] := rfl
  have step2 : afterEvent [[0], [2, 6], [3], [1, 5], [7], [4]] = [0, 6, 2, 3, 5, 1, 7, 4] := rfl
  have step3 : afterEvent [[0, 2], [6], [3], [1], [5, 7], [4]] = [2, 0, 6, 3, 1, 7, 5, 4] := rfl
  have step4 : afterEvent [[0], [2, 6], [3], [1], [5, 7], [4]] = [0, 6, 2, 3, 1, 7, 5, 4] := rfl
  have step5 : afterEvent [[0], [2], [6], [3], [1, 5, 7], [4]] = [0, 2, 6, 3, 7, 5, 1, 4] := rfl
  have step6 : afterEvent [[0, 2, 6], [3], [1, 5, 7], [4]] = [6, 2, 0, 3, 7, 5, 1, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked726, checked727, checked728, checked581, checked729, checked730, checked731, out732, List.append_assoc]

def out733 : List Schedule := [] ++ (out732.map ([[0], [2], [1, 3, 6], [5], [7], [4]] :: ·) ++
  out585.map ([[0, 2], [1], [3], [6], [5, 7], [4]] :: ·) ++
  out589.map ([[0, 2], [1, 3, 6], [5, 7], [4]] :: ·) ++ [])

theorem checked733 : fastSearch 3 12 [0, 2, 1, 3, 6, 5, 7, 4] = out733 := by
  rewrite [fastSearch_step, next733]
  have terminal : [0, 2, 1, 3, 6, 5, 7, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [2], [1, 3, 6], [5], [7], [4]] = [0, 2, 6, 3, 1, 5, 7, 4] := rfl
  have step1 : afterEvent [[0, 2], [1], [3], [6], [5, 7], [4]] = [2, 0, 1, 3, 6, 7, 5, 4] := rfl
  have step2 : afterEvent [[0, 2], [1, 3, 6], [5, 7], [4]] = [2, 0, 6, 3, 1, 7, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked732, checked585, checked589, out733, List.append_assoc]

def out738 : List Schedule := [] ++ (out7.map ([[0, 1, 2], [3], [6], [5], [4], [7]] :: ·) ++
  out700.map ([[0, 1, 2], [3, 6], [5], [4], [7]] :: ·) ++
  out722.map ([[0], [1], [2, 3, 6], [5], [4], [7]] :: ·) ++
  out723.map ([[0, 1, 2, 3, 6], [5], [4], [7]] :: ·) ++
  out725.map ([[0, 1], [2], [3], [6], [5], [4, 7]] :: ·) ++
  out733.map ([[0], [1, 2], [3], [6], [5], [4, 7]] :: ·) ++
  out734.map ([[0, 1, 2, 3], [6], [5], [4, 7]] :: ·) ++
  out735.map ([[0, 1], [2, 3, 6], [5], [4, 7]] :: ·) ++
  out736.map ([[0], [1, 2, 3, 6], [5], [4, 7]] :: ·) ++
  out737.map ([[0, 1, 2, 3, 6], [5], [4, 7]] :: ·) ++ [])

theorem checked738 : fastSearch 3 13 [0, 1, 2, 3, 6, 5, 4, 7] = out738 := by
  rewrite [fastSearch_step, next738]
  have terminal : [0, 1, 2, 3, 6, 5, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 2], [3], [6], [5], [4], [7]] = [2, 1, 0, 3, 6, 5, 4, 7] := rfl
  have step1 : afterEvent [[0, 1, 2], [3, 6], [5], [4], [7]] = [2, 1, 0, 6, 3, 5, 4, 7] := rfl
  have step2 : afterEvent [[0], [1], [2, 3, 6], [5], [4], [7]] = [0, 1, 6, 3, 2, 5, 4, 7] := rfl
  have step3 : afterEvent [[0, 1, 2, 3, 6], [5], [4], [7]] = [6, 3, 2, 1, 0, 5, 4, 7] := rfl
  have step4 : afterEvent [[0, 1], [2], [3], [6], [5], [4, 7]] = [1, 0, 2, 3, 6, 5, 7, 4] := rfl
  have step5 : afterEvent [[0], [1, 2], [3], [6], [5], [4, 7]] = [0, 2, 1, 3, 6, 5, 7, 4] := rfl
  have step6 : afterEvent [[0, 1, 2, 3], [6], [5], [4, 7]] = [3, 2, 1, 0, 6, 5, 7, 4] := rfl
  have step7 : afterEvent [[0, 1], [2, 3, 6], [5], [4, 7]] = [1, 0, 6, 3, 2, 5, 7, 4] := rfl
  have step8 : afterEvent [[0], [1, 2, 3, 6], [5], [4, 7]] = [0, 6, 3, 2, 1, 5, 7, 4] := rfl
  have step9 : afterEvent [[0, 1, 2, 3, 6], [5], [4, 7]] = [6, 3, 2, 1, 0, 5, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked7, checked700, checked722, checked723, checked725, checked733, checked734, checked735, checked736, checked737, out738, List.append_assoc]

def out747 : List Schedule := [] ++ (out740.map ([[1, 6], [3], [0, 2], [5], [4], [7]] :: ·) ++
  out741.map ([[1, 6], [3], [0], [2, 5], [4], [7]] :: ·) ++
  out742.map ([[1], [6], [3], [0, 2, 5], [4], [7]] :: ·) ++
  out743.map ([[1, 6], [3], [0], [2], [5], [4, 7]] :: ·) ++
  out744.map ([[1], [6], [3], [0, 2], [5], [4, 7]] :: ·) ++
  out745.map ([[1], [6], [3], [0], [2, 5], [4, 7]] :: ·) ++
  out746.map ([[1, 6], [3], [0, 2, 5], [4, 7]] :: ·) ++ [])

theorem checked747 : fastSearch 3 11 [1, 6, 3, 0, 2, 5, 4, 7] = out747 := by
  rewrite [fastSearch_step, next747]
  have terminal : [1, 6, 3, 0, 2, 5, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 6], [3], [0, 2], [5], [4], [7]] = [6, 1, 3, 2, 0, 5, 4, 7] := rfl
  have step1 : afterEvent [[1, 6], [3], [0], [2, 5], [4], [7]] = [6, 1, 3, 0, 5, 2, 4, 7] := rfl
  have step2 : afterEvent [[1], [6], [3], [0, 2, 5], [4], [7]] = [1, 6, 3, 5, 2, 0, 4, 7] := rfl
  have step3 : afterEvent [[1, 6], [3], [0], [2], [5], [4, 7]] = [6, 1, 3, 0, 2, 5, 7, 4] := rfl
  have step4 : afterEvent [[1], [6], [3], [0, 2], [5], [4, 7]] = [1, 6, 3, 2, 0, 5, 7, 4] := rfl
  have step5 : afterEvent [[1], [6], [3], [0], [2, 5], [4, 7]] = [1, 6, 3, 0, 5, 2, 7, 4] := rfl
  have step6 : afterEvent [[1, 6], [3], [0, 2, 5], [4, 7]] = [6, 1, 3, 5, 2, 0, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked740, checked741, checked742, checked743, checked744, checked745, checked746, out747, List.append_assoc]

def out750 : List Schedule := [] ++ (out747.map ([[1], [0, 3, 6], [2], [5], [4], [7]] :: ·) ++
  out748.map ([[1], [0], [3], [6], [2, 5], [4, 7]] :: ·) ++
  out749.map ([[1], [0, 3, 6], [2, 5], [4, 7]] :: ·) ++ [])

theorem checked750 : fastSearch 3 12 [1, 0, 3, 6, 2, 5, 4, 7] = out750 := by
  rewrite [fastSearch_step, next750]
  have terminal : [1, 0, 3, 6, 2, 5, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 3, 6], [2], [5], [4], [7]] = [1, 6, 3, 0, 2, 5, 4, 7] := rfl
  have step1 : afterEvent [[1], [0], [3], [6], [2, 5], [4, 7]] = [1, 0, 3, 6, 5, 2, 7, 4] := rfl
  have step2 : afterEvent [[1], [0, 3, 6], [2, 5], [4, 7]] = [1, 6, 3, 0, 5, 2, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked747, checked748, checked749, out750, List.append_assoc]

def out762 : List Schedule := [] ++ (out752.map ([[0], [1, 3, 6], [2], [5], [7], [4]] :: ·) ++
  out748.map ([[0, 1], [3], [6], [2, 5], [7], [4]] :: ·) ++
  out753.map ([[0, 1, 3, 6], [2, 5], [7], [4]] :: ·) ++
  out754.map ([[0, 1], [3], [6], [2], [5, 7], [4]] :: ·) ++
  out755.map ([[0, 1, 3, 6], [2], [5, 7], [4]] :: ·) ++
  out756.map ([[0], [1], [3], [6], [2, 5, 7], [4]] :: ·) ++
  out757.map ([[0], [1, 3], [6], [2, 5, 7], [4]] :: ·) ++
  out758.map ([[0, 1, 3], [6], [2, 5, 7], [4]] :: ·) ++
  out759.map ([[0], [1], [3, 6], [2, 5, 7], [4]] :: ·) ++
  out760.map ([[0], [1, 3, 6], [2, 5, 7], [4]] :: ·) ++
  out761.map ([[0, 1, 3, 6], [2, 5, 7], [4]] :: ·) ++ [])

theorem checked762 : fastSearch 3 12 [0, 1, 3, 6, 2, 5, 7, 4] = out762 := by
  rewrite [fastSearch_step, next762]
  have terminal : [0, 1, 3, 6, 2, 5, 7, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [1, 3, 6], [2], [5], [7], [4]] = [0, 6, 3, 1, 2, 5, 7, 4] := rfl
  have step1 : afterEvent [[0, 1], [3], [6], [2, 5], [7], [4]] = [1, 0, 3, 6, 5, 2, 7, 4] := rfl
  have step2 : afterEvent [[0, 1, 3, 6], [2, 5], [7], [4]] = [6, 3, 1, 0, 5, 2, 7, 4] := rfl
  have step3 : afterEvent [[0, 1], [3], [6], [2], [5, 7], [4]] = [1, 0, 3, 6, 2, 7, 5, 4] := rfl
  have step4 : afterEvent [[0, 1, 3, 6], [2], [5, 7], [4]] = [6, 3, 1, 0, 2, 7, 5, 4] := rfl
  have step5 : afterEvent [[0], [1], [3], [6], [2, 5, 7], [4]] = [0, 1, 3, 6, 7, 5, 2, 4] := rfl
  have step6 : afterEvent [[0], [1, 3], [6], [2, 5, 7], [4]] = [0, 3, 1, 6, 7, 5, 2, 4] := rfl
  have step7 : afterEvent [[0, 1, 3], [6], [2, 5, 7], [4]] = [3, 1, 0, 6, 7, 5, 2, 4] := rfl
  have step8 : afterEvent [[0], [1], [3, 6], [2, 5, 7], [4]] = [0, 1, 6, 3, 7, 5, 2, 4] := rfl
  have step9 : afterEvent [[0], [1, 3, 6], [2, 5, 7], [4]] = [0, 6, 3, 1, 7, 5, 2, 4] := rfl
  have step10 : afterEvent [[0, 1, 3, 6], [2, 5, 7], [4]] = [6, 3, 1, 0, 7, 5, 2, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked752, checked748, checked753, checked754, checked755, checked756, checked757, checked758, checked759, checked760, checked761, out762, List.append_assoc]

def out765 : List Schedule := [] ++ (out763.map ([[3], [1], [0, 6], [2, 5], [7], [4]] :: ·) ++
  out764.map ([[3], [1], [0, 6], [2], [5, 7], [4]] :: ·) ++
  out758.map ([[3], [1], [0], [6], [2, 5, 7], [4]] :: ·) ++ [])

theorem checked765 : fastSearch 3 12 [3, 1, 0, 6, 2, 5, 7, 4] = out765 := by
  rewrite [fastSearch_step, next765]
  have terminal : [3, 1, 0, 6, 2, 5, 7, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [1], [0, 6], [2, 5], [7], [4]] = [3, 1, 6, 0, 5, 2, 7, 4] := rfl
  have step1 : afterEvent [[3], [1], [0, 6], [2], [5, 7], [4]] = [3, 1, 6, 0, 2, 7, 5, 4] := rfl
  have step2 : afterEvent [[3], [1], [0], [6], [2, 5, 7], [4]] = [3, 1, 0, 6, 7, 5, 2, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked763, checked764, checked758, out765, List.append_assoc]

def out766 : List Schedule := [] ++ (out750.map ([[0, 1], [3], [2, 6], [5], [4], [7]] :: ·) ++
  out751.map ([[0, 1], [3], [2], [6], [5], [4, 7]] :: ·) ++
  out762.map ([[0], [1], [3], [2, 6], [5], [4, 7]] :: ·) ++
  out765.map ([[0, 1, 3], [2, 6], [5], [4, 7]] :: ·) ++ [])

theorem checked766 : fastSearch 3 13 [0, 1, 3, 2, 6, 5, 4, 7] = out766 := by
  rewrite [fastSearch_step, next766]
  have terminal : [0, 1, 3, 2, 6, 5, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1], [3], [2, 6], [5], [4], [7]] = [1, 0, 3, 6, 2, 5, 4, 7] := rfl
  have step1 : afterEvent [[0, 1], [3], [2], [6], [5], [4, 7]] = [1, 0, 3, 2, 6, 5, 7, 4] := rfl
  have step2 : afterEvent [[0], [1], [3], [2, 6], [5], [4, 7]] = [0, 1, 3, 6, 2, 5, 7, 4] := rfl
  have step3 : afterEvent [[0, 1, 3], [2, 6], [5], [4, 7]] = [3, 1, 0, 6, 2, 5, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked750, checked751, checked762, checked765, out766, List.append_assoc]

def out782 : List Schedule := [] ++ (out777.map ([[1, 2, 4], [3], [0], [7], [5], [6]] :: ·) ++
  out778.map ([[1, 2], [4], [3], [0, 7], [5], [6]] :: ·) ++
  out779.map ([[1], [2, 4], [3], [0, 7], [5], [6]] :: ·) ++
  out495.map ([[1, 2], [4], [3], [0], [7], [5, 6]] :: ·) ++
  out496.map ([[1], [2, 4], [3], [0], [7], [5, 6]] :: ·) ++
  out780.map ([[1], [2], [4], [3], [0, 7], [5, 6]] :: ·) ++
  out781.map ([[1, 2, 4], [3], [0, 7], [5, 6]] :: ·) ++ [])

theorem checked782 : fastSearch 3 11 [1, 2, 4, 3, 0, 7, 5, 6] = out782 := by
  rewrite [fastSearch_step, next782]
  have terminal : [1, 2, 4, 3, 0, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2, 4], [3], [0], [7], [5], [6]] = [4, 2, 1, 3, 0, 7, 5, 6] := rfl
  have step1 : afterEvent [[1, 2], [4], [3], [0, 7], [5], [6]] = [2, 1, 4, 3, 7, 0, 5, 6] := rfl
  have step2 : afterEvent [[1], [2, 4], [3], [0, 7], [5], [6]] = [1, 4, 2, 3, 7, 0, 5, 6] := rfl
  have step3 : afterEvent [[1, 2], [4], [3], [0], [7], [5, 6]] = [2, 1, 4, 3, 0, 7, 6, 5] := rfl
  have step4 : afterEvent [[1], [2, 4], [3], [0], [7], [5, 6]] = [1, 4, 2, 3, 0, 7, 6, 5] := rfl
  have step5 : afterEvent [[1], [2], [4], [3], [0, 7], [5, 6]] = [1, 2, 4, 3, 7, 0, 6, 5] := rfl
  have step6 : afterEvent [[1, 2, 4], [3], [0, 7], [5, 6]] = [4, 2, 1, 3, 7, 0, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked777, checked778, checked779, checked495, checked496, checked780, checked781, out782, List.append_assoc]

def out789 : List Schedule := [] ++ (out783.map ([[2], [1, 7], [3], [0, 4], [5], [6]] :: ·) ++
  out784.map ([[2], [1, 7], [3], [0], [4, 5], [6]] :: ·) ++
  out785.map ([[2], [1], [7], [3], [0, 4, 5], [6]] :: ·) ++
  out786.map ([[2], [1, 7], [3], [0], [4], [5, 6]] :: ·) ++
  out787.map ([[2], [1], [7], [3], [0, 4], [5, 6]] :: ·) ++
  out788.map ([[2], [1], [7], [3], [0], [4, 5, 6]] :: ·) ++ [])

theorem checked789 : fastSearch 3 10 [2, 1, 7, 3, 0, 4, 5, 6] = out789 := by
  rewrite [fastSearch_step, next789]
  have terminal : [2, 1, 7, 3, 0, 4, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 7], [3], [0, 4], [5], [6]] = [2, 7, 1, 3, 4, 0, 5, 6] := rfl
  have step1 : afterEvent [[2], [1, 7], [3], [0], [4, 5], [6]] = [2, 7, 1, 3, 0, 5, 4, 6] := rfl
  have step2 : afterEvent [[2], [1], [7], [3], [0, 4, 5], [6]] = [2, 1, 7, 3, 5, 4, 0, 6] := rfl
  have step3 : afterEvent [[2], [1, 7], [3], [0], [4], [5, 6]] = [2, 7, 1, 3, 0, 4, 6, 5] := rfl
  have step4 : afterEvent [[2], [1], [7], [3], [0, 4], [5, 6]] = [2, 1, 7, 3, 4, 0, 6, 5] := rfl
  have step5 : afterEvent [[2], [1], [7], [3], [0], [4, 5, 6]] = [2, 1, 7, 3, 0, 6, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5]
  simp only [checked783, checked784, checked785, checked786, checked787, checked788, out789, List.append_assoc]

def out793 : List Schedule := [] ++ (out789.map ([[2], [1], [0, 3, 7], [4], [5], [6]] :: ·) ++
  out790.map ([[2], [1], [0], [3], [7], [4, 5, 6]] :: ·) ++
  out528.map ([[2], [1], [0, 3], [7], [4, 5, 6]] :: ·) ++
  out791.map ([[2], [1], [0], [3, 7], [4, 5, 6]] :: ·) ++
  out792.map ([[2], [1], [0, 3, 7], [4, 5, 6]] :: ·) ++ [])

theorem checked793 : fastSearch 3 11 [2, 1, 0, 3, 7, 4, 5, 6] = out793 := by
  rewrite [fastSearch_step, next793]
  have terminal : [2, 1, 0, 3, 7, 4, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0, 3, 7], [4], [5], [6]] = [2, 1, 7, 3, 0, 4, 5, 6] := rfl
  have step1 : afterEvent [[2], [1], [0], [3], [7], [4, 5, 6]] = [2, 1, 0, 3, 7, 6, 5, 4] := rfl
  have step2 : afterEvent [[2], [1], [0, 3], [7], [4, 5, 6]] = [2, 1, 3, 0, 7, 6, 5, 4] := rfl
  have step3 : afterEvent [[2], [1], [0], [3, 7], [4, 5, 6]] = [2, 1, 0, 7, 3, 6, 5, 4] := rfl
  have step4 : afterEvent [[2], [1], [0, 3, 7], [4, 5, 6]] = [2, 1, 7, 3, 0, 6, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4]
  simp only [checked789, checked790, checked528, checked791, checked792, out793, List.append_assoc]

def out801 : List Schedule := [] ++ (out795.map ([[1, 2, 7], [3], [0], [4], [6], [5]] :: ·) ++
  out787.map ([[1, 2], [7], [3], [0, 4], [6], [5]] :: ·) ++
  out796.map ([[1], [2, 7], [3], [0, 4], [6], [5]] :: ·) ++
  out797.map ([[1, 2], [7], [3], [0], [4, 6], [5]] :: ·) ++
  out798.map ([[1], [2, 7], [3], [0], [4, 6], [5]] :: ·) ++
  out799.map ([[1], [2], [7], [3], [0, 4, 6], [5]] :: ·) ++
  out800.map ([[1, 2, 7], [3], [0, 4, 6], [5]] :: ·) ++ [])

theorem checked801 : fastSearch 3 10 [1, 2, 7, 3, 0, 4, 6, 5] = out801 := by
  rewrite [fastSearch_step, next801]
  have terminal : [1, 2, 7, 3, 0, 4, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2, 7], [3], [0], [4], [6], [5]] = [7, 2, 1, 3, 0, 4, 6, 5] := rfl
  have step1 : afterEvent [[1, 2], [7], [3], [0, 4], [6], [5]] = [2, 1, 7, 3, 4, 0, 6, 5] := rfl
  have step2 : afterEvent [[1], [2, 7], [3], [0, 4], [6], [5]] = [1, 7, 2, 3, 4, 0, 6, 5] := rfl
  have step3 : afterEvent [[1, 2], [7], [3], [0], [4, 6], [5]] = [2, 1, 7, 3, 0, 6, 4, 5] := rfl
  have step4 : afterEvent [[1], [2, 7], [3], [0], [4, 6], [5]] = [1, 7, 2, 3, 0, 6, 4, 5] := rfl
  have step5 : afterEvent [[1], [2], [7], [3], [0, 4, 6], [5]] = [1, 2, 7, 3, 6, 4, 0, 5] := rfl
  have step6 : afterEvent [[1, 2, 7], [3], [0, 4, 6], [5]] = [7, 2, 1, 3, 6, 4, 0, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked795, checked787, checked796, checked797, checked798, checked799, checked800, out801, List.append_assoc]

def out803 : List Schedule := [] ++ (out801.map ([[1], [2], [0, 3, 7], [4], [6], [5]] :: ·) ++
  out525.map ([[1, 2], [0], [3], [7], [4, 6], [5]] :: ·) ++
  out802.map ([[1, 2], [0, 3, 7], [4, 6], [5]] :: ·) ++ [])

theorem checked803 : fastSearch 3 11 [1, 2, 0, 3, 7, 4, 6, 5] = out803 := by
  rewrite [fastSearch_step, next803]
  have terminal : [1, 2, 0, 3, 7, 4, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [2], [0, 3, 7], [4], [6], [5]] = [1, 2, 7, 3, 0, 4, 6, 5] := rfl
  have step1 : afterEvent [[1, 2], [0], [3], [7], [4, 6], [5]] = [2, 1, 0, 3, 7, 6, 4, 5] := rfl
  have step2 : afterEvent [[1, 2], [0, 3, 7], [4, 6], [5]] = [2, 1, 7, 3, 0, 6, 4, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked801, checked525, checked802, out803, List.append_assoc]

def out808 : List Schedule := [] ++ (out782.map ([[1], [2], [0, 3, 4], [7], [5], [6]] :: ·) ++
  out793.map ([[1, 2], [0], [3], [4, 7], [5], [6]] :: ·) ++
  out794.map ([[1, 2], [0, 3, 4, 7], [5], [6]] :: ·) ++
  out501.map ([[1, 2], [0], [3], [4], [7], [5, 6]] :: ·) ++
  out5.map ([[1, 2], [0, 3, 4], [7], [5, 6]] :: ·) ++
  out803.map ([[1], [2], [0], [3], [4, 7], [5, 6]] :: ·) ++
  out804.map ([[1, 2], [0, 3], [4, 7], [5, 6]] :: ·) ++
  out805.map ([[1, 2], [0], [3, 4, 7], [5, 6]] :: ·) ++
  out806.map ([[1], [2], [0, 3, 4, 7], [5, 6]] :: ·) ++
  out807.map ([[1, 2], [0, 3, 4, 7], [5, 6]] :: ·) ++ [])

theorem checked808 : fastSearch 3 12 [1, 2, 0, 3, 4, 7, 5, 6] = out808 := by
  rewrite [fastSearch_step, next808]
  have terminal : [1, 2, 0, 3, 4, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [2], [0, 3, 4], [7], [5], [6]] = [1, 2, 4, 3, 0, 7, 5, 6] := rfl
  have step1 : afterEvent [[1, 2], [0], [3], [4, 7], [5], [6]] = [2, 1, 0, 3, 7, 4, 5, 6] := rfl
  have step2 : afterEvent [[1, 2], [0, 3, 4, 7], [5], [6]] = [2, 1, 7, 4, 3, 0, 5, 6] := rfl
  have step3 : afterEvent [[1, 2], [0], [3], [4], [7], [5, 6]] = [2, 1, 0, 3, 4, 7, 6, 5] := rfl
  have step4 : afterEvent [[1, 2], [0, 3, 4], [7], [5, 6]] = [2, 1, 4, 3, 0, 7, 6, 5] := rfl
  have step5 : afterEvent [[1], [2], [0], [3], [4, 7], [5, 6]] = [1, 2, 0, 3, 7, 4, 6, 5] := rfl
  have step6 : afterEvent [[1, 2], [0, 3], [4, 7], [5, 6]] = [2, 1, 3, 0, 7, 4, 6, 5] := rfl
  have step7 : afterEvent [[1, 2], [0], [3, 4, 7], [5, 6]] = [2, 1, 0, 7, 4, 3, 6, 5] := rfl
  have step8 : afterEvent [[1], [2], [0, 3, 4, 7], [5, 6]] = [1, 2, 7, 4, 3, 0, 6, 5] := rfl
  have step9 : afterEvent [[1, 2], [0, 3, 4, 7], [5, 6]] = [2, 1, 7, 4, 3, 0, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked782, checked793, checked794, checked501, checked5, checked803, checked804, checked805, checked806, checked807, out808, List.append_assoc]

def out812 : List Schedule := [] ++ (out810.map ([[1], [0], [2, 3, 7], [5], [4], [6]] :: ·) ++
  out293.map ([[1], [0, 2], [3], [7], [5], [4, 6]] :: ·) ++
  out811.map ([[1], [0, 2, 3, 7], [5], [4, 6]] :: ·) ++ [])

theorem checked812 : fastSearch 3 12 [1, 0, 2, 3, 7, 5, 4, 6] = out812 := by
  rewrite [fastSearch_step, next812]
  have terminal : [1, 0, 2, 3, 7, 5, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0], [2, 3, 7], [5], [4], [6]] = [1, 0, 7, 3, 2, 5, 4, 6] := rfl
  have step1 : afterEvent [[1], [0, 2], [3], [7], [5], [4, 6]] = [1, 2, 0, 3, 7, 5, 6, 4] := rfl
  have step2 : afterEvent [[1], [0, 2, 3, 7], [5], [4, 6]] = [1, 7, 3, 2, 0, 5, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked810, checked293, checked811, out812, List.append_assoc]

def out818 : List Schedule := [] ++ (out175.map ([[1], [0], [2, 3, 4], [5], [7], [6]] :: ·) ++
  out291.map ([[1], [0, 2], [3], [4, 5], [7], [6]] :: ·) ++
  out776.map ([[1], [0, 2, 3, 4, 5], [7], [6]] :: ·) ++
  out808.map ([[1], [0, 2], [3], [4], [5, 7], [6]] :: ·) ++
  out809.map ([[1], [0, 2, 3, 4], [5, 7], [6]] :: ·) ++
  out812.map ([[1], [0], [2], [3], [4, 5, 7], [6]] :: ·) ++
  out813.map ([[1], [0], [2, 3], [4, 5, 7], [6]] :: ·) ++
  out814.map ([[1], [0, 2, 3], [4, 5, 7], [6]] :: ·) ++
  out815.map ([[1], [0, 2], [3, 4, 5, 7], [6]] :: ·) ++
  out816.map ([[1], [0], [2, 3, 4, 5, 7], [6]] :: ·) ++
  out817.map ([[1], [0, 2, 3, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked818 : fastSearch 3 13 [1, 0, 2, 3, 4, 5, 7, 6] = out818 := by
  rewrite [fastSearch_step, next818]
  have terminal : [1, 0, 2, 3, 4, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0], [2, 3, 4], [5], [7], [6]] = [1, 0, 4, 3, 2, 5, 7, 6] := rfl
  have step1 : afterEvent [[1], [0, 2], [3], [4, 5], [7], [6]] = [1, 2, 0, 3, 5, 4, 7, 6] := rfl
  have step2 : afterEvent [[1], [0, 2, 3, 4, 5], [7], [6]] = [1, 5, 4, 3, 2, 0, 7, 6] := rfl
  have step3 : afterEvent [[1], [0, 2], [3], [4], [5, 7], [6]] = [1, 2, 0, 3, 4, 7, 5, 6] := rfl
  have step4 : afterEvent [[1], [0, 2, 3, 4], [5, 7], [6]] = [1, 4, 3, 2, 0, 7, 5, 6] := rfl
  have step5 : afterEvent [[1], [0], [2], [3], [4, 5, 7], [6]] = [1, 0, 2, 3, 7, 5, 4, 6] := rfl
  have step6 : afterEvent [[1], [0], [2, 3], [4, 5, 7], [6]] = [1, 0, 3, 2, 7, 5, 4, 6] := rfl
  have step7 : afterEvent [[1], [0, 2, 3], [4, 5, 7], [6]] = [1, 3, 2, 0, 7, 5, 4, 6] := rfl
  have step8 : afterEvent [[1], [0, 2], [3, 4, 5, 7], [6]] = [1, 2, 0, 7, 5, 4, 3, 6] := rfl
  have step9 : afterEvent [[1], [0], [2, 3, 4, 5, 7], [6]] = [1, 0, 7, 5, 4, 3, 2, 6] := rfl
  have step10 : afterEvent [[1], [0, 2, 3, 4, 5, 7], [6]] = [1, 7, 5, 4, 3, 2, 0, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked175, checked291, checked776, checked808, checked809, checked812, checked813, checked814, checked815, checked816, checked817, out818, List.append_assoc]

def out830 : List Schedule := [] ++ (out820.map ([[2], [4], [0, 3, 5], [7], [1], [6]] :: ·) ++
  out821.map ([[2, 4], [0], [3], [5, 7], [1], [6]] :: ·) ++
  out822.map ([[2, 4], [0, 3, 5, 7], [1], [6]] :: ·) ++
  out823.map ([[2, 4], [0], [3], [5], [7], [1, 6]] :: ·) ++
  out824.map ([[2, 4], [0, 3, 5], [7], [1, 6]] :: ·) ++
  out825.map ([[2], [4], [0], [3], [5, 7], [1, 6]] :: ·) ++
  out826.map ([[2, 4], [0, 3], [5, 7], [1, 6]] :: ·) ++
  out827.map ([[2, 4], [0], [3, 5, 7], [1, 6]] :: ·) ++
  out828.map ([[2], [4], [0, 3, 5, 7], [1, 6]] :: ·) ++
  out829.map ([[2, 4], [0, 3, 5, 7], [1, 6]] :: ·) ++ [])

theorem checked830 : fastSearch 3 10 [2, 4, 0, 3, 5, 7, 1, 6] = out830 := by
  rewrite [fastSearch_step, next830]
  have terminal : [2, 4, 0, 3, 5, 7, 1, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [4], [0, 3, 5], [7], [1], [6]] = [2, 4, 5, 3, 0, 7, 1, 6] := rfl
  have step1 : afterEvent [[2, 4], [0], [3], [5, 7], [1], [6]] = [4, 2, 0, 3, 7, 5, 1, 6] := rfl
  have step2 : afterEvent [[2, 4], [0, 3, 5, 7], [1], [6]] = [4, 2, 7, 5, 3, 0, 1, 6] := rfl
  have step3 : afterEvent [[2, 4], [0], [3], [5], [7], [1, 6]] = [4, 2, 0, 3, 5, 7, 6, 1] := rfl
  have step4 : afterEvent [[2, 4], [0, 3, 5], [7], [1, 6]] = [4, 2, 5, 3, 0, 7, 6, 1] := rfl
  have step5 : afterEvent [[2], [4], [0], [3], [5, 7], [1, 6]] = [2, 4, 0, 3, 7, 5, 6, 1] := rfl
  have step6 : afterEvent [[2, 4], [0, 3], [5, 7], [1, 6]] = [4, 2, 3, 0, 7, 5, 6, 1] := rfl
  have step7 : afterEvent [[2, 4], [0], [3, 5, 7], [1, 6]] = [4, 2, 0, 7, 5, 3, 6, 1] := rfl
  have step8 : afterEvent [[2], [4], [0, 3, 5, 7], [1, 6]] = [2, 4, 7, 5, 3, 0, 6, 1] := rfl
  have step9 : afterEvent [[2, 4], [0, 3, 5, 7], [1, 6]] = [4, 2, 7, 5, 3, 0, 6, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked820, checked821, checked822, checked823, checked824, checked825, checked826, checked827, checked828, checked829, out830, List.append_assoc]

def out831 : List Schedule := [] ++ (out830.map ([[2], [0, 4], [3], [5], [1, 7], [6]] :: ·) ++ [])

theorem checked831 : fastSearch 3 11 [2, 0, 4, 3, 5, 1, 7, 6] = out831 := by
  rewrite [fastSearch_step, next831]
  have terminal : [2, 0, 4, 3, 5, 1, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 4], [3], [5], [1, 7], [6]] = [2, 4, 0, 3, 5, 7, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0]
  simp only [checked830, out831, List.append_assoc]

def out834 : List Schedule := [] ++ (out68.map ([[0], [4], [2, 3, 5], [1], [7], [6]] :: ·) ++
  out832.map ([[0, 4], [2], [3], [5], [1, 7], [6]] :: ·) ++
  out833.map ([[0, 4], [2, 3, 5], [1, 7], [6]] :: ·) ++ [])

theorem checked834 : fastSearch 3 11 [0, 4, 2, 3, 5, 1, 7, 6] = out834 := by
  rewrite [fastSearch_step, next834]
  have terminal : [0, 4, 2, 3, 5, 1, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [4], [2, 3, 5], [1], [7], [6]] = [0, 4, 5, 3, 2, 1, 7, 6] := rfl
  have step1 : afterEvent [[0, 4], [2], [3], [5], [1, 7], [6]] = [4, 0, 2, 3, 5, 7, 1, 6] := rfl
  have step2 : afterEvent [[0, 4], [2, 3, 5], [1, 7], [6]] = [4, 0, 5, 3, 2, 7, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked68, checked832, checked833, out834, List.append_assoc]

def out844 : List Schedule := [] ++ (out835.map ([[2], [4], [0, 3, 7], [1], [5], [6]] :: ·) ++
  out821.map ([[2, 4], [0], [3], [7], [1, 5], [6]] :: ·) ++
  out836.map ([[2, 4], [0, 3, 7], [1, 5], [6]] :: ·) ++
  out837.map ([[2, 4], [0], [3], [7], [1], [5, 6]] :: ·) ++
  out838.map ([[2, 4], [0, 3, 7], [1], [5, 6]] :: ·) ++
  out839.map ([[2], [4], [0], [3], [7], [1, 5, 6]] :: ·) ++
  out840.map ([[2], [4], [0, 3], [7], [1, 5, 6]] :: ·) ++
  out841.map ([[2], [4], [0], [3, 7], [1, 5, 6]] :: ·) ++
  out842.map ([[2], [4], [0, 3, 7], [1, 5, 6]] :: ·) ++
  out843.map ([[2, 4], [0, 3, 7], [1, 5, 6]] :: ·) ++ [])

theorem checked844 : fastSearch 3 10 [2, 4, 0, 3, 7, 1, 5, 6] = out844 := by
  rewrite [fastSearch_step, next844]
  have terminal : [2, 4, 0, 3, 7, 1, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [4], [0, 3, 7], [1], [5], [6]] = [2, 4, 7, 3, 0, 1, 5, 6] := rfl
  have step1 : afterEvent [[2, 4], [0], [3], [7], [1, 5], [6]] = [4, 2, 0, 3, 7, 5, 1, 6] := rfl
  have step2 : afterEvent [[2, 4], [0, 3, 7], [1, 5], [6]] = [4, 2, 7, 3, 0, 5, 1, 6] := rfl
  have step3 : afterEvent [[2, 4], [0], [3], [7], [1], [5, 6]] = [4, 2, 0, 3, 7, 1, 6, 5] := rfl
  have step4 : afterEvent [[2, 4], [0, 3, 7], [1], [5, 6]] = [4, 2, 7, 3, 0, 1, 6, 5] := rfl
  have step5 : afterEvent [[2], [4], [0], [3], [7], [1, 5, 6]] = [2, 4, 0, 3, 7, 6, 5, 1] := rfl
  have step6 : afterEvent [[2], [4], [0, 3], [7], [1, 5, 6]] = [2, 4, 3, 0, 7, 6, 5, 1] := rfl
  have step7 : afterEvent [[2], [4], [0], [3, 7], [1, 5, 6]] = [2, 4, 0, 7, 3, 6, 5, 1] := rfl
  have step8 : afterEvent [[2], [4], [0, 3, 7], [1, 5, 6]] = [2, 4, 7, 3, 0, 6, 5, 1] := rfl
  have step9 : afterEvent [[2, 4], [0, 3, 7], [1, 5, 6]] = [4, 2, 7, 3, 0, 6, 5, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked835, checked821, checked836, checked837, checked838, checked839, checked840, checked841, checked842, checked843, out844, List.append_assoc]

def out846 : List Schedule := [] ++ (out844.map ([[2], [0, 4], [3], [1, 7], [5], [6]] :: ·) ++
  out562.map ([[2], [0, 4], [3], [1], [7], [5, 6]] :: ·) ++
  out845.map ([[2], [0], [4], [3], [1, 7], [5, 6]] :: ·) ++ [])

theorem checked846 : fastSearch 3 11 [2, 0, 4, 3, 1, 7, 5, 6] = out846 := by
  rewrite [fastSearch_step, next846]
  have terminal : [2, 0, 4, 3, 1, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 4], [3], [1, 7], [5], [6]] = [2, 4, 0, 3, 7, 1, 5, 6] := rfl
  have step1 : afterEvent [[2], [0, 4], [3], [1], [7], [5, 6]] = [2, 4, 0, 3, 1, 7, 6, 5] := rfl
  have step2 : afterEvent [[2], [0], [4], [3], [1, 7], [5, 6]] = [2, 0, 4, 3, 7, 1, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked844, checked562, checked845, out846, List.append_assoc]

def out850 : List Schedule := [] ++ (out847.map ([[0, 4], [2], [3], [1, 7], [5], [6]] :: ·) ++
  out565.map ([[0, 4], [2], [3], [1], [7], [5, 6]] :: ·) ++
  out848.map ([[0], [4], [2], [3], [1, 7], [5, 6]] :: ·) ++
  out849.map ([[0, 4], [2, 3], [1, 7], [5, 6]] :: ·) ++ [])

theorem checked850 : fastSearch 3 11 [0, 4, 2, 3, 1, 7, 5, 6] = out850 := by
  rewrite [fastSearch_step, next850]
  have terminal : [0, 4, 2, 3, 1, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 4], [2], [3], [1, 7], [5], [6]] = [4, 0, 2, 3, 7, 1, 5, 6] := rfl
  have step1 : afterEvent [[0, 4], [2], [3], [1], [7], [5, 6]] = [4, 0, 2, 3, 1, 7, 6, 5] := rfl
  have step2 : afterEvent [[0], [4], [2], [3], [1, 7], [5, 6]] = [0, 4, 2, 3, 7, 1, 6, 5] := rfl
  have step3 : afterEvent [[0, 4], [2, 3], [1, 7], [5, 6]] = [4, 0, 3, 2, 7, 1, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked847, checked565, checked848, checked849, out850, List.append_assoc]

def out853 : List Schedule := [] ++ (out819.map ([[0, 2, 4], [3], [1], [5], [7], [6]] :: ·) ++
  out831.map ([[0, 2], [4], [3], [1, 5], [7], [6]] :: ·) ++
  out834.map ([[0], [2, 4], [3], [1, 5], [7], [6]] :: ·) ++
  out846.map ([[0, 2], [4], [3], [1], [5, 7], [6]] :: ·) ++
  out850.map ([[0], [2, 4], [3], [1], [5, 7], [6]] :: ·) ++
  out851.map ([[0], [2], [4], [3], [1, 5, 7], [6]] :: ·) ++
  out852.map ([[0, 2, 4], [3], [1, 5, 7], [6]] :: ·) ++ [])

theorem checked853 : fastSearch 3 12 [0, 2, 4, 3, 1, 5, 7, 6] = out853 := by
  rewrite [fastSearch_step, next853]
  have terminal : [0, 2, 4, 3, 1, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 4], [3], [1], [5], [7], [6]] = [4, 2, 0, 3, 1, 5, 7, 6] := rfl
  have step1 : afterEvent [[0, 2], [4], [3], [1, 5], [7], [6]] = [2, 0, 4, 3, 5, 1, 7, 6] := rfl
  have step2 : afterEvent [[0], [2, 4], [3], [1, 5], [7], [6]] = [0, 4, 2, 3, 5, 1, 7, 6] := rfl
  have step3 : afterEvent [[0, 2], [4], [3], [1], [5, 7], [6]] = [2, 0, 4, 3, 1, 7, 5, 6] := rfl
  have step4 : afterEvent [[0], [2, 4], [3], [1], [5, 7], [6]] = [0, 4, 2, 3, 1, 7, 5, 6] := rfl
  have step5 : afterEvent [[0], [2], [4], [3], [1, 5, 7], [6]] = [0, 2, 4, 3, 7, 5, 1, 6] := rfl
  have step6 : afterEvent [[0, 2, 4], [3], [1, 5, 7], [6]] = [4, 2, 0, 3, 7, 5, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked819, checked831, checked834, checked846, checked850, checked851, checked852, out853, List.append_assoc]

def out860 : List Schedule := [] ++ (out846.map ([[2], [0], [1, 3, 4], [7], [5], [6]] :: ·) ++
  out793.map ([[2], [0, 1], [3], [4, 7], [5], [6]] :: ·) ++
  out855.map ([[2], [0, 1, 3, 4, 7], [5], [6]] :: ·) ++
  out501.map ([[2], [0, 1], [3], [4], [7], [5, 6]] :: ·) ++
  out594.map ([[2], [0, 1, 3, 4], [7], [5, 6]] :: ·) ++
  out856.map ([[2], [0], [1], [3], [4, 7], [5, 6]] :: ·) ++
  out857.map ([[2], [0, 1, 3], [4, 7], [5, 6]] :: ·) ++
  out805.map ([[2], [0, 1], [3, 4, 7], [5, 6]] :: ·) ++
  out858.map ([[2], [0], [1, 3, 4, 7], [5, 6]] :: ·) ++
  out859.map ([[2], [0, 1, 3, 4, 7], [5, 6]] :: ·) ++ [])

theorem checked860 : fastSearch 3 12 [2, 0, 1, 3, 4, 7, 5, 6] = out860 := by
  rewrite [fastSearch_step, next860]
  have terminal : [2, 0, 1, 3, 4, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0], [1, 3, 4], [7], [5], [6]] = [2, 0, 4, 3, 1, 7, 5, 6] := rfl
  have step1 : afterEvent [[2], [0, 1], [3], [4, 7], [5], [6]] = [2, 1, 0, 3, 7, 4, 5, 6] := rfl
  have step2 : afterEvent [[2], [0, 1, 3, 4, 7], [5], [6]] = [2, 7, 4, 3, 1, 0, 5, 6] := rfl
  have step3 : afterEvent [[2], [0, 1], [3], [4], [7], [5, 6]] = [2, 1, 0, 3, 4, 7, 6, 5] := rfl
  have step4 : afterEvent [[2], [0, 1, 3, 4], [7], [5, 6]] = [2, 4, 3, 1, 0, 7, 6, 5] := rfl
  have step5 : afterEvent [[2], [0], [1], [3], [4, 7], [5, 6]] = [2, 0, 1, 3, 7, 4, 6, 5] := rfl
  have step6 : afterEvent [[2], [0, 1, 3], [4, 7], [5, 6]] = [2, 3, 1, 0, 7, 4, 6, 5] := rfl
  have step7 : afterEvent [[2], [0, 1], [3, 4, 7], [5, 6]] = [2, 1, 0, 7, 4, 3, 6, 5] := rfl
  have step8 : afterEvent [[2], [0], [1, 3, 4, 7], [5, 6]] = [2, 0, 7, 4, 3, 1, 6, 5] := rfl
  have step9 : afterEvent [[2], [0, 1, 3, 4, 7], [5, 6]] = [2, 7, 4, 3, 1, 0, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked846, checked793, checked855, checked501, checked594, checked856, checked857, checked805, checked858, checked859, out860, List.append_assoc]

def out871 : List Schedule := [] ++ (out861.map ([[2], [4], [0, 3, 7], [1], [5], [6]] :: ·) ++
  out862.map ([[2, 4], [0], [3], [7], [1, 5], [6]] :: ·) ++
  out863.map ([[2, 4], [0, 3, 7], [1, 5], [6]] :: ·) ++
  out864.map ([[2, 4], [0], [3], [7], [1], [5, 6]] :: ·) ++
  out865.map ([[2, 4], [0, 3, 7], [1], [5, 6]] :: ·) ++
  out866.map ([[2], [4], [0], [3], [7], [1, 5, 6]] :: ·) ++
  out867.map ([[2], [4], [0, 3], [7], [1, 5, 6]] :: ·) ++
  out868.map ([[2], [4], [0], [3, 7], [1, 5, 6]] :: ·) ++
  out869.map ([[2], [4], [0, 3, 7], [1, 5, 6]] :: ·) ++
  out870.map ([[2, 4], [0, 3, 7], [1, 5, 6]] :: ·) ++ [])

theorem checked871 : fastSearch 3 11 [2, 4, 0, 3, 7, 1, 5, 6] = out871 := by
  rewrite [fastSearch_step, next871]
  have terminal : [2, 4, 0, 3, 7, 1, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [4], [0, 3, 7], [1], [5], [6]] = [2, 4, 7, 3, 0, 1, 5, 6] := rfl
  have step1 : afterEvent [[2, 4], [0], [3], [7], [1, 5], [6]] = [4, 2, 0, 3, 7, 5, 1, 6] := rfl
  have step2 : afterEvent [[2, 4], [0, 3, 7], [1, 5], [6]] = [4, 2, 7, 3, 0, 5, 1, 6] := rfl
  have step3 : afterEvent [[2, 4], [0], [3], [7], [1], [5, 6]] = [4, 2, 0, 3, 7, 1, 6, 5] := rfl
  have step4 : afterEvent [[2, 4], [0, 3, 7], [1], [5, 6]] = [4, 2, 7, 3, 0, 1, 6, 5] := rfl
  have step5 : afterEvent [[2], [4], [0], [3], [7], [1, 5, 6]] = [2, 4, 0, 3, 7, 6, 5, 1] := rfl
  have step6 : afterEvent [[2], [4], [0, 3], [7], [1, 5, 6]] = [2, 4, 3, 0, 7, 6, 5, 1] := rfl
  have step7 : afterEvent [[2], [4], [0], [3, 7], [1, 5, 6]] = [2, 4, 0, 7, 3, 6, 5, 1] := rfl
  have step8 : afterEvent [[2], [4], [0, 3, 7], [1, 5, 6]] = [2, 4, 7, 3, 0, 6, 5, 1] := rfl
  have step9 : afterEvent [[2, 4], [0, 3, 7], [1, 5, 6]] = [4, 2, 7, 3, 0, 6, 5, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked861, checked862, checked863, checked864, checked865, checked866, checked867, checked868, checked869, checked870, out871, List.append_assoc]

def out873 : List Schedule := [] ++ (out871.map ([[2], [0, 4], [3], [1, 7], [5], [6]] :: ·) ++
  out602.map ([[2], [0, 4], [3], [1], [7], [5, 6]] :: ·) ++
  out872.map ([[2], [0], [4], [3], [1, 7], [5, 6]] :: ·) ++ [])

theorem checked873 : fastSearch 3 12 [2, 0, 4, 3, 1, 7, 5, 6] = out873 := by
  rewrite [fastSearch_step, next873]
  have terminal : [2, 0, 4, 3, 1, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 4], [3], [1, 7], [5], [6]] = [2, 4, 0, 3, 7, 1, 5, 6] := rfl
  have step1 : afterEvent [[2], [0, 4], [3], [1], [7], [5, 6]] = [2, 4, 0, 3, 1, 7, 6, 5] := rfl
  have step2 : afterEvent [[2], [0], [4], [3], [1, 7], [5, 6]] = [2, 0, 4, 3, 7, 1, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked871, checked602, checked872, out873, List.append_assoc]

def out881 : List Schedule := [] ++ (out874.map ([[0, 2, 7], [3], [1], [5], [4], [6]] :: ·) ++
  out875.map ([[0, 2], [7], [3], [1, 5], [4], [6]] :: ·) ++
  out876.map ([[0], [2, 7], [3], [1, 5], [4], [6]] :: ·) ++
  out877.map ([[0, 2], [7], [3], [1], [5], [4, 6]] :: ·) ++
  out878.map ([[0], [2, 7], [3], [1], [5], [4, 6]] :: ·) ++
  out879.map ([[0], [2], [7], [3], [1, 5], [4, 6]] :: ·) ++
  out880.map ([[0, 2, 7], [3], [1, 5], [4, 6]] :: ·) ++ [])

theorem checked881 : fastSearch 3 11 [0, 2, 7, 3, 1, 5, 4, 6] = out881 := by
  rewrite [fastSearch_step, next881]
  have terminal : [0, 2, 7, 3, 1, 5, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 7], [3], [1], [5], [4], [6]] = [7, 2, 0, 3, 1, 5, 4, 6] := rfl
  have step1 : afterEvent [[0, 2], [7], [3], [1, 5], [4], [6]] = [2, 0, 7, 3, 5, 1, 4, 6] := rfl
  have step2 : afterEvent [[0], [2, 7], [3], [1, 5], [4], [6]] = [0, 7, 2, 3, 5, 1, 4, 6] := rfl
  have step3 : afterEvent [[0, 2], [7], [3], [1], [5], [4, 6]] = [2, 0, 7, 3, 1, 5, 6, 4] := rfl
  have step4 : afterEvent [[0], [2, 7], [3], [1], [5], [4, 6]] = [0, 7, 2, 3, 1, 5, 6, 4] := rfl
  have step5 : afterEvent [[0], [2], [7], [3], [1, 5], [4, 6]] = [0, 2, 7, 3, 5, 1, 6, 4] := rfl
  have step6 : afterEvent [[0, 2, 7], [3], [1, 5], [4, 6]] = [7, 2, 0, 3, 5, 1, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked874, checked875, checked876, checked877, checked878, checked879, checked880, out881, List.append_assoc]

def out883 : List Schedule := [] ++ (out881.map ([[0], [2], [1, 3, 7], [5], [4], [6]] :: ·) ++
  out440.map ([[0, 2], [1], [3], [7], [5], [4, 6]] :: ·) ++
  out882.map ([[0, 2], [1, 3, 7], [5], [4, 6]] :: ·) ++ [])

theorem checked883 : fastSearch 3 12 [0, 2, 1, 3, 7, 5, 4, 6] = out883 := by
  rewrite [fastSearch_step, next883]
  have terminal : [0, 2, 1, 3, 7, 5, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [2], [1, 3, 7], [5], [4], [6]] = [0, 2, 7, 3, 1, 5, 4, 6] := rfl
  have step1 : afterEvent [[0, 2], [1], [3], [7], [5], [4, 6]] = [2, 0, 1, 3, 7, 5, 6, 4] := rfl
  have step2 : afterEvent [[0, 2], [1, 3, 7], [5], [4, 6]] = [2, 0, 7, 3, 1, 5, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked881, checked440, checked882, out883, List.append_assoc]

def out887 : List Schedule := [] ++ (out884.map ([[2], [0, 3, 7], [1], [5], [4], [6]] :: ·) ++
  out885.map ([[2], [0], [3], [7], [1, 5], [4, 6]] :: ·) ++
  out886.map ([[2], [0, 3, 7], [1, 5], [4, 6]] :: ·) ++ [])

theorem checked887 : fastSearch 3 11 [2, 0, 3, 7, 1, 5, 4, 6] = out887 := by
  rewrite [fastSearch_step, next887]
  have terminal : [2, 0, 3, 7, 1, 5, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 3, 7], [1], [5], [4], [6]] = [2, 7, 3, 0, 1, 5, 4, 6] := rfl
  have step1 : afterEvent [[2], [0], [3], [7], [1, 5], [4, 6]] = [2, 0, 3, 7, 5, 1, 6, 4] := rfl
  have step2 : afterEvent [[2], [0, 3, 7], [1, 5], [4, 6]] = [2, 7, 3, 0, 5, 1, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked884, checked885, checked886, out887, List.append_assoc]

def out890 : List Schedule := [] ++ (out887.map ([[0, 2], [3], [1, 7], [5], [4], [6]] :: ·) ++
  out444.map ([[0, 2], [3], [1], [7], [5], [4, 6]] :: ·) ++
  out888.map ([[0], [2], [3], [1, 7], [5], [4, 6]] :: ·) ++
  out889.map ([[0, 2, 3], [1, 7], [5], [4, 6]] :: ·) ++ [])

theorem checked890 : fastSearch 3 12 [0, 2, 3, 1, 7, 5, 4, 6] = out890 := by
  rewrite [fastSearch_step, next890]
  have terminal : [0, 2, 3, 1, 7, 5, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2], [3], [1, 7], [5], [4], [6]] = [2, 0, 3, 7, 1, 5, 4, 6] := rfl
  have step1 : afterEvent [[0, 2], [3], [1], [7], [5], [4, 6]] = [2, 0, 3, 1, 7, 5, 6, 4] := rfl
  have step2 : afterEvent [[0], [2], [3], [1, 7], [5], [4, 6]] = [0, 2, 3, 7, 1, 5, 6, 4] := rfl
  have step3 : afterEvent [[0, 2, 3], [1, 7], [5], [4, 6]] = [3, 2, 0, 7, 1, 5, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked887, checked444, checked888, checked889, out890, List.append_assoc]

def out894 : List Schedule := [] ++ (out853.map ([[0], [2], [1, 3, 4], [5], [7], [6]] :: ·) ++
  out431.map ([[0, 2], [1], [3], [4, 5], [7], [6]] :: ·) ++
  out854.map ([[0, 2], [1, 3, 4, 5], [7], [6]] :: ·) ++
  out860.map ([[0, 2], [1], [3], [4], [5, 7], [6]] :: ·) ++
  out873.map ([[0, 2], [1, 3, 4], [5, 7], [6]] :: ·) ++
  out883.map ([[0], [2], [1], [3], [4, 5, 7], [6]] :: ·) ++
  out890.map ([[0], [2], [1, 3], [4, 5, 7], [6]] :: ·) ++
  out891.map ([[0, 2], [1], [3, 4, 5, 7], [6]] :: ·) ++
  out892.map ([[0], [2], [1, 3, 4, 5, 7], [6]] :: ·) ++
  out893.map ([[0, 2], [1, 3, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked894 : fastSearch 3 13 [0, 2, 1, 3, 4, 5, 7, 6] = out894 := by
  rewrite [fastSearch_step, next894]
  have terminal : [0, 2, 1, 3, 4, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [2], [1, 3, 4], [5], [7], [6]] = [0, 2, 4, 3, 1, 5, 7, 6] := rfl
  have step1 : afterEvent [[0, 2], [1], [3], [4, 5], [7], [6]] = [2, 0, 1, 3, 5, 4, 7, 6] := rfl
  have step2 : afterEvent [[0, 2], [1, 3, 4, 5], [7], [6]] = [2, 0, 5, 4, 3, 1, 7, 6] := rfl
  have step3 : afterEvent [[0, 2], [1], [3], [4], [5, 7], [6]] = [2, 0, 1, 3, 4, 7, 5, 6] := rfl
  have step4 : afterEvent [[0, 2], [1, 3, 4], [5, 7], [6]] = [2, 0, 4, 3, 1, 7, 5, 6] := rfl
  have step5 : afterEvent [[0], [2], [1], [3], [4, 5, 7], [6]] = [0, 2, 1, 3, 7, 5, 4, 6] := rfl
  have step6 : afterEvent [[0], [2], [1, 3], [4, 5, 7], [6]] = [0, 2, 3, 1, 7, 5, 4, 6] := rfl
  have step7 : afterEvent [[0, 2], [1], [3, 4, 5, 7], [6]] = [2, 0, 1, 7, 5, 4, 3, 6] := rfl
  have step8 : afterEvent [[0], [2], [1, 3, 4, 5, 7], [6]] = [0, 2, 7, 5, 4, 3, 1, 6] := rfl
  have step9 : afterEvent [[0, 2], [1, 3, 4, 5, 7], [6]] = [2, 0, 7, 5, 4, 3, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked853, checked431, checked854, checked860, checked873, checked883, checked890, checked891, checked892, checked893, out894, List.append_assoc]

def out899 : List Schedule := [] ++ (out896.map ([[3], [2], [1, 4], [0, 7], [5], [6]] :: ·) ++
  out897.map ([[3], [2], [1, 4], [0], [7], [5, 6]] :: ·) ++
  out898.map ([[3], [2], [1], [4], [0, 7], [5, 6]] :: ·) ++ [])

theorem checked899 : fastSearch 3 12 [3, 2, 1, 4, 0, 7, 5, 6] = out899 := by
  rewrite [fastSearch_step, next899]
  have terminal : [3, 2, 1, 4, 0, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [2], [1, 4], [0, 7], [5], [6]] = [3, 2, 4, 1, 7, 0, 5, 6] := rfl
  have step1 : afterEvent [[3], [2], [1, 4], [0], [7], [5, 6]] = [3, 2, 4, 1, 0, 7, 6, 5] := rfl
  have step2 : afterEvent [[3], [2], [1], [4], [0, 7], [5, 6]] = [3, 2, 1, 4, 7, 0, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked896, checked897, checked898, out899, List.append_assoc]

def out901 : List Schedule := [] ++ (out895.map ([[3], [2], [1], [0, 4, 5], [7], [6]] :: ·) ++
  out899.map ([[3], [2], [1], [0, 4], [5, 7], [6]] :: ·) ++
  out900.map ([[3], [2], [1], [0], [4, 5, 7], [6]] :: ·) ++ [])

theorem checked901 : fastSearch 3 13 [3, 2, 1, 0, 4, 5, 7, 6] = out901 := by
  rewrite [fastSearch_step, next901]
  have terminal : [3, 2, 1, 0, 4, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [2], [1], [0, 4, 5], [7], [6]] = [3, 2, 1, 5, 4, 0, 7, 6] := rfl
  have step1 : afterEvent [[3], [2], [1], [0, 4], [5, 7], [6]] = [3, 2, 1, 4, 0, 7, 5, 6] := rfl
  have step2 : afterEvent [[3], [2], [1], [0], [4, 5, 7], [6]] = [3, 2, 1, 0, 7, 5, 4, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked895, checked899, checked900, out901, List.append_assoc]

def out905 : List Schedule := [] ++ (out902.map ([[1], [4], [0, 3, 5], [2], [7], [6]] :: ·) ++
  out903.map ([[1, 4], [0], [3], [5], [2, 7], [6]] :: ·) ++
  out904.map ([[1, 4], [0, 3, 5], [2, 7], [6]] :: ·) ++ [])

theorem checked905 : fastSearch 3 12 [1, 4, 0, 3, 5, 2, 7, 6] = out905 := by
  rewrite [fastSearch_step, next905]
  have terminal : [1, 4, 0, 3, 5, 2, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [4], [0, 3, 5], [2], [7], [6]] = [1, 4, 5, 3, 0, 2, 7, 6] := rfl
  have step1 : afterEvent [[1, 4], [0], [3], [5], [2, 7], [6]] = [4, 1, 0, 3, 5, 7, 2, 6] := rfl
  have step2 : afterEvent [[1, 4], [0, 3, 5], [2, 7], [6]] = [4, 1, 5, 3, 0, 7, 2, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked902, checked903, checked904, out905, List.append_assoc]

def out909 : List Schedule := [] ++ (out906.map ([[1, 4], [0], [3], [2, 7], [5], [6]] :: ·) ++
  out205.map ([[1, 4], [0], [3], [2], [7], [5, 6]] :: ·) ++
  out907.map ([[1], [4], [0], [3], [2, 7], [5, 6]] :: ·) ++
  out908.map ([[1, 4], [0, 3], [2, 7], [5, 6]] :: ·) ++ [])

theorem checked909 : fastSearch 3 12 [1, 4, 0, 3, 2, 7, 5, 6] = out909 := by
  rewrite [fastSearch_step, next909]
  have terminal : [1, 4, 0, 3, 2, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 4], [0], [3], [2, 7], [5], [6]] = [4, 1, 0, 3, 7, 2, 5, 6] := rfl
  have step1 : afterEvent [[1, 4], [0], [3], [2], [7], [5, 6]] = [4, 1, 0, 3, 2, 7, 6, 5] := rfl
  have step2 : afterEvent [[1], [4], [0], [3], [2, 7], [5, 6]] = [1, 4, 0, 3, 7, 2, 6, 5] := rfl
  have step3 : afterEvent [[1, 4], [0, 3], [2, 7], [5, 6]] = [4, 1, 3, 0, 7, 2, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked906, checked205, checked907, checked908, out909, List.append_assoc]

def out911 : List Schedule := [] ++ (out905.map ([[1], [0, 4], [3], [2, 5], [7], [6]] :: ·) ++
  out909.map ([[1], [0, 4], [3], [2], [5, 7], [6]] :: ·) ++
  out910.map ([[1], [0], [4], [3], [2, 5, 7], [6]] :: ·) ++ [])

theorem checked911 : fastSearch 3 13 [1, 0, 4, 3, 2, 5, 7, 6] = out911 := by
  rewrite [fastSearch_step, next911]
  have terminal : [1, 0, 4, 3, 2, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 4], [3], [2, 5], [7], [6]] = [1, 4, 0, 3, 5, 2, 7, 6] := rfl
  have step1 : afterEvent [[1], [0, 4], [3], [2], [5, 7], [6]] = [1, 4, 0, 3, 2, 7, 5, 6] := rfl
  have step2 : afterEvent [[1], [0], [4], [3], [2, 5, 7], [6]] = [1, 0, 4, 3, 7, 5, 2, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked905, checked909, checked910, out911, List.append_assoc]

def out917 : List Schedule := [] ++ (out914.map ([[2], [1], [5], [0, 3, 7], [4], [6]] :: ·) ++
  out915.map ([[2], [1, 5], [0], [3], [7], [4, 6]] :: ·) ++
  out916.map ([[2], [1, 5], [0, 3, 7], [4, 6]] :: ·) ++ [])

theorem checked917 : fastSearch 3 11 [2, 1, 5, 0, 3, 7, 4, 6] = out917 := by
  rewrite [fastSearch_step, next917]
  have terminal : [2, 1, 5, 0, 3, 7, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [5], [0, 3, 7], [4], [6]] = [2, 1, 5, 7, 3, 0, 4, 6] := rfl
  have step1 : afterEvent [[2], [1, 5], [0], [3], [7], [4, 6]] = [2, 5, 1, 0, 3, 7, 6, 4] := rfl
  have step2 : afterEvent [[2], [1, 5], [0, 3, 7], [4, 6]] = [2, 5, 1, 7, 3, 0, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked914, checked915, checked916, out917, List.append_assoc]

end MarkedDeterminantCoverage3
