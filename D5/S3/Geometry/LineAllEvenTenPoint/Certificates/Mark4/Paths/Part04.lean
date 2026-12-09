/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/Paths/Part04
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/Paths/Part04.checked700
   digest: Combine exact sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.Paths.Part03

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0

attribute [local irreducible] fastSearch

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out700 : List Schedule := [] ++ (out689.map ([[0, 3, 6], [1], [4], [5], [7], [2]] :: ·) ++
  out690.map ([[0, 3, 6], [1, 4], [5], [7], [2]] :: ·) ++
  out691.map ([[0, 3, 6], [1], [4, 5], [7], [2]] :: ·) ++
  out692.map ([[0], [3], [6], [1, 4, 5], [7], [2]] :: ·) ++
  out693.map ([[0, 3, 6], [1, 4, 5], [7], [2]] :: ·) ++
  out694.map ([[0, 3], [6], [1], [4], [5, 7], [2]] :: ·) ++
  out695.map ([[0], [3, 6], [1], [4], [5, 7], [2]] :: ·) ++
  out696.map ([[0, 3, 6], [1], [4, 5, 7], [2]] :: ·) ++
  out697.map ([[0, 3], [6], [1, 4, 5, 7], [2]] :: ·) ++
  out698.map ([[0], [3, 6], [1, 4, 5, 7], [2]] :: ·) ++
  out699.map ([[0, 3, 6], [1, 4, 5, 7], [2]] :: ·) ++ [])

theorem checked700 : fastSearch 4 10 [0, 3, 6, 1, 4, 5, 7, 2] = out700 := by
  rewrite [fastSearch_step, next700]
  have terminal : [0, 3, 6, 1, 4, 5, 7, 2] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3, 6], [1], [4], [5], [7], [2]] = [6, 3, 0, 1, 4, 5, 7, 2] := rfl
  have step1 : afterEvent [[0, 3, 6], [1, 4], [5], [7], [2]] = [6, 3, 0, 4, 1, 5, 7, 2] := rfl
  have step2 : afterEvent [[0, 3, 6], [1], [4, 5], [7], [2]] = [6, 3, 0, 1, 5, 4, 7, 2] := rfl
  have step3 : afterEvent [[0], [3], [6], [1, 4, 5], [7], [2]] = [0, 3, 6, 5, 4, 1, 7, 2] := rfl
  have step4 : afterEvent [[0, 3, 6], [1, 4, 5], [7], [2]] = [6, 3, 0, 5, 4, 1, 7, 2] := rfl
  have step5 : afterEvent [[0, 3], [6], [1], [4], [5, 7], [2]] = [3, 0, 6, 1, 4, 7, 5, 2] := rfl
  have step6 : afterEvent [[0], [3, 6], [1], [4], [5, 7], [2]] = [0, 6, 3, 1, 4, 7, 5, 2] := rfl
  have step7 : afterEvent [[0, 3, 6], [1], [4, 5, 7], [2]] = [6, 3, 0, 1, 7, 5, 4, 2] := rfl
  have step8 : afterEvent [[0, 3], [6], [1, 4, 5, 7], [2]] = [3, 0, 6, 7, 5, 4, 1, 2] := rfl
  have step9 : afterEvent [[0], [3, 6], [1, 4, 5, 7], [2]] = [0, 6, 3, 7, 5, 4, 1, 2] := rfl
  have step10 : afterEvent [[0, 3, 6], [1, 4, 5, 7], [2]] = [6, 3, 0, 7, 5, 4, 1, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked689, checked690, checked691, checked692, checked693, checked694, checked695, checked696, checked697, checked698, checked699, out700, List.append_assoc]

def out702 : List Schedule := [] ++ (out687.map ([[0, 3], [1, 6], [4], [5], [2], [7]] :: ·) ++
  out688.map ([[0, 3], [1], [6], [4], [5], [2, 7]] :: ·) ++
  out700.map ([[0], [3], [1, 6], [4], [5], [2, 7]] :: ·) ++
  out701.map ([[0, 3], [1, 6], [4, 5], [2, 7]] :: ·) ++ [])

theorem checked702 : fastSearch 4 11 [0, 3, 1, 6, 4, 5, 2, 7] = out702 := by
  rewrite [fastSearch_step, next702]
  have terminal : [0, 3, 1, 6, 4, 5, 2, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [1, 6], [4], [5], [2], [7]] = [3, 0, 6, 1, 4, 5, 2, 7] := rfl
  have step1 : afterEvent [[0, 3], [1], [6], [4], [5], [2, 7]] = [3, 0, 1, 6, 4, 5, 7, 2] := rfl
  have step2 : afterEvent [[0], [3], [1, 6], [4], [5], [2, 7]] = [0, 3, 6, 1, 4, 5, 7, 2] := rfl
  have step3 : afterEvent [[0, 3], [1, 6], [4, 5], [2, 7]] = [3, 0, 6, 1, 5, 4, 7, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked687, checked688, checked700, checked701, out702, List.append_assoc]

def out711 : List Schedule := [] ++ (out703.map ([[0, 1, 6], [3], [4], [5], [2], [7]] :: ·) ++
  out704.map ([[0, 1, 6], [3, 4], [5], [2], [7]] :: ·) ++
  out705.map ([[0, 1, 6], [3], [4, 5], [2], [7]] :: ·) ++
  out345.map ([[0], [1], [6], [3, 4, 5], [2], [7]] :: ·) ++
  out706.map ([[0, 1, 6], [3, 4, 5], [2], [7]] :: ·) ++
  out682.map ([[0, 1], [6], [3], [4], [5], [2, 7]] :: ·) ++
  out707.map ([[0], [1, 6], [3], [4], [5], [2, 7]] :: ·) ++
  out708.map ([[0, 1], [6], [3, 4, 5], [2, 7]] :: ·) ++
  out709.map ([[0], [1, 6], [3, 4, 5], [2, 7]] :: ·) ++
  out710.map ([[0, 1, 6], [3, 4, 5], [2, 7]] :: ·) ++ [])

theorem checked711 : fastSearch 4 11 [0, 1, 6, 3, 4, 5, 2, 7] = out711 := by
  rewrite [fastSearch_step, next711]
  have terminal : [0, 1, 6, 3, 4, 5, 2, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 6], [3], [4], [5], [2], [7]] = [6, 1, 0, 3, 4, 5, 2, 7] := rfl
  have step1 : afterEvent [[0, 1, 6], [3, 4], [5], [2], [7]] = [6, 1, 0, 4, 3, 5, 2, 7] := rfl
  have step2 : afterEvent [[0, 1, 6], [3], [4, 5], [2], [7]] = [6, 1, 0, 3, 5, 4, 2, 7] := rfl
  have step3 : afterEvent [[0], [1], [6], [3, 4, 5], [2], [7]] = [0, 1, 6, 5, 4, 3, 2, 7] := rfl
  have step4 : afterEvent [[0, 1, 6], [3, 4, 5], [2], [7]] = [6, 1, 0, 5, 4, 3, 2, 7] := rfl
  have step5 : afterEvent [[0, 1], [6], [3], [4], [5], [2, 7]] = [1, 0, 6, 3, 4, 5, 7, 2] := rfl
  have step6 : afterEvent [[0], [1, 6], [3], [4], [5], [2, 7]] = [0, 6, 1, 3, 4, 5, 7, 2] := rfl
  have step7 : afterEvent [[0, 1], [6], [3, 4, 5], [2, 7]] = [1, 0, 6, 5, 4, 3, 7, 2] := rfl
  have step8 : afterEvent [[0], [1, 6], [3, 4, 5], [2, 7]] = [0, 6, 1, 5, 4, 3, 7, 2] := rfl
  have step9 : afterEvent [[0, 1, 6], [3, 4, 5], [2, 7]] = [6, 1, 0, 5, 4, 3, 7, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked703, checked704, checked705, checked345, checked706, checked682, checked707, checked708, checked709, checked710, out711, List.append_assoc]

def out731 : List Schedule := [] ++ (out717.map ([[0, 3, 6], [7], [4], [1], [2], [5]] :: ·) ++
  out718.map ([[0, 3], [6, 7], [4], [1], [2], [5]] :: ·) ++
  out719.map ([[0], [3, 6, 7], [4], [1], [2], [5]] :: ·) ++
  out720.map ([[0, 3], [6], [7], [4], [1, 2], [5]] :: ·) ++
  out721.map ([[0], [3, 6], [7], [4], [1, 2], [5]] :: ·) ++
  out722.map ([[0], [3], [6, 7], [4], [1, 2], [5]] :: ·) ++
  out723.map ([[0, 3], [6], [7], [4], [1], [2, 5]] :: ·) ++
  out724.map ([[0], [3, 6], [7], [4], [1], [2, 5]] :: ·) ++
  out725.map ([[0], [3], [6, 7], [4], [1], [2, 5]] :: ·) ++
  out726.map ([[0], [3], [6], [7], [4], [1, 2, 5]] :: ·) ++
  out727.map ([[0, 3, 6], [7], [4], [1, 2, 5]] :: ·) ++
  out728.map ([[0, 3], [6, 7], [4], [1, 2, 5]] :: ·) ++
  out729.map ([[0], [3, 6, 7], [4], [1, 2, 5]] :: ·) ++
  out730.map ([[0, 3, 6, 7], [4], [1, 2, 5]] :: ·) ++ [])

theorem checked731 : fastSearch 4 9 [0, 3, 6, 7, 4, 1, 2, 5] = out731 := by
  rewrite [fastSearch_step, next731]
  have terminal : [0, 3, 6, 7, 4, 1, 2, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3, 6], [7], [4], [1], [2], [5]] = [6, 3, 0, 7, 4, 1, 2, 5] := rfl
  have step1 : afterEvent [[0, 3], [6, 7], [4], [1], [2], [5]] = [3, 0, 7, 6, 4, 1, 2, 5] := rfl
  have step2 : afterEvent [[0], [3, 6, 7], [4], [1], [2], [5]] = [0, 7, 6, 3, 4, 1, 2, 5] := rfl
  have step3 : afterEvent [[0, 3], [6], [7], [4], [1, 2], [5]] = [3, 0, 6, 7, 4, 2, 1, 5] := rfl
  have step4 : afterEvent [[0], [3, 6], [7], [4], [1, 2], [5]] = [0, 6, 3, 7, 4, 2, 1, 5] := rfl
  have step5 : afterEvent [[0], [3], [6, 7], [4], [1, 2], [5]] = [0, 3, 7, 6, 4, 2, 1, 5] := rfl
  have step6 : afterEvent [[0, 3], [6], [7], [4], [1], [2, 5]] = [3, 0, 6, 7, 4, 1, 5, 2] := rfl
  have step7 : afterEvent [[0], [3, 6], [7], [4], [1], [2, 5]] = [0, 6, 3, 7, 4, 1, 5, 2] := rfl
  have step8 : afterEvent [[0], [3], [6, 7], [4], [1], [2, 5]] = [0, 3, 7, 6, 4, 1, 5, 2] := rfl
  have step9 : afterEvent [[0], [3], [6], [7], [4], [1, 2, 5]] = [0, 3, 6, 7, 4, 5, 2, 1] := rfl
  have step10 : afterEvent [[0, 3, 6], [7], [4], [1, 2, 5]] = [6, 3, 0, 7, 4, 5, 2, 1] := rfl
  have step11 : afterEvent [[0, 3], [6, 7], [4], [1, 2, 5]] = [3, 0, 7, 6, 4, 5, 2, 1] := rfl
  have step12 : afterEvent [[0], [3, 6, 7], [4], [1, 2, 5]] = [0, 7, 6, 3, 4, 5, 2, 1] := rfl
  have step13 : afterEvent [[0, 3, 6, 7], [4], [1, 2, 5]] = [7, 6, 3, 0, 4, 5, 2, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]
  simp only [checked717, checked718, checked719, checked720, checked721, checked722, checked723, checked724, checked725, checked726, checked727, checked728, checked729, checked730, out731, List.append_assoc]

def out736 : List Schedule := [] ++ (out714.map ([[0, 3, 6], [1], [4], [7], [2], [5]] :: ·) ++
  out715.map ([[0, 3, 6], [1, 4], [7], [2], [5]] :: ·) ++
  out716.map ([[0, 3, 6], [1], [4, 7], [2], [5]] :: ·) ++
  out731.map ([[0], [3], [6], [1, 4, 7], [2], [5]] :: ·) ++
  out732.map ([[0, 3, 6], [1, 4, 7], [2], [5]] :: ·) ++
  out694.map ([[0, 3], [6], [1], [4], [7], [2, 5]] :: ·) ++
  out695.map ([[0], [3, 6], [1], [4], [7], [2, 5]] :: ·) ++
  out733.map ([[0, 3], [6], [1, 4, 7], [2, 5]] :: ·) ++
  out734.map ([[0], [3, 6], [1, 4, 7], [2, 5]] :: ·) ++
  out735.map ([[0, 3, 6], [1, 4, 7], [2, 5]] :: ·) ++ [])

theorem checked736 : fastSearch 4 10 [0, 3, 6, 1, 4, 7, 2, 5] = out736 := by
  rewrite [fastSearch_step, next736]
  have terminal : [0, 3, 6, 1, 4, 7, 2, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3, 6], [1], [4], [7], [2], [5]] = [6, 3, 0, 1, 4, 7, 2, 5] := rfl
  have step1 : afterEvent [[0, 3, 6], [1, 4], [7], [2], [5]] = [6, 3, 0, 4, 1, 7, 2, 5] := rfl
  have step2 : afterEvent [[0, 3, 6], [1], [4, 7], [2], [5]] = [6, 3, 0, 1, 7, 4, 2, 5] := rfl
  have step3 : afterEvent [[0], [3], [6], [1, 4, 7], [2], [5]] = [0, 3, 6, 7, 4, 1, 2, 5] := rfl
  have step4 : afterEvent [[0, 3, 6], [1, 4, 7], [2], [5]] = [6, 3, 0, 7, 4, 1, 2, 5] := rfl
  have step5 : afterEvent [[0, 3], [6], [1], [4], [7], [2, 5]] = [3, 0, 6, 1, 4, 7, 5, 2] := rfl
  have step6 : afterEvent [[0], [3, 6], [1], [4], [7], [2, 5]] = [0, 6, 3, 1, 4, 7, 5, 2] := rfl
  have step7 : afterEvent [[0, 3], [6], [1, 4, 7], [2, 5]] = [3, 0, 6, 7, 4, 1, 5, 2] := rfl
  have step8 : afterEvent [[0], [3, 6], [1, 4, 7], [2, 5]] = [0, 6, 3, 7, 4, 1, 5, 2] := rfl
  have step9 : afterEvent [[0, 3, 6], [1, 4, 7], [2, 5]] = [6, 3, 0, 7, 4, 1, 5, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked714, checked715, checked716, checked731, checked732, checked694, checked695, checked733, checked734, checked735, out736, List.append_assoc]

def out737 : List Schedule := [] ++ (out712.map ([[0, 3], [1, 6], [4], [2], [7], [5]] :: ·) ++
  out713.map ([[0, 3], [1], [6], [4], [2, 7], [5]] :: ·) ++
  out736.map ([[0], [3], [1, 6], [4], [2, 7], [5]] :: ·) ++ [])

theorem checked737 : fastSearch 4 11 [0, 3, 1, 6, 4, 2, 7, 5] = out737 := by
  rewrite [fastSearch_step, next737]
  have terminal : [0, 3, 1, 6, 4, 2, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [1, 6], [4], [2], [7], [5]] = [3, 0, 6, 1, 4, 2, 7, 5] := rfl
  have step1 : afterEvent [[0, 3], [1], [6], [4], [2, 7], [5]] = [3, 0, 1, 6, 4, 7, 2, 5] := rfl
  have step2 : afterEvent [[0], [3], [1, 6], [4], [2, 7], [5]] = [0, 3, 6, 1, 4, 7, 2, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked712, checked713, checked736, out737, List.append_assoc]

def out749 : List Schedule := [] ++ (out740.map ([[0, 6], [1, 3], [4], [7], [2], [5]] :: ·) ++
  out741.map ([[0], [6], [1], [3, 4, 7], [2], [5]] :: ·) ++
  out742.map ([[0, 6], [1, 3, 4, 7], [2], [5]] :: ·) ++
  out743.map ([[0, 6], [1], [3], [4], [7], [2, 5]] :: ·) ++
  out695.map ([[0], [6], [1, 3], [4], [7], [2, 5]] :: ·) ++
  out744.map ([[0, 6], [1, 3, 4], [7], [2, 5]] :: ·) ++
  out745.map ([[0, 6], [1, 3], [4, 7], [2, 5]] :: ·) ++
  out746.map ([[0, 6], [1], [3, 4, 7], [2, 5]] :: ·) ++
  out747.map ([[0], [6], [1, 3, 4, 7], [2, 5]] :: ·) ++
  out748.map ([[0, 6], [1, 3, 4, 7], [2, 5]] :: ·) ++ [])

theorem checked749 : fastSearch 4 10 [0, 6, 1, 3, 4, 7, 2, 5] = out749 := by
  rewrite [fastSearch_step, next749]
  have terminal : [0, 6, 1, 3, 4, 7, 2, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 6], [1, 3], [4], [7], [2], [5]] = [6, 0, 3, 1, 4, 7, 2, 5] := rfl
  have step1 : afterEvent [[0], [6], [1], [3, 4, 7], [2], [5]] = [0, 6, 1, 7, 4, 3, 2, 5] := rfl
  have step2 : afterEvent [[0, 6], [1, 3, 4, 7], [2], [5]] = [6, 0, 7, 4, 3, 1, 2, 5] := rfl
  have step3 : afterEvent [[0, 6], [1], [3], [4], [7], [2, 5]] = [6, 0, 1, 3, 4, 7, 5, 2] := rfl
  have step4 : afterEvent [[0], [6], [1, 3], [4], [7], [2, 5]] = [0, 6, 3, 1, 4, 7, 5, 2] := rfl
  have step5 : afterEvent [[0, 6], [1, 3, 4], [7], [2, 5]] = [6, 0, 4, 3, 1, 7, 5, 2] := rfl
  have step6 : afterEvent [[0, 6], [1, 3], [4, 7], [2, 5]] = [6, 0, 3, 1, 7, 4, 5, 2] := rfl
  have step7 : afterEvent [[0, 6], [1], [3, 4, 7], [2, 5]] = [6, 0, 1, 7, 4, 3, 5, 2] := rfl
  have step8 : afterEvent [[0], [6], [1, 3, 4, 7], [2, 5]] = [0, 6, 7, 4, 3, 1, 5, 2] := rfl
  have step9 : afterEvent [[0, 6], [1, 3, 4, 7], [2, 5]] = [6, 0, 7, 4, 3, 1, 5, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked740, checked741, checked742, checked743, checked695, checked744, checked745, checked746, checked747, checked748, out749, List.append_assoc]

def out750 : List Schedule := [] ++ (out738.map ([[0, 1, 6], [3], [4], [2], [7], [5]] :: ·) ++
  out739.map ([[0, 1, 6], [3, 4], [2], [7], [5]] :: ·) ++
  out524.map ([[0, 1], [6], [3], [4], [2, 7], [5]] :: ·) ++
  out749.map ([[0], [1, 6], [3], [4], [2, 7], [5]] :: ·) ++ [])

theorem checked750 : fastSearch 4 11 [0, 1, 6, 3, 4, 2, 7, 5] = out750 := by
  rewrite [fastSearch_step, next750]
  have terminal : [0, 1, 6, 3, 4, 2, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 6], [3], [4], [2], [7], [5]] = [6, 1, 0, 3, 4, 2, 7, 5] := rfl
  have step1 : afterEvent [[0, 1, 6], [3, 4], [2], [7], [5]] = [6, 1, 0, 4, 3, 2, 7, 5] := rfl
  have step2 : afterEvent [[0, 1], [6], [3], [4], [2, 7], [5]] = [1, 0, 6, 3, 4, 7, 2, 5] := rfl
  have step3 : afterEvent [[0], [1, 6], [3], [4], [2, 7], [5]] = [0, 6, 1, 3, 4, 7, 2, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked738, checked739, checked524, checked749, out750, List.append_assoc]

def out756 : List Schedule := [] ++ (out661.map ([[0, 1, 3], [6], [4], [2], [5], [7]] :: ·) ++
  out673.map ([[0, 1], [3, 6], [4], [2], [5], [7]] :: ·) ++
  out678.map ([[0], [1, 3, 6], [4], [2], [5], [7]] :: ·) ++
  out683.map ([[0, 1], [3], [6], [4], [2, 5], [7]] :: ·) ++
  out702.map ([[0], [1, 3], [6], [4], [2, 5], [7]] :: ·) ++
  out711.map ([[0], [1], [3, 6], [4], [2, 5], [7]] :: ·) ++
  out525.map ([[0, 1], [3], [6], [4], [2], [5, 7]] :: ·) ++
  out737.map ([[0], [1, 3], [6], [4], [2], [5, 7]] :: ·) ++
  out750.map ([[0], [1], [3, 6], [4], [2], [5, 7]] :: ·) ++
  out751.map ([[0], [1], [3], [6], [4], [2, 5, 7]] :: ·) ++
  out752.map ([[0, 1, 3], [6], [4], [2, 5, 7]] :: ·) ++
  out753.map ([[0, 1], [3, 6], [4], [2, 5, 7]] :: ·) ++
  out754.map ([[0], [1, 3, 6], [4], [2, 5, 7]] :: ·) ++
  out755.map ([[0, 1, 3, 6], [4], [2, 5, 7]] :: ·) ++ [])

theorem checked756 : fastSearch 4 12 [0, 1, 3, 6, 4, 2, 5, 7] = out756 := by
  rewrite [fastSearch_step, next756]
  have terminal : [0, 1, 3, 6, 4, 2, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 3], [6], [4], [2], [5], [7]] = [3, 1, 0, 6, 4, 2, 5, 7] := rfl
  have step1 : afterEvent [[0, 1], [3, 6], [4], [2], [5], [7]] = [1, 0, 6, 3, 4, 2, 5, 7] := rfl
  have step2 : afterEvent [[0], [1, 3, 6], [4], [2], [5], [7]] = [0, 6, 3, 1, 4, 2, 5, 7] := rfl
  have step3 : afterEvent [[0, 1], [3], [6], [4], [2, 5], [7]] = [1, 0, 3, 6, 4, 5, 2, 7] := rfl
  have step4 : afterEvent [[0], [1, 3], [6], [4], [2, 5], [7]] = [0, 3, 1, 6, 4, 5, 2, 7] := rfl
  have step5 : afterEvent [[0], [1], [3, 6], [4], [2, 5], [7]] = [0, 1, 6, 3, 4, 5, 2, 7] := rfl
  have step6 : afterEvent [[0, 1], [3], [6], [4], [2], [5, 7]] = [1, 0, 3, 6, 4, 2, 7, 5] := rfl
  have step7 : afterEvent [[0], [1, 3], [6], [4], [2], [5, 7]] = [0, 3, 1, 6, 4, 2, 7, 5] := rfl
  have step8 : afterEvent [[0], [1], [3, 6], [4], [2], [5, 7]] = [0, 1, 6, 3, 4, 2, 7, 5] := rfl
  have step9 : afterEvent [[0], [1], [3], [6], [4], [2, 5, 7]] = [0, 1, 3, 6, 4, 7, 5, 2] := rfl
  have step10 : afterEvent [[0, 1, 3], [6], [4], [2, 5, 7]] = [3, 1, 0, 6, 4, 7, 5, 2] := rfl
  have step11 : afterEvent [[0, 1], [3, 6], [4], [2, 5, 7]] = [1, 0, 6, 3, 4, 7, 5, 2] := rfl
  have step12 : afterEvent [[0], [1, 3, 6], [4], [2, 5, 7]] = [0, 6, 3, 1, 4, 7, 5, 2] := rfl
  have step13 : afterEvent [[0, 1, 3, 6], [4], [2, 5, 7]] = [6, 3, 1, 0, 4, 7, 5, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]
  simp only [checked661, checked673, checked678, checked683, checked702, checked711, checked525, checked737, checked750, checked751, checked752, checked753, checked754, checked755, out756, List.append_assoc]

def out766 : List Schedule := [] ++ (out758.map ([[0, 3], [1, 2], [4], [6], [7], [5]] :: ·) ++
  out737.map ([[0], [3], [1], [2, 4, 6], [7], [5]] :: ·) ++
  out759.map ([[0, 3], [1, 2, 4, 6], [7], [5]] :: ·) ++
  out760.map ([[0, 3], [1], [2], [4], [6, 7], [5]] :: ·) ++
  out643.map ([[0], [3], [1, 2], [4], [6, 7], [5]] :: ·) ++
  out761.map ([[0, 3], [1, 2, 4], [6, 7], [5]] :: ·) ++
  out762.map ([[0, 3], [1, 2], [4, 6, 7], [5]] :: ·) ++
  out763.map ([[0, 3], [1], [2, 4, 6, 7], [5]] :: ·) ++
  out764.map ([[0], [3], [1, 2, 4, 6, 7], [5]] :: ·) ++
  out765.map ([[0, 3], [1, 2, 4, 6, 7], [5]] :: ·) ++ [])

theorem checked766 : fastSearch 4 12 [0, 3, 1, 2, 4, 6, 7, 5] = out766 := by
  rewrite [fastSearch_step, next766]
  have terminal : [0, 3, 1, 2, 4, 6, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [1, 2], [4], [6], [7], [5]] = [3, 0, 2, 1, 4, 6, 7, 5] := rfl
  have step1 : afterEvent [[0], [3], [1], [2, 4, 6], [7], [5]] = [0, 3, 1, 6, 4, 2, 7, 5] := rfl
  have step2 : afterEvent [[0, 3], [1, 2, 4, 6], [7], [5]] = [3, 0, 6, 4, 2, 1, 7, 5] := rfl
  have step3 : afterEvent [[0, 3], [1], [2], [4], [6, 7], [5]] = [3, 0, 1, 2, 4, 7, 6, 5] := rfl
  have step4 : afterEvent [[0], [3], [1, 2], [4], [6, 7], [5]] = [0, 3, 2, 1, 4, 7, 6, 5] := rfl
  have step5 : afterEvent [[0, 3], [1, 2, 4], [6, 7], [5]] = [3, 0, 4, 2, 1, 7, 6, 5] := rfl
  have step6 : afterEvent [[0, 3], [1, 2], [4, 6, 7], [5]] = [3, 0, 2, 1, 7, 6, 4, 5] := rfl
  have step7 : afterEvent [[0, 3], [1], [2, 4, 6, 7], [5]] = [3, 0, 1, 7, 6, 4, 2, 5] := rfl
  have step8 : afterEvent [[0], [3], [1, 2, 4, 6, 7], [5]] = [0, 3, 7, 6, 4, 2, 1, 5] := rfl
  have step9 : afterEvent [[0, 3], [1, 2, 4, 6, 7], [5]] = [3, 0, 7, 6, 4, 2, 1, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked758, checked737, checked759, checked760, checked643, checked761, checked762, checked763, checked764, checked765, out766, List.append_assoc]

def out772 : List Schedule := [] ++ (out768.map ([[1, 3], [0, 6], [4], [7], [2], [5]] :: ·) ++
  out769.map ([[1, 3], [0], [6], [4], [7], [2, 5]] :: ·) ++
  out770.map ([[1], [3], [0, 6], [4], [7], [2, 5]] :: ·) ++
  out771.map ([[1, 3], [0, 6], [4, 7], [2, 5]] :: ·) ++ [])

theorem checked772 : fastSearch 4 11 [1, 3, 0, 6, 4, 7, 2, 5] = out772 := by
  rewrite [fastSearch_step, next772]
  have terminal : [1, 3, 0, 6, 4, 7, 2, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [0, 6], [4], [7], [2], [5]] = [3, 1, 6, 0, 4, 7, 2, 5] := rfl
  have step1 : afterEvent [[1, 3], [0], [6], [4], [7], [2, 5]] = [3, 1, 0, 6, 4, 7, 5, 2] := rfl
  have step2 : afterEvent [[1], [3], [0, 6], [4], [7], [2, 5]] = [1, 3, 6, 0, 4, 7, 5, 2] := rfl
  have step3 : afterEvent [[1, 3], [0, 6], [4, 7], [2, 5]] = [3, 1, 6, 0, 7, 4, 5, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked768, checked769, checked770, checked771, out772, List.append_assoc]

def out774 : List Schedule := [] ++ (out767.map ([[1], [0, 3, 6], [4], [2], [7], [5]] :: ·) ++
  out772.map ([[1], [0, 3], [6], [4], [2, 7], [5]] :: ·) ++
  out773.map ([[1], [0], [3, 6], [4], [2, 7], [5]] :: ·) ++ [])

theorem checked774 : fastSearch 4 12 [1, 0, 3, 6, 4, 2, 7, 5] = out774 := by
  rewrite [fastSearch_step, next774]
  have terminal : [1, 0, 3, 6, 4, 2, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 3, 6], [4], [2], [7], [5]] = [1, 6, 3, 0, 4, 2, 7, 5] := rfl
  have step1 : afterEvent [[1], [0, 3], [6], [4], [2, 7], [5]] = [1, 3, 0, 6, 4, 7, 2, 5] := rfl
  have step2 : afterEvent [[1], [0], [3, 6], [4], [2, 7], [5]] = [1, 0, 6, 3, 4, 7, 2, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked767, checked772, checked773, out774, List.append_assoc]

def out791 : List Schedule := [] ++ (out732.map ([[0, 3, 6], [7], [4], [1], [2], [5]] :: ·) ++
  out780.map ([[0, 3], [6, 7], [4], [1], [2], [5]] :: ·) ++
  out781.map ([[0], [3, 6, 7], [4], [1], [2], [5]] :: ·) ++
  out782.map ([[0, 3], [6], [7], [4], [1, 2], [5]] :: ·) ++
  out783.map ([[0], [3, 6], [7], [4], [1, 2], [5]] :: ·) ++
  out784.map ([[0], [3], [6, 7], [4], [1, 2], [5]] :: ·) ++
  out733.map ([[0, 3], [6], [7], [4], [1], [2, 5]] :: ·) ++
  out734.map ([[0], [3, 6], [7], [4], [1], [2, 5]] :: ·) ++
  out785.map ([[0], [3], [6, 7], [4], [1], [2, 5]] :: ·) ++
  out786.map ([[0], [3], [6], [7], [4], [1, 2, 5]] :: ·) ++
  out787.map ([[0, 3, 6], [7], [4], [1, 2, 5]] :: ·) ++
  out788.map ([[0, 3], [6, 7], [4], [1, 2, 5]] :: ·) ++
  out789.map ([[0], [3, 6, 7], [4], [1, 2, 5]] :: ·) ++
  out790.map ([[0, 3, 6, 7], [4], [1, 2, 5]] :: ·) ++ [])

theorem checked791 : fastSearch 4 10 [0, 3, 6, 7, 4, 1, 2, 5] = out791 := by
  rewrite [fastSearch_step, next791]
  have terminal : [0, 3, 6, 7, 4, 1, 2, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3, 6], [7], [4], [1], [2], [5]] = [6, 3, 0, 7, 4, 1, 2, 5] := rfl
  have step1 : afterEvent [[0, 3], [6, 7], [4], [1], [2], [5]] = [3, 0, 7, 6, 4, 1, 2, 5] := rfl
  have step2 : afterEvent [[0], [3, 6, 7], [4], [1], [2], [5]] = [0, 7, 6, 3, 4, 1, 2, 5] := rfl
  have step3 : afterEvent [[0, 3], [6], [7], [4], [1, 2], [5]] = [3, 0, 6, 7, 4, 2, 1, 5] := rfl
  have step4 : afterEvent [[0], [3, 6], [7], [4], [1, 2], [5]] = [0, 6, 3, 7, 4, 2, 1, 5] := rfl
  have step5 : afterEvent [[0], [3], [6, 7], [4], [1, 2], [5]] = [0, 3, 7, 6, 4, 2, 1, 5] := rfl
  have step6 : afterEvent [[0, 3], [6], [7], [4], [1], [2, 5]] = [3, 0, 6, 7, 4, 1, 5, 2] := rfl
  have step7 : afterEvent [[0], [3, 6], [7], [4], [1], [2, 5]] = [0, 6, 3, 7, 4, 1, 5, 2] := rfl
  have step8 : afterEvent [[0], [3], [6, 7], [4], [1], [2, 5]] = [0, 3, 7, 6, 4, 1, 5, 2] := rfl
  have step9 : afterEvent [[0], [3], [6], [7], [4], [1, 2, 5]] = [0, 3, 6, 7, 4, 5, 2, 1] := rfl
  have step10 : afterEvent [[0, 3, 6], [7], [4], [1, 2, 5]] = [6, 3, 0, 7, 4, 5, 2, 1] := rfl
  have step11 : afterEvent [[0, 3], [6, 7], [4], [1, 2, 5]] = [3, 0, 7, 6, 4, 5, 2, 1] := rfl
  have step12 : afterEvent [[0], [3, 6, 7], [4], [1, 2, 5]] = [0, 7, 6, 3, 4, 5, 2, 1] := rfl
  have step13 : afterEvent [[0, 3, 6, 7], [4], [1, 2, 5]] = [7, 6, 3, 0, 4, 5, 2, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]
  simp only [checked732, checked780, checked781, checked782, checked783, checked784, checked733, checked734, checked785, checked786, checked787, checked788, checked789, checked790, out791, List.append_assoc]

def out797 : List Schedule := [] ++ (out777.map ([[0, 3, 6], [1], [4], [7], [2], [5]] :: ·) ++
  out778.map ([[0, 3, 6], [1, 4], [7], [2], [5]] :: ·) ++
  out779.map ([[0, 3, 6], [1], [4, 7], [2], [5]] :: ·) ++
  out791.map ([[0], [3], [6], [1, 4, 7], [2], [5]] :: ·) ++
  out792.map ([[0, 3, 6], [1, 4, 7], [2], [5]] :: ·) ++
  out793.map ([[0, 3], [6], [1], [4], [7], [2, 5]] :: ·) ++
  out676.map ([[0], [3, 6], [1], [4], [7], [2, 5]] :: ·) ++
  out794.map ([[0, 3], [6], [1, 4, 7], [2, 5]] :: ·) ++
  out795.map ([[0], [3, 6], [1, 4, 7], [2, 5]] :: ·) ++
  out796.map ([[0, 3, 6], [1, 4, 7], [2, 5]] :: ·) ++ [])

theorem checked797 : fastSearch 4 11 [0, 3, 6, 1, 4, 7, 2, 5] = out797 := by
  rewrite [fastSearch_step, next797]
  have terminal : [0, 3, 6, 1, 4, 7, 2, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3, 6], [1], [4], [7], [2], [5]] = [6, 3, 0, 1, 4, 7, 2, 5] := rfl
  have step1 : afterEvent [[0, 3, 6], [1, 4], [7], [2], [5]] = [6, 3, 0, 4, 1, 7, 2, 5] := rfl
  have step2 : afterEvent [[0, 3, 6], [1], [4, 7], [2], [5]] = [6, 3, 0, 1, 7, 4, 2, 5] := rfl
  have step3 : afterEvent [[0], [3], [6], [1, 4, 7], [2], [5]] = [0, 3, 6, 7, 4, 1, 2, 5] := rfl
  have step4 : afterEvent [[0, 3, 6], [1, 4, 7], [2], [5]] = [6, 3, 0, 7, 4, 1, 2, 5] := rfl
  have step5 : afterEvent [[0, 3], [6], [1], [4], [7], [2, 5]] = [3, 0, 6, 1, 4, 7, 5, 2] := rfl
  have step6 : afterEvent [[0], [3, 6], [1], [4], [7], [2, 5]] = [0, 6, 3, 1, 4, 7, 5, 2] := rfl
  have step7 : afterEvent [[0, 3], [6], [1, 4, 7], [2, 5]] = [3, 0, 6, 7, 4, 1, 5, 2] := rfl
  have step8 : afterEvent [[0], [3, 6], [1, 4, 7], [2, 5]] = [0, 6, 3, 7, 4, 1, 5, 2] := rfl
  have step9 : afterEvent [[0, 3, 6], [1, 4, 7], [2, 5]] = [6, 3, 0, 7, 4, 1, 5, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked777, checked778, checked779, checked791, checked792, checked793, checked676, checked794, checked795, checked796, out797, List.append_assoc]

def out798 : List Schedule := [] ++ (out775.map ([[0, 3], [1, 6], [4], [2], [7], [5]] :: ·) ++
  out776.map ([[0, 3], [1], [6], [4], [2, 7], [5]] :: ·) ++
  out797.map ([[0], [3], [1, 6], [4], [2, 7], [5]] :: ·) ++ [])

theorem checked798 : fastSearch 4 12 [0, 3, 1, 6, 4, 2, 7, 5] = out798 := by
  rewrite [fastSearch_step, next798]
  have terminal : [0, 3, 1, 6, 4, 2, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [1, 6], [4], [2], [7], [5]] = [3, 0, 6, 1, 4, 2, 7, 5] := rfl
  have step1 : afterEvent [[0, 3], [1], [6], [4], [2, 7], [5]] = [3, 0, 1, 6, 4, 7, 2, 5] := rfl
  have step2 : afterEvent [[0], [3], [1, 6], [4], [2, 7], [5]] = [0, 3, 6, 1, 4, 7, 2, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked775, checked776, checked797, out798, List.append_assoc]

def out800 : List Schedule := [] ++ (out662.map ([[0, 1, 3], [2], [4], [6], [5], [7]] :: ·) ++
  out663.map ([[0, 1, 3], [2, 4], [6], [5], [7]] :: ·) ++
  out668.map ([[0, 1, 3], [2], [4, 6], [5], [7]] :: ·) ++
  out756.map ([[0], [1], [3], [2, 4, 6], [5], [7]] :: ·) ++
  out757.map ([[0, 1, 3], [2, 4, 6], [5], [7]] :: ·) ++
  out530.map ([[0, 1], [3], [2], [4], [6], [5, 7]] :: ·) ++
  out766.map ([[0], [1, 3], [2], [4], [6], [5, 7]] :: ·) ++
  out774.map ([[0, 1], [3], [2, 4, 6], [5, 7]] :: ·) ++
  out798.map ([[0], [1, 3], [2, 4, 6], [5, 7]] :: ·) ++
  out799.map ([[0, 1, 3], [2, 4, 6], [5, 7]] :: ·) ++ [])

theorem checked800 : fastSearch 4 13 [0, 1, 3, 2, 4, 6, 5, 7] = out800 := by
  rewrite [fastSearch_step, next800]
  have terminal : [0, 1, 3, 2, 4, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 3], [2], [4], [6], [5], [7]] = [3, 1, 0, 2, 4, 6, 5, 7] := rfl
  have step1 : afterEvent [[0, 1, 3], [2, 4], [6], [5], [7]] = [3, 1, 0, 4, 2, 6, 5, 7] := rfl
  have step2 : afterEvent [[0, 1, 3], [2], [4, 6], [5], [7]] = [3, 1, 0, 2, 6, 4, 5, 7] := rfl
  have step3 : afterEvent [[0], [1], [3], [2, 4, 6], [5], [7]] = [0, 1, 3, 6, 4, 2, 5, 7] := rfl
  have step4 : afterEvent [[0, 1, 3], [2, 4, 6], [5], [7]] = [3, 1, 0, 6, 4, 2, 5, 7] := rfl
  have step5 : afterEvent [[0, 1], [3], [2], [4], [6], [5, 7]] = [1, 0, 3, 2, 4, 6, 7, 5] := rfl
  have step6 : afterEvent [[0], [1, 3], [2], [4], [6], [5, 7]] = [0, 3, 1, 2, 4, 6, 7, 5] := rfl
  have step7 : afterEvent [[0, 1], [3], [2, 4, 6], [5, 7]] = [1, 0, 3, 6, 4, 2, 7, 5] := rfl
  have step8 : afterEvent [[0], [1, 3], [2, 4, 6], [5, 7]] = [0, 3, 1, 6, 4, 2, 7, 5] := rfl
  have step9 : afterEvent [[0, 1, 3], [2, 4, 6], [5, 7]] = [3, 1, 0, 6, 4, 2, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked662, checked663, checked668, checked756, checked757, checked530, checked766, checked774, checked798, checked799, out800, List.append_assoc]

def out809 : List Schedule := [] ++ (out805.map ([[1, 3], [0, 6], [2], [5], [4], [7]] :: ·) ++
  out806.map ([[1, 3], [0], [6], [2, 5], [4], [7]] :: ·) ++
  out807.map ([[1], [3], [0, 6], [2, 5], [4], [7]] :: ·) ++
  out808.map ([[1, 3], [0, 6], [2, 5], [4, 7]] :: ·) ++ [])

theorem checked809 : fastSearch 4 12 [1, 3, 0, 6, 2, 5, 4, 7] = out809 := by
  rewrite [fastSearch_step, next809]
  have terminal : [1, 3, 0, 6, 2, 5, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [0, 6], [2], [5], [4], [7]] = [3, 1, 6, 0, 2, 5, 4, 7] := rfl
  have step1 : afterEvent [[1, 3], [0], [6], [2, 5], [4], [7]] = [3, 1, 0, 6, 5, 2, 4, 7] := rfl
  have step2 : afterEvent [[1], [3], [0, 6], [2, 5], [4], [7]] = [1, 3, 6, 0, 5, 2, 4, 7] := rfl
  have step3 : afterEvent [[1, 3], [0, 6], [2, 5], [4, 7]] = [3, 1, 6, 0, 5, 2, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked805, checked806, checked807, checked808, out809, List.append_assoc]

def out810 : List Schedule := [] ++ (out809.map ([[1], [0, 3], [2, 6], [5], [4], [7]] :: ·) ++ [])

theorem checked810 : fastSearch 4 13 [1, 0, 3, 2, 6, 5, 4, 7] = out810 := by
  rewrite [fastSearch_step, next810]
  have terminal : [1, 0, 3, 2, 6, 5, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 3], [2, 6], [5], [4], [7]] = [1, 3, 0, 6, 2, 5, 4, 7] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0]
  simp only [checked809, out810, List.append_assoc]

def out823 : List Schedule := [] ++ (out820.map ([[1], [3], [2], [0, 4, 5], [7], [6]] :: ·) ++
  out821.map ([[1, 3], [2], [0], [4], [5, 7], [6]] :: ·) ++
  out822.map ([[1, 3], [2], [0, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked823 : fastSearch 4 12 [1, 3, 2, 0, 4, 5, 7, 6] = out823 := by
  rewrite [fastSearch_step, next823]
  have terminal : [1, 3, 2, 0, 4, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [3], [2], [0, 4, 5], [7], [6]] = [1, 3, 2, 5, 4, 0, 7, 6] := rfl
  have step1 : afterEvent [[1, 3], [2], [0], [4], [5, 7], [6]] = [3, 1, 2, 0, 4, 7, 5, 6] := rfl
  have step2 : afterEvent [[1, 3], [2], [0, 4, 5, 7], [6]] = [3, 1, 2, 7, 5, 4, 0, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked820, checked821, checked822, out823, List.append_assoc]

def out832 : List Schedule := [] ++ (out826.map ([[2], [1, 3, 7], [4], [0], [5], [6]] :: ·) ++
  out827.map ([[2], [1, 3], [7], [4], [0, 5], [6]] :: ·) ++
  out828.map ([[2], [1], [3, 7], [4], [0, 5], [6]] :: ·) ++
  out829.map ([[2], [1, 3], [7], [4], [0], [5, 6]] :: ·) ++
  out505.map ([[2], [1], [3, 7], [4], [0], [5, 6]] :: ·) ++
  out830.map ([[2], [1], [3], [7], [4], [0, 5, 6]] :: ·) ++
  out831.map ([[2], [1, 3, 7], [4], [0, 5, 6]] :: ·) ++ [])

theorem checked832 : fastSearch 4 10 [2, 1, 3, 7, 4, 0, 5, 6] = out832 := by
  rewrite [fastSearch_step, next832]
  have terminal : [2, 1, 3, 7, 4, 0, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 3, 7], [4], [0], [5], [6]] = [2, 7, 3, 1, 4, 0, 5, 6] := rfl
  have step1 : afterEvent [[2], [1, 3], [7], [4], [0, 5], [6]] = [2, 3, 1, 7, 4, 5, 0, 6] := rfl
  have step2 : afterEvent [[2], [1], [3, 7], [4], [0, 5], [6]] = [2, 1, 7, 3, 4, 5, 0, 6] := rfl
  have step3 : afterEvent [[2], [1, 3], [7], [4], [0], [5, 6]] = [2, 3, 1, 7, 4, 0, 6, 5] := rfl
  have step4 : afterEvent [[2], [1], [3, 7], [4], [0], [5, 6]] = [2, 1, 7, 3, 4, 0, 6, 5] := rfl
  have step5 : afterEvent [[2], [1], [3], [7], [4], [0, 5, 6]] = [2, 1, 3, 7, 4, 6, 5, 0] := rfl
  have step6 : afterEvent [[2], [1, 3, 7], [4], [0, 5, 6]] = [2, 7, 3, 1, 4, 6, 5, 0] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked826, checked827, checked828, checked829, checked505, checked830, checked831, out832, List.append_assoc]

def out834 : List Schedule := [] ++ (out832.map ([[2], [1], [3], [0, 4, 7], [5], [6]] :: ·) ++
  out576.map ([[2], [1, 3], [0], [4], [7], [5, 6]] :: ·) ++
  out833.map ([[2], [1, 3], [0, 4, 7], [5, 6]] :: ·) ++ [])

theorem checked834 : fastSearch 4 11 [2, 1, 3, 0, 4, 7, 5, 6] = out834 := by
  rewrite [fastSearch_step, next834]
  have terminal : [2, 1, 3, 0, 4, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [3], [0, 4, 7], [5], [6]] = [2, 1, 3, 7, 4, 0, 5, 6] := rfl
  have step1 : afterEvent [[2], [1, 3], [0], [4], [7], [5, 6]] = [2, 3, 1, 0, 4, 7, 6, 5] := rfl
  have step2 : afterEvent [[2], [1, 3], [0, 4, 7], [5, 6]] = [2, 3, 1, 7, 4, 0, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked832, checked576, checked833, out834, List.append_assoc]

def out842 : List Schedule := [] ++ (out835.map ([[1, 2], [0, 7], [4], [3], [5], [6]] :: ·) ++
  out836.map ([[1, 2], [0], [7], [4], [3, 5], [6]] :: ·) ++
  out837.map ([[1], [2], [0, 7], [4], [3, 5], [6]] :: ·) ++
  out838.map ([[1, 2], [0], [7], [4], [3], [5, 6]] :: ·) ++
  out839.map ([[1], [2], [0, 7], [4], [3], [5, 6]] :: ·) ++
  out840.map ([[1], [2], [0], [7], [4], [3, 5, 6]] :: ·) ++
  out841.map ([[1, 2], [0, 7], [4], [3, 5, 6]] :: ·) ++ [])

theorem checked842 : fastSearch 4 11 [1, 2, 0, 7, 4, 3, 5, 6] = out842 := by
  rewrite [fastSearch_step, next842]
  have terminal : [1, 2, 0, 7, 4, 3, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2], [0, 7], [4], [3], [5], [6]] = [2, 1, 7, 0, 4, 3, 5, 6] := rfl
  have step1 : afterEvent [[1, 2], [0], [7], [4], [3, 5], [6]] = [2, 1, 0, 7, 4, 5, 3, 6] := rfl
  have step2 : afterEvent [[1], [2], [0, 7], [4], [3, 5], [6]] = [1, 2, 7, 0, 4, 5, 3, 6] := rfl
  have step3 : afterEvent [[1, 2], [0], [7], [4], [3], [5, 6]] = [2, 1, 0, 7, 4, 3, 6, 5] := rfl
  have step4 : afterEvent [[1], [2], [0, 7], [4], [3], [5, 6]] = [1, 2, 7, 0, 4, 3, 6, 5] := rfl
  have step5 : afterEvent [[1], [2], [0], [7], [4], [3, 5, 6]] = [1, 2, 0, 7, 4, 6, 5, 3] := rfl
  have step6 : afterEvent [[1, 2], [0, 7], [4], [3, 5, 6]] = [2, 1, 7, 0, 4, 6, 5, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked835, checked836, checked837, checked838, checked839, checked840, checked841, out842, List.append_assoc]

def out848 : List Schedule := [] ++ (out834.map ([[1, 2], [0, 3], [4], [7], [5], [6]] :: ·) ++
  out842.map ([[1], [2], [0], [3, 4, 7], [5], [6]] :: ·) ++
  out843.map ([[1, 2], [0, 3, 4, 7], [5], [6]] :: ·) ++
  out500.map ([[1, 2], [0], [3], [4], [7], [5, 6]] :: ·) ++
  out512.map ([[1], [2], [0, 3], [4], [7], [5, 6]] :: ·) ++
  out513.map ([[1, 2], [0, 3, 4], [7], [5, 6]] :: ·) ++
  out844.map ([[1, 2], [0, 3], [4, 7], [5, 6]] :: ·) ++
  out845.map ([[1, 2], [0], [3, 4, 7], [5, 6]] :: ·) ++
  out846.map ([[1], [2], [0, 3, 4, 7], [5, 6]] :: ·) ++
  out847.map ([[1, 2], [0, 3, 4, 7], [5, 6]] :: ·) ++ [])

theorem checked848 : fastSearch 4 12 [1, 2, 0, 3, 4, 7, 5, 6] = out848 := by
  rewrite [fastSearch_step, next848]
  have terminal : [1, 2, 0, 3, 4, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2], [0, 3], [4], [7], [5], [6]] = [2, 1, 3, 0, 4, 7, 5, 6] := rfl
  have step1 : afterEvent [[1], [2], [0], [3, 4, 7], [5], [6]] = [1, 2, 0, 7, 4, 3, 5, 6] := rfl
  have step2 : afterEvent [[1, 2], [0, 3, 4, 7], [5], [6]] = [2, 1, 7, 4, 3, 0, 5, 6] := rfl
  have step3 : afterEvent [[1, 2], [0], [3], [4], [7], [5, 6]] = [2, 1, 0, 3, 4, 7, 6, 5] := rfl
  have step4 : afterEvent [[1], [2], [0, 3], [4], [7], [5, 6]] = [1, 2, 3, 0, 4, 7, 6, 5] := rfl
  have step5 : afterEvent [[1, 2], [0, 3, 4], [7], [5, 6]] = [2, 1, 4, 3, 0, 7, 6, 5] := rfl
  have step6 : afterEvent [[1, 2], [0, 3], [4, 7], [5, 6]] = [2, 1, 3, 0, 7, 4, 6, 5] := rfl
  have step7 : afterEvent [[1, 2], [0], [3, 4, 7], [5, 6]] = [2, 1, 0, 7, 4, 3, 6, 5] := rfl
  have step8 : afterEvent [[1], [2], [0, 3, 4, 7], [5, 6]] = [1, 2, 7, 4, 3, 0, 6, 5] := rfl
  have step9 : afterEvent [[1, 2], [0, 3, 4, 7], [5, 6]] = [2, 1, 7, 4, 3, 0, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked834, checked842, checked843, checked500, checked512, checked513, checked844, checked845, checked846, checked847, out848, List.append_assoc]

def out855 : List Schedule := [] ++ (out849.map ([[1], [0, 3, 7], [4], [2], [5], [6]] :: ·) ++
  out850.map ([[1], [0, 3], [7], [4], [2, 5], [6]] :: ·) ++
  out851.map ([[1], [0], [3, 7], [4], [2, 5], [6]] :: ·) ++
  out526.map ([[1], [0, 3], [7], [4], [2], [5, 6]] :: ·) ++
  out852.map ([[1], [0], [3, 7], [4], [2], [5, 6]] :: ·) ++
  out853.map ([[1], [0], [3], [7], [4], [2, 5, 6]] :: ·) ++
  out854.map ([[1], [0, 3, 7], [4], [2, 5, 6]] :: ·) ++ [])

theorem checked855 : fastSearch 4 11 [1, 0, 3, 7, 4, 2, 5, 6] = out855 := by
  rewrite [fastSearch_step, next855]
  have terminal : [1, 0, 3, 7, 4, 2, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 3, 7], [4], [2], [5], [6]] = [1, 7, 3, 0, 4, 2, 5, 6] := rfl
  have step1 : afterEvent [[1], [0, 3], [7], [4], [2, 5], [6]] = [1, 3, 0, 7, 4, 5, 2, 6] := rfl
  have step2 : afterEvent [[1], [0], [3, 7], [4], [2, 5], [6]] = [1, 0, 7, 3, 4, 5, 2, 6] := rfl
  have step3 : afterEvent [[1], [0, 3], [7], [4], [2], [5, 6]] = [1, 3, 0, 7, 4, 2, 6, 5] := rfl
  have step4 : afterEvent [[1], [0], [3, 7], [4], [2], [5, 6]] = [1, 0, 7, 3, 4, 2, 6, 5] := rfl
  have step5 : afterEvent [[1], [0], [3], [7], [4], [2, 5, 6]] = [1, 0, 3, 7, 4, 6, 5, 2] := rfl
  have step6 : afterEvent [[1], [0, 3, 7], [4], [2, 5, 6]] = [1, 7, 3, 0, 4, 6, 5, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked849, checked850, checked851, checked526, checked852, checked853, checked854, out855, List.append_assoc]

def out857 : List Schedule := [] ++ (out855.map ([[1], [0], [3], [2, 4, 7], [5], [6]] :: ·) ++
  out528.map ([[1], [0, 3], [2], [4], [7], [5, 6]] :: ·) ++
  out856.map ([[1], [0, 3], [2, 4, 7], [5, 6]] :: ·) ++ [])

theorem checked857 : fastSearch 4 12 [1, 0, 3, 2, 4, 7, 5, 6] = out857 := by
  rewrite [fastSearch_step, next857]
  have terminal : [1, 0, 3, 2, 4, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0], [3], [2, 4, 7], [5], [6]] = [1, 0, 3, 7, 4, 2, 5, 6] := rfl
  have step1 : afterEvent [[1], [0, 3], [2], [4], [7], [5, 6]] = [1, 3, 0, 2, 4, 7, 6, 5] := rfl
  have step2 : afterEvent [[1], [0, 3], [2, 4, 7], [5, 6]] = [1, 3, 0, 7, 4, 2, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked855, checked528, checked856, out857, List.append_assoc]

def out863 : List Schedule := [] ++ (out823.map ([[1], [0, 2, 3], [4], [5], [7], [6]] :: ·) ++
  out824.map ([[1], [0, 2, 3], [4, 5], [7], [6]] :: ·) ++
  out381.map ([[1], [0], [2], [3, 4, 5], [7], [6]] :: ·) ++
  out825.map ([[1], [0, 2, 3, 4, 5], [7], [6]] :: ·) ++
  out848.map ([[1], [0, 2], [3], [4], [5, 7], [6]] :: ·) ++
  out857.map ([[1], [0], [2, 3], [4], [5, 7], [6]] :: ·) ++
  out858.map ([[1], [0, 2, 3, 4], [5, 7], [6]] :: ·) ++
  out859.map ([[1], [0, 2, 3], [4, 5, 7], [6]] :: ·) ++
  out860.map ([[1], [0, 2], [3, 4, 5, 7], [6]] :: ·) ++
  out861.map ([[1], [0], [2, 3, 4, 5, 7], [6]] :: ·) ++
  out862.map ([[1], [0, 2, 3, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked863 : fastSearch 4 13 [1, 0, 2, 3, 4, 5, 7, 6] = out863 := by
  rewrite [fastSearch_step, next863]
  have terminal : [1, 0, 2, 3, 4, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 3], [4], [5], [7], [6]] = [1, 3, 2, 0, 4, 5, 7, 6] := rfl
  have step1 : afterEvent [[1], [0, 2, 3], [4, 5], [7], [6]] = [1, 3, 2, 0, 5, 4, 7, 6] := rfl
  have step2 : afterEvent [[1], [0], [2], [3, 4, 5], [7], [6]] = [1, 0, 2, 5, 4, 3, 7, 6] := rfl
  have step3 : afterEvent [[1], [0, 2, 3, 4, 5], [7], [6]] = [1, 5, 4, 3, 2, 0, 7, 6] := rfl
  have step4 : afterEvent [[1], [0, 2], [3], [4], [5, 7], [6]] = [1, 2, 0, 3, 4, 7, 5, 6] := rfl
  have step5 : afterEvent [[1], [0], [2, 3], [4], [5, 7], [6]] = [1, 0, 3, 2, 4, 7, 5, 6] := rfl
  have step6 : afterEvent [[1], [0, 2, 3, 4], [5, 7], [6]] = [1, 4, 3, 2, 0, 7, 5, 6] := rfl
  have step7 : afterEvent [[1], [0, 2, 3], [4, 5, 7], [6]] = [1, 3, 2, 0, 7, 5, 4, 6] := rfl
  have step8 : afterEvent [[1], [0, 2], [3, 4, 5, 7], [6]] = [1, 2, 0, 7, 5, 4, 3, 6] := rfl
  have step9 : afterEvent [[1], [0], [2, 3, 4, 5, 7], [6]] = [1, 0, 7, 5, 4, 3, 2, 6] := rfl
  have step10 : afterEvent [[1], [0, 2, 3, 4, 5, 7], [6]] = [1, 7, 5, 4, 3, 2, 0, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked823, checked824, checked381, checked825, checked848, checked857, checked858, checked859, checked860, checked861, checked862, out863, List.append_assoc]

def out869 : List Schedule := [] ++ (out865.map ([[2, 3], [0, 5], [4], [7], [1], [6]] :: ·) ++
  out866.map ([[2, 3], [0], [5], [4], [7], [1, 6]] :: ·) ++
  out867.map ([[2], [3], [0, 5], [4], [7], [1, 6]] :: ·) ++
  out868.map ([[2, 3], [0, 5], [4, 7], [1, 6]] :: ·) ++ [])

theorem checked869 : fastSearch 4 10 [2, 3, 0, 5, 4, 7, 1, 6] = out869 := by
  rewrite [fastSearch_step, next869]
  have terminal : [2, 3, 0, 5, 4, 7, 1, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2, 3], [0, 5], [4], [7], [1], [6]] = [3, 2, 5, 0, 4, 7, 1, 6] := rfl
  have step1 : afterEvent [[2, 3], [0], [5], [4], [7], [1, 6]] = [3, 2, 0, 5, 4, 7, 6, 1] := rfl
  have step2 : afterEvent [[2], [3], [0, 5], [4], [7], [1, 6]] = [2, 3, 5, 0, 4, 7, 6, 1] := rfl
  have step3 : afterEvent [[2, 3], [0, 5], [4, 7], [1, 6]] = [3, 2, 5, 0, 7, 4, 6, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked865, checked866, checked867, checked868, out869, List.append_assoc]

def out871 : List Schedule := [] ++ (out864.map ([[2], [0, 3, 5], [4], [1], [7], [6]] :: ·) ++
  out869.map ([[2], [0, 3], [5], [4], [1, 7], [6]] :: ·) ++
  out870.map ([[2], [0], [3, 5], [4], [1, 7], [6]] :: ·) ++ [])

theorem checked871 : fastSearch 4 11 [2, 0, 3, 5, 4, 1, 7, 6] = out871 := by
  rewrite [fastSearch_step, next871]
  have terminal : [2, 0, 3, 5, 4, 1, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 3, 5], [4], [1], [7], [6]] = [2, 5, 3, 0, 4, 1, 7, 6] := rfl
  have step1 : afterEvent [[2], [0, 3], [5], [4], [1, 7], [6]] = [2, 3, 0, 5, 4, 7, 1, 6] := rfl
  have step2 : afterEvent [[2], [0], [3, 5], [4], [1, 7], [6]] = [2, 0, 5, 3, 4, 7, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked864, checked869, checked870, out871, List.append_assoc]

def out880 : List Schedule := [] ++ (out873.map ([[2, 3], [0, 7], [4], [1], [5], [6]] :: ·) ++
  out874.map ([[2, 3], [0], [7], [4], [1, 5], [6]] :: ·) ++
  out875.map ([[2], [3], [0, 7], [4], [1, 5], [6]] :: ·) ++
  out876.map ([[2, 3], [0], [7], [4], [1], [5, 6]] :: ·) ++
  out877.map ([[2], [3], [0, 7], [4], [1], [5, 6]] :: ·) ++
  out878.map ([[2], [3], [0], [7], [4], [1, 5, 6]] :: ·) ++
  out879.map ([[2, 3], [0, 7], [4], [1, 5, 6]] :: ·) ++ [])

theorem checked880 : fastSearch 4 10 [2, 3, 0, 7, 4, 1, 5, 6] = out880 := by
  rewrite [fastSearch_step, next880]
  have terminal : [2, 3, 0, 7, 4, 1, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2, 3], [0, 7], [4], [1], [5], [6]] = [3, 2, 7, 0, 4, 1, 5, 6] := rfl
  have step1 : afterEvent [[2, 3], [0], [7], [4], [1, 5], [6]] = [3, 2, 0, 7, 4, 5, 1, 6] := rfl
  have step2 : afterEvent [[2], [3], [0, 7], [4], [1, 5], [6]] = [2, 3, 7, 0, 4, 5, 1, 6] := rfl
  have step3 : afterEvent [[2, 3], [0], [7], [4], [1], [5, 6]] = [3, 2, 0, 7, 4, 1, 6, 5] := rfl
  have step4 : afterEvent [[2], [3], [0, 7], [4], [1], [5, 6]] = [2, 3, 7, 0, 4, 1, 6, 5] := rfl
  have step5 : afterEvent [[2], [3], [0], [7], [4], [1, 5, 6]] = [2, 3, 0, 7, 4, 6, 5, 1] := rfl
  have step6 : afterEvent [[2, 3], [0, 7], [4], [1, 5, 6]] = [3, 2, 7, 0, 4, 6, 5, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked873, checked874, checked875, checked876, checked877, checked878, checked879, out880, List.append_assoc]

def out885 : List Schedule := [] ++ (out872.map ([[2, 3], [0, 1], [4], [7], [5], [6]] :: ·) ++
  out880.map ([[2], [3], [0], [1, 4, 7], [5], [6]] :: ·) ++
  out881.map ([[2, 3], [0, 1, 4, 7], [5], [6]] :: ·) ++
  out575.map ([[2, 3], [0], [1], [4], [7], [5, 6]] :: ·) ++
  out576.map ([[2], [3], [0, 1], [4], [7], [5, 6]] :: ·) ++
  out577.map ([[2, 3], [0, 1, 4], [7], [5, 6]] :: ·) ++
  out503.map ([[2, 3], [0, 1], [4, 7], [5, 6]] :: ·) ++
  out882.map ([[2, 3], [0], [1, 4, 7], [5, 6]] :: ·) ++
  out883.map ([[2], [3], [0, 1, 4, 7], [5, 6]] :: ·) ++
  out884.map ([[2, 3], [0, 1, 4, 7], [5, 6]] :: ·) ++ [])

theorem checked885 : fastSearch 4 11 [2, 3, 0, 1, 4, 7, 5, 6] = out885 := by
  rewrite [fastSearch_step, next885]
  have terminal : [2, 3, 0, 1, 4, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2, 3], [0, 1], [4], [7], [5], [6]] = [3, 2, 1, 0, 4, 7, 5, 6] := rfl
  have step1 : afterEvent [[2], [3], [0], [1, 4, 7], [5], [6]] = [2, 3, 0, 7, 4, 1, 5, 6] := rfl
  have step2 : afterEvent [[2, 3], [0, 1, 4, 7], [5], [6]] = [3, 2, 7, 4, 1, 0, 5, 6] := rfl
  have step3 : afterEvent [[2, 3], [0], [1], [4], [7], [5, 6]] = [3, 2, 0, 1, 4, 7, 6, 5] := rfl
  have step4 : afterEvent [[2], [3], [0, 1], [4], [7], [5, 6]] = [2, 3, 1, 0, 4, 7, 6, 5] := rfl
  have step5 : afterEvent [[2, 3], [0, 1, 4], [7], [5, 6]] = [3, 2, 4, 1, 0, 7, 6, 5] := rfl
  have step6 : afterEvent [[2, 3], [0, 1], [4, 7], [5, 6]] = [3, 2, 1, 0, 7, 4, 6, 5] := rfl
  have step7 : afterEvent [[2, 3], [0], [1, 4, 7], [5, 6]] = [3, 2, 0, 7, 4, 1, 6, 5] := rfl
  have step8 : afterEvent [[2], [3], [0, 1, 4, 7], [5, 6]] = [2, 3, 7, 4, 1, 0, 6, 5] := rfl
  have step9 : afterEvent [[2, 3], [0, 1, 4, 7], [5, 6]] = [3, 2, 7, 4, 1, 0, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked872, checked880, checked881, checked575, checked576, checked577, checked503, checked882, checked883, checked884, out885, List.append_assoc]

def out887 : List Schedule := [] ++ (out871.map ([[2], [0], [3], [1, 4, 5], [7], [6]] :: ·) ++
  out885.map ([[2], [0, 3], [1], [4], [5, 7], [6]] :: ·) ++
  out886.map ([[2], [0, 3], [1, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked887 : fastSearch 4 12 [2, 0, 3, 1, 4, 5, 7, 6] = out887 := by
  rewrite [fastSearch_step, next887]
  have terminal : [2, 0, 3, 1, 4, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0], [3], [1, 4, 5], [7], [6]] = [2, 0, 3, 5, 4, 1, 7, 6] := rfl
  have step1 : afterEvent [[2], [0, 3], [1], [4], [5, 7], [6]] = [2, 3, 0, 1, 4, 7, 5, 6] := rfl
  have step2 : afterEvent [[2], [0, 3], [1, 4, 5, 7], [6]] = [2, 3, 0, 7, 5, 4, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked871, checked885, checked886, out887, List.append_assoc]

def out895 : List Schedule := [] ++ (out890.map ([[2], [0, 1, 7], [4], [3], [5], [6]] :: ·) ++
  out836.map ([[2], [0, 1], [7], [4], [3, 5], [6]] :: ·) ++
  out891.map ([[2], [0], [1, 7], [4], [3, 5], [6]] :: ·) ++
  out838.map ([[2], [0, 1], [7], [4], [3], [5, 6]] :: ·) ++
  out892.map ([[2], [0], [1, 7], [4], [3], [5, 6]] :: ·) ++
  out893.map ([[2], [0], [1], [7], [4], [3, 5, 6]] :: ·) ++
  out894.map ([[2], [0, 1, 7], [4], [3, 5, 6]] :: ·) ++ [])

theorem checked895 : fastSearch 4 11 [2, 0, 1, 7, 4, 3, 5, 6] = out895 := by
  rewrite [fastSearch_step, next895]
  have terminal : [2, 0, 1, 7, 4, 3, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 1, 7], [4], [3], [5], [6]] = [2, 7, 1, 0, 4, 3, 5, 6] := rfl
  have step1 : afterEvent [[2], [0, 1], [7], [4], [3, 5], [6]] = [2, 1, 0, 7, 4, 5, 3, 6] := rfl
  have step2 : afterEvent [[2], [0], [1, 7], [4], [3, 5], [6]] = [2, 0, 7, 1, 4, 5, 3, 6] := rfl
  have step3 : afterEvent [[2], [0, 1], [7], [4], [3], [5, 6]] = [2, 1, 0, 7, 4, 3, 6, 5] := rfl
  have step4 : afterEvent [[2], [0], [1, 7], [4], [3], [5, 6]] = [2, 0, 7, 1, 4, 3, 6, 5] := rfl
  have step5 : afterEvent [[2], [0], [1], [7], [4], [3, 5, 6]] = [2, 0, 1, 7, 4, 6, 5, 3] := rfl
  have step6 : afterEvent [[2], [0, 1, 7], [4], [3, 5, 6]] = [2, 7, 1, 0, 4, 6, 5, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked890, checked836, checked891, checked838, checked892, checked893, checked894, out895, List.append_assoc]

def out899 : List Schedule := [] ++ (out20.map ([[2], [0, 1, 3], [4], [7], [5], [6]] :: ·) ++
  out889.map ([[2], [0, 1, 3], [4, 7], [5], [6]] :: ·) ++
  out895.map ([[2], [0], [1], [3, 4, 7], [5], [6]] :: ·) ++
  out896.map ([[2], [0, 1, 3, 4, 7], [5], [6]] :: ·) ++
  out500.map ([[2], [0, 1], [3], [4], [7], [5, 6]] :: ·) ++
  out630.map ([[2], [0], [1, 3], [4], [7], [5, 6]] :: ·) ++
  out631.map ([[2], [0, 1, 3, 4], [7], [5, 6]] :: ·) ++
  out845.map ([[2], [0, 1], [3, 4, 7], [5, 6]] :: ·) ++
  out897.map ([[2], [0], [1, 3, 4, 7], [5, 6]] :: ·) ++
  out898.map ([[2], [0, 1, 3, 4, 7], [5, 6]] :: ·) ++ [])

theorem checked899 : fastSearch 4 12 [2, 0, 1, 3, 4, 7, 5, 6] = out899 := by
  rewrite [fastSearch_step, next899]
  have terminal : [2, 0, 1, 3, 4, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 1, 3], [4], [7], [5], [6]] = [2, 3, 1, 0, 4, 7, 5, 6] := rfl
  have step1 : afterEvent [[2], [0, 1, 3], [4, 7], [5], [6]] = [2, 3, 1, 0, 7, 4, 5, 6] := rfl
  have step2 : afterEvent [[2], [0], [1], [3, 4, 7], [5], [6]] = [2, 0, 1, 7, 4, 3, 5, 6] := rfl
  have step3 : afterEvent [[2], [0, 1, 3, 4, 7], [5], [6]] = [2, 7, 4, 3, 1, 0, 5, 6] := rfl
  have step4 : afterEvent [[2], [0, 1], [3], [4], [7], [5, 6]] = [2, 1, 0, 3, 4, 7, 6, 5] := rfl
  have step5 : afterEvent [[2], [0], [1, 3], [4], [7], [5, 6]] = [2, 0, 3, 1, 4, 7, 6, 5] := rfl
  have step6 : afterEvent [[2], [0, 1, 3, 4], [7], [5, 6]] = [2, 4, 3, 1, 0, 7, 6, 5] := rfl
  have step7 : afterEvent [[2], [0, 1], [3, 4, 7], [5, 6]] = [2, 1, 0, 7, 4, 3, 6, 5] := rfl
  have step8 : afterEvent [[2], [0], [1, 3, 4, 7], [5, 6]] = [2, 0, 7, 4, 3, 1, 6, 5] := rfl
  have step9 : afterEvent [[2], [0, 1, 3, 4, 7], [5, 6]] = [2, 7, 4, 3, 1, 0, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked20, checked889, checked895, checked896, checked500, checked630, checked631, checked845, checked897, checked898, out899, List.append_assoc]

def out916 : List Schedule := [] ++ (out902.map ([[0, 2, 3], [7], [4], [1], [5], [6]] :: ·) ++
  out903.map ([[0, 2], [3, 7], [4], [1], [5], [6]] :: ·) ++
  out904.map ([[0], [2, 3, 7], [4], [1], [5], [6]] :: ·) ++
  out905.map ([[0, 2], [3], [7], [4], [1, 5], [6]] :: ·) ++
  out906.map ([[0], [2, 3], [7], [4], [1, 5], [6]] :: ·) ++
  out907.map ([[0], [2], [3, 7], [4], [1, 5], [6]] :: ·) ++
  out908.map ([[0, 2], [3], [7], [4], [1], [5, 6]] :: ·) ++
  out909.map ([[0], [2, 3], [7], [4], [1], [5, 6]] :: ·) ++
  out910.map ([[0], [2], [3, 7], [4], [1], [5, 6]] :: ·) ++
  out911.map ([[0], [2], [3], [7], [4], [1, 5, 6]] :: ·) ++
  out912.map ([[0, 2, 3], [7], [4], [1, 5, 6]] :: ·) ++
  out913.map ([[0, 2], [3, 7], [4], [1, 5, 6]] :: ·) ++
  out914.map ([[0], [2, 3, 7], [4], [1, 5, 6]] :: ·) ++
  out915.map ([[0, 2, 3, 7], [4], [1, 5, 6]] :: ·) ++ [])

theorem checked916 : fastSearch 4 11 [0, 2, 3, 7, 4, 1, 5, 6] = out916 := by
  rewrite [fastSearch_step, next916]
  have terminal : [0, 2, 3, 7, 4, 1, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 3], [7], [4], [1], [5], [6]] = [3, 2, 0, 7, 4, 1, 5, 6] := rfl
  have step1 : afterEvent [[0, 2], [3, 7], [4], [1], [5], [6]] = [2, 0, 7, 3, 4, 1, 5, 6] := rfl
  have step2 : afterEvent [[0], [2, 3, 7], [4], [1], [5], [6]] = [0, 7, 3, 2, 4, 1, 5, 6] := rfl
  have step3 : afterEvent [[0, 2], [3], [7], [4], [1, 5], [6]] = [2, 0, 3, 7, 4, 5, 1, 6] := rfl
  have step4 : afterEvent [[0], [2, 3], [7], [4], [1, 5], [6]] = [0, 3, 2, 7, 4, 5, 1, 6] := rfl
  have step5 : afterEvent [[0], [2], [3, 7], [4], [1, 5], [6]] = [0, 2, 7, 3, 4, 5, 1, 6] := rfl
  have step6 : afterEvent [[0, 2], [3], [7], [4], [1], [5, 6]] = [2, 0, 3, 7, 4, 1, 6, 5] := rfl
  have step7 : afterEvent [[0], [2, 3], [7], [4], [1], [5, 6]] = [0, 3, 2, 7, 4, 1, 6, 5] := rfl
  have step8 : afterEvent [[0], [2], [3, 7], [4], [1], [5, 6]] = [0, 2, 7, 3, 4, 1, 6, 5] := rfl
  have step9 : afterEvent [[0], [2], [3], [7], [4], [1, 5, 6]] = [0, 2, 3, 7, 4, 6, 5, 1] := rfl
  have step10 : afterEvent [[0, 2, 3], [7], [4], [1, 5, 6]] = [3, 2, 0, 7, 4, 6, 5, 1] := rfl
  have step11 : afterEvent [[0, 2], [3, 7], [4], [1, 5, 6]] = [2, 0, 7, 3, 4, 6, 5, 1] := rfl
  have step12 : afterEvent [[0], [2, 3, 7], [4], [1, 5, 6]] = [0, 7, 3, 2, 4, 6, 5, 1] := rfl
  have step13 : afterEvent [[0, 2, 3, 7], [4], [1, 5, 6]] = [7, 3, 2, 0, 4, 6, 5, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]
  simp only [checked902, checked903, checked904, checked905, checked906, checked907, checked908, checked909, checked910, checked911, checked912, checked913, checked914, checked915, out916, List.append_assoc]

def out921 : List Schedule := [] ++ (out212.map ([[0, 2, 3], [1], [4], [7], [5], [6]] :: ·) ++
  out900.map ([[0, 2, 3], [1, 4], [7], [5], [6]] :: ·) ++
  out901.map ([[0, 2, 3], [1], [4, 7], [5], [6]] :: ·) ++
  out916.map ([[0], [2], [3], [1, 4, 7], [5], [6]] :: ·) ++
  out917.map ([[0, 2, 3], [1, 4, 7], [5], [6]] :: ·) ++
  out630.map ([[0, 2], [3], [1], [4], [7], [5, 6]] :: ·) ++
  out643.map ([[0], [2, 3], [1], [4], [7], [5, 6]] :: ·) ++
  out918.map ([[0, 2], [3], [1, 4, 7], [5, 6]] :: ·) ++
  out919.map ([[0], [2, 3], [1, 4, 7], [5, 6]] :: ·) ++
  out920.map ([[0, 2, 3], [1, 4, 7], [5, 6]] :: ·) ++ [])

theorem checked921 : fastSearch 4 12 [0, 2, 3, 1, 4, 7, 5, 6] = out921 := by
  rewrite [fastSearch_step, next921]
  have terminal : [0, 2, 3, 1, 4, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 3], [1], [4], [7], [5], [6]] = [3, 2, 0, 1, 4, 7, 5, 6] := rfl
  have step1 : afterEvent [[0, 2, 3], [1, 4], [7], [5], [6]] = [3, 2, 0, 4, 1, 7, 5, 6] := rfl
  have step2 : afterEvent [[0, 2, 3], [1], [4, 7], [5], [6]] = [3, 2, 0, 1, 7, 4, 5, 6] := rfl
  have step3 : afterEvent [[0], [2], [3], [1, 4, 7], [5], [6]] = [0, 2, 3, 7, 4, 1, 5, 6] := rfl
  have step4 : afterEvent [[0, 2, 3], [1, 4, 7], [5], [6]] = [3, 2, 0, 7, 4, 1, 5, 6] := rfl
  have step5 : afterEvent [[0, 2], [3], [1], [4], [7], [5, 6]] = [2, 0, 3, 1, 4, 7, 6, 5] := rfl
  have step6 : afterEvent [[0], [2, 3], [1], [4], [7], [5, 6]] = [0, 3, 2, 1, 4, 7, 6, 5] := rfl
  have step7 : afterEvent [[0, 2], [3], [1, 4, 7], [5, 6]] = [2, 0, 3, 7, 4, 1, 6, 5] := rfl
  have step8 : afterEvent [[0], [2, 3], [1, 4, 7], [5, 6]] = [0, 3, 2, 7, 4, 1, 6, 5] := rfl
  have step9 : afterEvent [[0, 2, 3], [1, 4, 7], [5, 6]] = [3, 2, 0, 7, 4, 1, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked212, checked900, checked901, checked916, checked917, checked630, checked643, checked918, checked919, checked920, out921, List.append_assoc]

end MarkedDeterminantCoverage4
