/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/Paths/Part01
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/Paths/Part01.checked7
   digest: Combine exact sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.FastReduction0
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.FastReduction1
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.FastReduction2
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.FastReduction3
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.FastReduction4
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.FastReduction5
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.FastReduction6
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.FastReduction7
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.FastReduction8
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.FastReduction9
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.FastReduction10
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.FastReduction11
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.FastReduction12
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.FastReduction13
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.FastReduction14
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.FastReduction15
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.FastReduction16
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.FastReduction17
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.FastReduction18
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.FastReduction19
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.FastReduction20
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.FastReduction21
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.FastReduction22
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.FastReduction23
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.FastReduction24
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.FastReduction25
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.FastReduction26
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.FastReduction27
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.FastReduction28
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.FastReduction29
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.FastReduction30
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.FastReduction31
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.FastReduction32
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.FastReduction33
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.FastReduction34

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0

attribute [local irreducible] fastSearch

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out7 : List Schedule := [] ++ (out4.map ([[2], [1, 3], [0, 4], [5], [7], [6]] :: ·) ++
  out5.map ([[2], [1], [3], [0], [4, 5, 7], [6]] :: ·) ++
  out6.map ([[2], [1, 3], [0, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked7 : fastSearch 5 12 [2, 1, 3, 0, 4, 5, 7, 6] = out7 := by
  rewrite [fastSearch_step, next7]
  have terminal : [2, 1, 3, 0, 4, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 3], [0, 4], [5], [7], [6]] = [2, 3, 1, 4, 0, 5, 7, 6] := rfl
  have step1 : afterEvent [[2], [1], [3], [0], [4, 5, 7], [6]] = [2, 1, 3, 0, 7, 5, 4, 6] := rfl
  have step2 : afterEvent [[2], [1, 3], [0, 4, 5, 7], [6]] = [2, 3, 1, 7, 5, 4, 0, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked4, checked5, checked6, out7, List.append_assoc]

def out14 : List Schedule := [] ++ (out0.map ([[2], [1], [0, 3, 4], [5], [6], [7]] :: ·) ++
  out1.map ([[2], [1], [0, 3, 4], [5, 6], [7]] :: ·) ++
  out2.map ([[2], [1], [0], [3], [4, 5, 6], [7]] :: ·) ++
  out3.map ([[2], [1], [0, 3, 4, 5, 6], [7]] :: ·) ++
  out7.map ([[2], [1], [0, 3], [4], [5], [6, 7]] :: ·) ++
  out8.map ([[2], [1], [0], [3, 4], [5], [6, 7]] :: ·) ++
  out9.map ([[2], [1], [0, 3, 4, 5], [6, 7]] :: ·) ++
  out10.map ([[2], [1], [0, 3, 4], [5, 6, 7]] :: ·) ++
  out11.map ([[2], [1], [0, 3], [4, 5, 6, 7]] :: ·) ++
  out12.map ([[2], [1], [0], [3, 4, 5, 6, 7]] :: ·) ++
  out13.map ([[2], [1], [0, 3, 4, 5, 6, 7]] :: ·) ++ [])

theorem checked14 : fastSearch 5 13 [2, 1, 0, 3, 4, 5, 6, 7] = out14 := by
  rewrite [fastSearch_step, next14]
  have terminal : [2, 1, 0, 3, 4, 5, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0, 3, 4], [5], [6], [7]] = [2, 1, 4, 3, 0, 5, 6, 7] := rfl
  have step1 : afterEvent [[2], [1], [0, 3, 4], [5, 6], [7]] = [2, 1, 4, 3, 0, 6, 5, 7] := rfl
  have step2 : afterEvent [[2], [1], [0], [3], [4, 5, 6], [7]] = [2, 1, 0, 3, 6, 5, 4, 7] := rfl
  have step3 : afterEvent [[2], [1], [0, 3, 4, 5, 6], [7]] = [2, 1, 6, 5, 4, 3, 0, 7] := rfl
  have step4 : afterEvent [[2], [1], [0, 3], [4], [5], [6, 7]] = [2, 1, 3, 0, 4, 5, 7, 6] := rfl
  have step5 : afterEvent [[2], [1], [0], [3, 4], [5], [6, 7]] = [2, 1, 0, 4, 3, 5, 7, 6] := rfl
  have step6 : afterEvent [[2], [1], [0, 3, 4, 5], [6, 7]] = [2, 1, 5, 4, 3, 0, 7, 6] := rfl
  have step7 : afterEvent [[2], [1], [0, 3, 4], [5, 6, 7]] = [2, 1, 4, 3, 0, 7, 6, 5] := rfl
  have step8 : afterEvent [[2], [1], [0, 3], [4, 5, 6, 7]] = [2, 1, 3, 0, 7, 6, 5, 4] := rfl
  have step9 : afterEvent [[2], [1], [0], [3, 4, 5, 6, 7]] = [2, 1, 0, 7, 6, 5, 4, 3] := rfl
  have step10 : afterEvent [[2], [1], [0, 3, 4, 5, 6, 7]] = [2, 1, 7, 6, 5, 4, 3, 0] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked0, checked1, checked2, checked3, checked7, checked8, checked9, checked10, checked11, checked12, checked13, out14, List.append_assoc]

def out25 : List Schedule := [] ++ (out15.map ([[3], [1, 4], [0, 2], [5], [6], [7]] :: ·) ++
  out16.map ([[3], [1], [4], [0], [2, 5, 6], [7]] :: ·) ++
  out17.map ([[3], [1, 4], [0, 2, 5, 6], [7]] :: ·) ++
  out18.map ([[3], [1, 4], [0], [2], [5], [6, 7]] :: ·) ++
  out19.map ([[3], [1], [4], [0, 2], [5], [6, 7]] :: ·) ++
  out20.map ([[3], [1, 4], [0, 2, 5], [6, 7]] :: ·) ++
  out21.map ([[3], [1, 4], [0, 2], [5, 6, 7]] :: ·) ++
  out22.map ([[3], [1, 4], [0], [2, 5, 6, 7]] :: ·) ++
  out23.map ([[3], [1], [4], [0, 2, 5, 6, 7]] :: ·) ++
  out24.map ([[3], [1, 4], [0, 2, 5, 6, 7]] :: ·) ++ [])

theorem checked25 : fastSearch 5 11 [3, 1, 4, 0, 2, 5, 6, 7] = out25 := by
  rewrite [fastSearch_step, next25]
  have terminal : [3, 1, 4, 0, 2, 5, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [1, 4], [0, 2], [5], [6], [7]] = [3, 4, 1, 2, 0, 5, 6, 7] := rfl
  have step1 : afterEvent [[3], [1], [4], [0], [2, 5, 6], [7]] = [3, 1, 4, 0, 6, 5, 2, 7] := rfl
  have step2 : afterEvent [[3], [1, 4], [0, 2, 5, 6], [7]] = [3, 4, 1, 6, 5, 2, 0, 7] := rfl
  have step3 : afterEvent [[3], [1, 4], [0], [2], [5], [6, 7]] = [3, 4, 1, 0, 2, 5, 7, 6] := rfl
  have step4 : afterEvent [[3], [1], [4], [0, 2], [5], [6, 7]] = [3, 1, 4, 2, 0, 5, 7, 6] := rfl
  have step5 : afterEvent [[3], [1, 4], [0, 2, 5], [6, 7]] = [3, 4, 1, 5, 2, 0, 7, 6] := rfl
  have step6 : afterEvent [[3], [1, 4], [0, 2], [5, 6, 7]] = [3, 4, 1, 2, 0, 7, 6, 5] := rfl
  have step7 : afterEvent [[3], [1, 4], [0], [2, 5, 6, 7]] = [3, 4, 1, 0, 7, 6, 5, 2] := rfl
  have step8 : afterEvent [[3], [1], [4], [0, 2, 5, 6, 7]] = [3, 1, 4, 7, 6, 5, 2, 0] := rfl
  have step9 : afterEvent [[3], [1, 4], [0, 2, 5, 6, 7]] = [3, 4, 1, 7, 6, 5, 2, 0] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked15, checked16, checked17, checked18, checked19, checked20, checked21, checked22, checked23, checked24, out25, List.append_assoc]

def out32 : List Schedule := [] ++ (out16.map ([[1, 3], [0, 4], [6], [5], [2], [7]] :: ·) ++
  out26.map ([[1, 3], [0], [4, 6], [5], [2], [7]] :: ·) ++
  out27.map ([[1], [3], [0, 4, 6], [5], [2], [7]] :: ·) ++
  out28.map ([[1, 3], [0], [4], [6], [5], [2, 7]] :: ·) ++
  out29.map ([[1], [3], [0, 4], [6], [5], [2, 7]] :: ·) ++
  out30.map ([[1], [3], [0], [4, 6], [5], [2, 7]] :: ·) ++
  out31.map ([[1, 3], [0, 4, 6], [5], [2, 7]] :: ·) ++ [])

theorem checked32 : fastSearch 5 11 [1, 3, 0, 4, 6, 5, 2, 7] = out32 := by
  rewrite [fastSearch_step, next32]
  have terminal : [1, 3, 0, 4, 6, 5, 2, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [0, 4], [6], [5], [2], [7]] = [3, 1, 4, 0, 6, 5, 2, 7] := rfl
  have step1 : afterEvent [[1, 3], [0], [4, 6], [5], [2], [7]] = [3, 1, 0, 6, 4, 5, 2, 7] := rfl
  have step2 : afterEvent [[1], [3], [0, 4, 6], [5], [2], [7]] = [1, 3, 6, 4, 0, 5, 2, 7] := rfl
  have step3 : afterEvent [[1, 3], [0], [4], [6], [5], [2, 7]] = [3, 1, 0, 4, 6, 5, 7, 2] := rfl
  have step4 : afterEvent [[1], [3], [0, 4], [6], [5], [2, 7]] = [1, 3, 4, 0, 6, 5, 7, 2] := rfl
  have step5 : afterEvent [[1], [3], [0], [4, 6], [5], [2, 7]] = [1, 3, 0, 6, 4, 5, 7, 2] := rfl
  have step6 : afterEvent [[1, 3], [0, 4, 6], [5], [2, 7]] = [3, 1, 6, 4, 0, 5, 7, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked16, checked26, checked27, checked28, checked29, checked30, checked31, out32, List.append_assoc]

def out47 : List Schedule := [] ++ (out40.map ([[1, 3, 4], [0], [7], [5], [2], [6]] :: ·) ++
  out41.map ([[1, 3], [4], [0, 7], [5], [2], [6]] :: ·) ++
  out42.map ([[1], [3, 4], [0, 7], [5], [2], [6]] :: ·) ++
  out43.map ([[1, 3], [4], [0], [7], [5], [2, 6]] :: ·) ++
  out44.map ([[1], [3, 4], [0], [7], [5], [2, 6]] :: ·) ++
  out45.map ([[1], [3], [4], [0, 7], [5], [2, 6]] :: ·) ++
  out46.map ([[1, 3, 4], [0, 7], [5], [2, 6]] :: ·) ++ [])

theorem checked47 : fastSearch 5 10 [1, 3, 4, 0, 7, 5, 2, 6] = out47 := by
  rewrite [fastSearch_step, next47]
  have terminal : [1, 3, 4, 0, 7, 5, 2, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3, 4], [0], [7], [5], [2], [6]] = [4, 3, 1, 0, 7, 5, 2, 6] := rfl
  have step1 : afterEvent [[1, 3], [4], [0, 7], [5], [2], [6]] = [3, 1, 4, 7, 0, 5, 2, 6] := rfl
  have step2 : afterEvent [[1], [3, 4], [0, 7], [5], [2], [6]] = [1, 4, 3, 7, 0, 5, 2, 6] := rfl
  have step3 : afterEvent [[1, 3], [4], [0], [7], [5], [2, 6]] = [3, 1, 4, 0, 7, 5, 6, 2] := rfl
  have step4 : afterEvent [[1], [3, 4], [0], [7], [5], [2, 6]] = [1, 4, 3, 0, 7, 5, 6, 2] := rfl
  have step5 : afterEvent [[1], [3], [4], [0, 7], [5], [2, 6]] = [1, 3, 4, 7, 0, 5, 6, 2] := rfl
  have step6 : afterEvent [[1, 3, 4], [0, 7], [5], [2, 6]] = [4, 3, 1, 7, 0, 5, 6, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked40, checked41, checked42, checked43, checked44, checked45, checked46, out47, List.append_assoc]

def out52 : List Schedule := [] ++ (out35.map ([[1, 3, 4], [0], [2], [5], [7], [6]] :: ·) ++
  out19.map ([[1, 3], [4], [0, 2], [5], [7], [6]] :: ·) ++
  out36.map ([[1], [3, 4], [0, 2], [5], [7], [6]] :: ·) ++
  out37.map ([[1, 3, 4], [0], [2, 5], [7], [6]] :: ·) ++
  out38.map ([[1, 3, 4], [0, 2, 5], [7], [6]] :: ·) ++
  out39.map ([[1, 3, 4], [0], [2], [5, 7], [6]] :: ·) ++
  out47.map ([[1], [3], [4], [0], [2, 5, 7], [6]] :: ·) ++
  out48.map ([[1, 3, 4], [0], [2, 5, 7], [6]] :: ·) ++
  out49.map ([[1, 3], [4], [0, 2, 5, 7], [6]] :: ·) ++
  out50.map ([[1], [3, 4], [0, 2, 5, 7], [6]] :: ·) ++
  out51.map ([[1, 3, 4], [0, 2, 5, 7], [6]] :: ·) ++ [])

theorem checked52 : fastSearch 5 11 [1, 3, 4, 0, 2, 5, 7, 6] = out52 := by
  rewrite [fastSearch_step, next52]
  have terminal : [1, 3, 4, 0, 2, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3, 4], [0], [2], [5], [7], [6]] = [4, 3, 1, 0, 2, 5, 7, 6] := rfl
  have step1 : afterEvent [[1, 3], [4], [0, 2], [5], [7], [6]] = [3, 1, 4, 2, 0, 5, 7, 6] := rfl
  have step2 : afterEvent [[1], [3, 4], [0, 2], [5], [7], [6]] = [1, 4, 3, 2, 0, 5, 7, 6] := rfl
  have step3 : afterEvent [[1, 3, 4], [0], [2, 5], [7], [6]] = [4, 3, 1, 0, 5, 2, 7, 6] := rfl
  have step4 : afterEvent [[1, 3, 4], [0, 2, 5], [7], [6]] = [4, 3, 1, 5, 2, 0, 7, 6] := rfl
  have step5 : afterEvent [[1, 3, 4], [0], [2], [5, 7], [6]] = [4, 3, 1, 0, 2, 7, 5, 6] := rfl
  have step6 : afterEvent [[1], [3], [4], [0], [2, 5, 7], [6]] = [1, 3, 4, 0, 7, 5, 2, 6] := rfl
  have step7 : afterEvent [[1, 3, 4], [0], [2, 5, 7], [6]] = [4, 3, 1, 0, 7, 5, 2, 6] := rfl
  have step8 : afterEvent [[1, 3], [4], [0, 2, 5, 7], [6]] = [3, 1, 4, 7, 5, 2, 0, 6] := rfl
  have step9 : afterEvent [[1], [3, 4], [0, 2, 5, 7], [6]] = [1, 4, 3, 7, 5, 2, 0, 6] := rfl
  have step10 : afterEvent [[1, 3, 4], [0, 2, 5, 7], [6]] = [4, 3, 1, 7, 5, 2, 0, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked35, checked19, checked36, checked37, checked38, checked39, checked47, checked48, checked49, checked50, checked51, out52, List.append_assoc]

def out58 : List Schedule := [] ++ (out25.map ([[1, 3], [0, 4], [2], [5], [6], [7]] :: ·) ++
  out32.map ([[1], [3], [0], [4], [2, 5, 6], [7]] :: ·) ++
  out33.map ([[1, 3], [0, 4], [2, 5, 6], [7]] :: ·) ++
  out34.map ([[1, 3], [0], [4], [2], [5], [6, 7]] :: ·) ++
  out52.map ([[1], [3], [0, 4], [2], [5], [6, 7]] :: ·) ++
  out53.map ([[1, 3], [0, 4], [2, 5], [6, 7]] :: ·) ++
  out54.map ([[1, 3], [0, 4], [2], [5, 6, 7]] :: ·) ++
  out55.map ([[1, 3], [0], [4], [2, 5, 6, 7]] :: ·) ++
  out56.map ([[1], [3], [0, 4], [2, 5, 6, 7]] :: ·) ++
  out57.map ([[1, 3], [0, 4], [2, 5, 6, 7]] :: ·) ++ [])

theorem checked58 : fastSearch 5 12 [1, 3, 0, 4, 2, 5, 6, 7] = out58 := by
  rewrite [fastSearch_step, next58]
  have terminal : [1, 3, 0, 4, 2, 5, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [0, 4], [2], [5], [6], [7]] = [3, 1, 4, 0, 2, 5, 6, 7] := rfl
  have step1 : afterEvent [[1], [3], [0], [4], [2, 5, 6], [7]] = [1, 3, 0, 4, 6, 5, 2, 7] := rfl
  have step2 : afterEvent [[1, 3], [0, 4], [2, 5, 6], [7]] = [3, 1, 4, 0, 6, 5, 2, 7] := rfl
  have step3 : afterEvent [[1, 3], [0], [4], [2], [5], [6, 7]] = [3, 1, 0, 4, 2, 5, 7, 6] := rfl
  have step4 : afterEvent [[1], [3], [0, 4], [2], [5], [6, 7]] = [1, 3, 4, 0, 2, 5, 7, 6] := rfl
  have step5 : afterEvent [[1, 3], [0, 4], [2, 5], [6, 7]] = [3, 1, 4, 0, 5, 2, 7, 6] := rfl
  have step6 : afterEvent [[1, 3], [0, 4], [2], [5, 6, 7]] = [3, 1, 4, 0, 2, 7, 6, 5] := rfl
  have step7 : afterEvent [[1, 3], [0], [4], [2, 5, 6, 7]] = [3, 1, 0, 4, 7, 6, 5, 2] := rfl
  have step8 : afterEvent [[1], [3], [0, 4], [2, 5, 6, 7]] = [1, 3, 4, 0, 7, 6, 5, 2] := rfl
  have step9 : afterEvent [[1, 3], [0, 4], [2, 5, 6, 7]] = [3, 1, 4, 0, 7, 6, 5, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked25, checked32, checked33, checked34, checked52, checked53, checked54, checked55, checked56, checked57, out58, List.append_assoc]

def out62 : List Schedule := [] ++ (out59.map ([[1], [0, 3], [2, 6], [5], [4], [7]] :: ·) ++
  out60.map ([[1], [0, 3], [2], [6], [5], [4, 7]] :: ·) ++
  out61.map ([[1], [0], [3], [2, 6], [5], [4, 7]] :: ·) ++ [])

theorem checked62 : fastSearch 5 12 [1, 0, 3, 2, 6, 5, 4, 7] = out62 := by
  rewrite [fastSearch_step, next62]
  have terminal : [1, 0, 3, 2, 6, 5, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 3], [2, 6], [5], [4], [7]] = [1, 3, 0, 6, 2, 5, 4, 7] := rfl
  have step1 : afterEvent [[1], [0, 3], [2], [6], [5], [4, 7]] = [1, 3, 0, 2, 6, 5, 7, 4] := rfl
  have step2 : afterEvent [[1], [0], [3], [2, 6], [5], [4, 7]] = [1, 0, 3, 6, 2, 5, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked59, checked60, checked61, out62, List.append_assoc]

def out73 : List Schedule := [] ++ (out64.map ([[1, 3], [0, 2], [4], [5], [7], [6]] :: ·) ++
  out34.map ([[1, 3], [0], [2, 4], [5], [7], [6]] :: ·) ++
  out65.map ([[1], [3], [0, 2, 4], [5], [7], [6]] :: ·) ++
  out66.map ([[1, 3], [0, 2, 4, 5], [7], [6]] :: ·) ++
  out67.map ([[1], [3], [0, 2, 4], [5, 7], [6]] :: ·) ++
  out68.map ([[1], [3], [0], [2], [4, 5, 7], [6]] :: ·) ++
  out69.map ([[1, 3], [0, 2], [4, 5, 7], [6]] :: ·) ++
  out70.map ([[1, 3], [0], [2, 4, 5, 7], [6]] :: ·) ++
  out71.map ([[1], [3], [0, 2, 4, 5, 7], [6]] :: ·) ++
  out72.map ([[1, 3], [0, 2, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked73 : fastSearch 5 12 [1, 3, 0, 2, 4, 5, 7, 6] = out73 := by
  rewrite [fastSearch_step, next73]
  have terminal : [1, 3, 0, 2, 4, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [0, 2], [4], [5], [7], [6]] = [3, 1, 2, 0, 4, 5, 7, 6] := rfl
  have step1 : afterEvent [[1, 3], [0], [2, 4], [5], [7], [6]] = [3, 1, 0, 4, 2, 5, 7, 6] := rfl
  have step2 : afterEvent [[1], [3], [0, 2, 4], [5], [7], [6]] = [1, 3, 4, 2, 0, 5, 7, 6] := rfl
  have step3 : afterEvent [[1, 3], [0, 2, 4, 5], [7], [6]] = [3, 1, 5, 4, 2, 0, 7, 6] := rfl
  have step4 : afterEvent [[1], [3], [0, 2, 4], [5, 7], [6]] = [1, 3, 4, 2, 0, 7, 5, 6] := rfl
  have step5 : afterEvent [[1], [3], [0], [2], [4, 5, 7], [6]] = [1, 3, 0, 2, 7, 5, 4, 6] := rfl
  have step6 : afterEvent [[1, 3], [0, 2], [4, 5, 7], [6]] = [3, 1, 2, 0, 7, 5, 4, 6] := rfl
  have step7 : afterEvent [[1, 3], [0], [2, 4, 5, 7], [6]] = [3, 1, 0, 7, 5, 4, 2, 6] := rfl
  have step8 : afterEvent [[1], [3], [0, 2, 4, 5, 7], [6]] = [1, 3, 7, 5, 4, 2, 0, 6] := rfl
  have step9 : afterEvent [[1, 3], [0, 2, 4, 5, 7], [6]] = [3, 1, 7, 5, 4, 2, 0, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked64, checked34, checked65, checked66, checked67, checked68, checked69, checked70, checked71, checked72, out73, List.append_assoc]

def out83 : List Schedule := [] ++ (out77.map ([[1], [0, 3, 4], [7], [5], [2], [6]] :: ·) ++
  out78.map ([[1], [0, 3], [4, 7], [5], [2], [6]] :: ·) ++
  out79.map ([[1], [0], [3, 4, 7], [5], [2], [6]] :: ·) ++
  out80.map ([[1], [0, 3], [4], [7], [5], [2, 6]] :: ·) ++
  out81.map ([[1], [0], [3, 4], [7], [5], [2, 6]] :: ·) ++
  out82.map ([[1], [0], [3], [4, 7], [5], [2, 6]] :: ·) ++ [])

theorem checked83 : fastSearch 5 11 [1, 0, 3, 4, 7, 5, 2, 6] = out83 := by
  rewrite [fastSearch_step, next83]
  have terminal : [1, 0, 3, 4, 7, 5, 2, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 3, 4], [7], [5], [2], [6]] = [1, 4, 3, 0, 7, 5, 2, 6] := rfl
  have step1 : afterEvent [[1], [0, 3], [4, 7], [5], [2], [6]] = [1, 3, 0, 7, 4, 5, 2, 6] := rfl
  have step2 : afterEvent [[1], [0], [3, 4, 7], [5], [2], [6]] = [1, 0, 7, 4, 3, 5, 2, 6] := rfl
  have step3 : afterEvent [[1], [0, 3], [4], [7], [5], [2, 6]] = [1, 3, 0, 4, 7, 5, 6, 2] := rfl
  have step4 : afterEvent [[1], [0], [3, 4], [7], [5], [2, 6]] = [1, 0, 4, 3, 7, 5, 6, 2] := rfl
  have step5 : afterEvent [[1], [0], [3], [4, 7], [5], [2, 6]] = [1, 0, 3, 7, 4, 5, 6, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5]
  simp only [checked77, checked78, checked79, checked80, checked81, checked82, out83, List.append_assoc]

def out85 : List Schedule := [] ++ (out74.map ([[1], [0, 3, 4], [2], [5], [7], [6]] :: ·) ++
  out75.map ([[1], [0, 3, 4], [2, 5], [7], [6]] :: ·) ++
  out76.map ([[1], [0, 3, 4], [2], [5, 7], [6]] :: ·) ++
  out83.map ([[1], [0], [3], [4], [2, 5, 7], [6]] :: ·) ++
  out84.map ([[1], [0, 3, 4], [2, 5, 7], [6]] :: ·) ++ [])

theorem checked85 : fastSearch 5 12 [1, 0, 3, 4, 2, 5, 7, 6] = out85 := by
  rewrite [fastSearch_step, next85]
  have terminal : [1, 0, 3, 4, 2, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 3, 4], [2], [5], [7], [6]] = [1, 4, 3, 0, 2, 5, 7, 6] := rfl
  have step1 : afterEvent [[1], [0, 3, 4], [2, 5], [7], [6]] = [1, 4, 3, 0, 5, 2, 7, 6] := rfl
  have step2 : afterEvent [[1], [0, 3, 4], [2], [5, 7], [6]] = [1, 4, 3, 0, 2, 7, 5, 6] := rfl
  have step3 : afterEvent [[1], [0], [3], [4], [2, 5, 7], [6]] = [1, 0, 3, 4, 7, 5, 2, 6] := rfl
  have step4 : afterEvent [[1], [0, 3, 4], [2, 5, 7], [6]] = [1, 4, 3, 0, 7, 5, 2, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4]
  simp only [checked74, checked75, checked76, checked83, checked84, out85, List.append_assoc]

def out95 : List Schedule := [] ++ (out88.map ([[1, 3, 4], [0], [7], [2], [6], [5]] :: ·) ++
  out89.map ([[1, 3], [4], [0, 7], [2], [6], [5]] :: ·) ++
  out90.map ([[1], [3, 4], [0, 7], [2], [6], [5]] :: ·) ++
  out91.map ([[1, 3], [4], [0], [7], [2, 6], [5]] :: ·) ++
  out92.map ([[1], [3, 4], [0], [7], [2, 6], [5]] :: ·) ++
  out93.map ([[1], [3], [4], [0, 7], [2, 6], [5]] :: ·) ++
  out94.map ([[1, 3, 4], [0, 7], [2, 6], [5]] :: ·) ++ [])

theorem checked95 : fastSearch 5 11 [1, 3, 4, 0, 7, 2, 6, 5] = out95 := by
  rewrite [fastSearch_step, next95]
  have terminal : [1, 3, 4, 0, 7, 2, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3, 4], [0], [7], [2], [6], [5]] = [4, 3, 1, 0, 7, 2, 6, 5] := rfl
  have step1 : afterEvent [[1, 3], [4], [0, 7], [2], [6], [5]] = [3, 1, 4, 7, 0, 2, 6, 5] := rfl
  have step2 : afterEvent [[1], [3, 4], [0, 7], [2], [6], [5]] = [1, 4, 3, 7, 0, 2, 6, 5] := rfl
  have step3 : afterEvent [[1, 3], [4], [0], [7], [2, 6], [5]] = [3, 1, 4, 0, 7, 6, 2, 5] := rfl
  have step4 : afterEvent [[1], [3, 4], [0], [7], [2, 6], [5]] = [1, 4, 3, 0, 7, 6, 2, 5] := rfl
  have step5 : afterEvent [[1], [3], [4], [0, 7], [2, 6], [5]] = [1, 3, 4, 7, 0, 6, 2, 5] := rfl
  have step6 : afterEvent [[1, 3, 4], [0, 7], [2, 6], [5]] = [4, 3, 1, 7, 0, 6, 2, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked88, checked89, checked90, checked91, checked92, checked93, checked94, out95, List.append_assoc]

def out96 : List Schedule := [] ++ (out54.map ([[1, 3], [0, 4], [2], [7], [6], [5]] :: ·) ++
  out87.map ([[1, 3], [0], [4], [2, 7], [6], [5]] :: ·) ++
  out95.map ([[1], [3], [0, 4], [2, 7], [6], [5]] :: ·) ++ [])

theorem checked96 : fastSearch 5 12 [1, 3, 0, 4, 2, 7, 6, 5] = out96 := by
  rewrite [fastSearch_step, next96]
  have terminal : [1, 3, 0, 4, 2, 7, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [0, 4], [2], [7], [6], [5]] = [3, 1, 4, 0, 2, 7, 6, 5] := rfl
  have step1 : afterEvent [[1, 3], [0], [4], [2, 7], [6], [5]] = [3, 1, 0, 4, 7, 2, 6, 5] := rfl
  have step2 : afterEvent [[1], [3], [0, 4], [2, 7], [6], [5]] = [1, 3, 4, 0, 7, 2, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked54, checked87, checked95, out96, List.append_assoc]

def out100 : List Schedule := [] ++ (out58.map ([[1], [0, 3], [2, 4], [5], [6], [7]] :: ·) ++
  out62.map ([[1], [0], [3], [2], [4, 5, 6], [7]] :: ·) ++
  out63.map ([[1], [0, 3], [2, 4, 5, 6], [7]] :: ·) ++
  out73.map ([[1], [0, 3], [2], [4], [5], [6, 7]] :: ·) ++
  out85.map ([[1], [0], [3], [2, 4], [5], [6, 7]] :: ·) ++
  out86.map ([[1], [0, 3], [2, 4, 5], [6, 7]] :: ·) ++
  out96.map ([[1], [0, 3], [2, 4], [5, 6, 7]] :: ·) ++
  out97.map ([[1], [0, 3], [2], [4, 5, 6, 7]] :: ·) ++
  out98.map ([[1], [0], [3], [2, 4, 5, 6, 7]] :: ·) ++
  out99.map ([[1], [0, 3], [2, 4, 5, 6, 7]] :: ·) ++ [])

theorem checked100 : fastSearch 5 13 [1, 0, 3, 2, 4, 5, 6, 7] = out100 := by
  rewrite [fastSearch_step, next100]
  have terminal : [1, 0, 3, 2, 4, 5, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 3], [2, 4], [5], [6], [7]] = [1, 3, 0, 4, 2, 5, 6, 7] := rfl
  have step1 : afterEvent [[1], [0], [3], [2], [4, 5, 6], [7]] = [1, 0, 3, 2, 6, 5, 4, 7] := rfl
  have step2 : afterEvent [[1], [0, 3], [2, 4, 5, 6], [7]] = [1, 3, 0, 6, 5, 4, 2, 7] := rfl
  have step3 : afterEvent [[1], [0, 3], [2], [4], [5], [6, 7]] = [1, 3, 0, 2, 4, 5, 7, 6] := rfl
  have step4 : afterEvent [[1], [0], [3], [2, 4], [5], [6, 7]] = [1, 0, 3, 4, 2, 5, 7, 6] := rfl
  have step5 : afterEvent [[1], [0, 3], [2, 4, 5], [6, 7]] = [1, 3, 0, 5, 4, 2, 7, 6] := rfl
  have step6 : afterEvent [[1], [0, 3], [2, 4], [5, 6, 7]] = [1, 3, 0, 4, 2, 7, 6, 5] := rfl
  have step7 : afterEvent [[1], [0, 3], [2], [4, 5, 6, 7]] = [1, 3, 0, 2, 7, 6, 5, 4] := rfl
  have step8 : afterEvent [[1], [0], [3], [2, 4, 5, 6, 7]] = [1, 0, 3, 7, 6, 5, 4, 2] := rfl
  have step9 : afterEvent [[1], [0, 3], [2, 4, 5, 6, 7]] = [1, 3, 0, 7, 6, 5, 4, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked58, checked62, checked63, checked73, checked85, checked86, checked96, checked97, checked98, checked99, out100, List.append_assoc]

def out112 : List Schedule := [] ++ (out101.map ([[3], [0, 2, 4], [1], [5], [6], [7]] :: ·) ++
  out102.map ([[3], [0, 2, 4], [1, 5], [6], [7]] :: ·) ++
  out103.map ([[3], [0, 2, 4], [1], [5, 6], [7]] :: ·) ++
  out104.map ([[3], [0], [2], [4], [1, 5, 6], [7]] :: ·) ++
  out105.map ([[3], [0, 2, 4], [1, 5, 6], [7]] :: ·) ++
  out106.map ([[3], [0, 2], [4], [1], [5], [6, 7]] :: ·) ++
  out107.map ([[3], [0], [2, 4], [1], [5], [6, 7]] :: ·) ++
  out108.map ([[3], [0, 2, 4], [1], [5, 6, 7]] :: ·) ++
  out109.map ([[3], [0, 2], [4], [1, 5, 6, 7]] :: ·) ++
  out110.map ([[3], [0], [2, 4], [1, 5, 6, 7]] :: ·) ++
  out111.map ([[3], [0, 2, 4], [1, 5, 6, 7]] :: ·) ++ [])

theorem checked112 : fastSearch 5 12 [3, 0, 2, 4, 1, 5, 6, 7] = out112 := by
  rewrite [fastSearch_step, next112]
  have terminal : [3, 0, 2, 4, 1, 5, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [0, 2, 4], [1], [5], [6], [7]] = [3, 4, 2, 0, 1, 5, 6, 7] := rfl
  have step1 : afterEvent [[3], [0, 2, 4], [1, 5], [6], [7]] = [3, 4, 2, 0, 5, 1, 6, 7] := rfl
  have step2 : afterEvent [[3], [0, 2, 4], [1], [5, 6], [7]] = [3, 4, 2, 0, 1, 6, 5, 7] := rfl
  have step3 : afterEvent [[3], [0], [2], [4], [1, 5, 6], [7]] = [3, 0, 2, 4, 6, 5, 1, 7] := rfl
  have step4 : afterEvent [[3], [0, 2, 4], [1, 5, 6], [7]] = [3, 4, 2, 0, 6, 5, 1, 7] := rfl
  have step5 : afterEvent [[3], [0, 2], [4], [1], [5], [6, 7]] = [3, 2, 0, 4, 1, 5, 7, 6] := rfl
  have step6 : afterEvent [[3], [0], [2, 4], [1], [5], [6, 7]] = [3, 0, 4, 2, 1, 5, 7, 6] := rfl
  have step7 : afterEvent [[3], [0, 2, 4], [1], [5, 6, 7]] = [3, 4, 2, 0, 1, 7, 6, 5] := rfl
  have step8 : afterEvent [[3], [0, 2], [4], [1, 5, 6, 7]] = [3, 2, 0, 4, 7, 6, 5, 1] := rfl
  have step9 : afterEvent [[3], [0], [2, 4], [1, 5, 6, 7]] = [3, 0, 4, 2, 7, 6, 5, 1] := rfl
  have step10 : afterEvent [[3], [0, 2, 4], [1, 5, 6, 7]] = [3, 4, 2, 0, 7, 6, 5, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked101, checked102, checked103, checked104, checked105, checked106, checked107, checked108, checked109, checked110, checked111, out112, List.append_assoc]

def out123 : List Schedule := [] ++ (out116.map ([[0, 3], [2, 4], [7], [5], [1], [6]] :: ·) ++
  out117.map ([[0, 3], [2], [4, 7], [5], [1], [6]] :: ·) ++
  out118.map ([[0], [3], [2, 4, 7], [5], [1], [6]] :: ·) ++
  out119.map ([[0, 3], [2], [4], [7], [5], [1, 6]] :: ·) ++
  out120.map ([[0], [3], [2, 4], [7], [5], [1, 6]] :: ·) ++
  out121.map ([[0], [3], [2], [4, 7], [5], [1, 6]] :: ·) ++
  out122.map ([[0, 3], [2, 4, 7], [5], [1, 6]] :: ·) ++ [])

theorem checked123 : fastSearch 5 11 [0, 3, 2, 4, 7, 5, 1, 6] = out123 := by
  rewrite [fastSearch_step, next123]
  have terminal : [0, 3, 2, 4, 7, 5, 1, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [2, 4], [7], [5], [1], [6]] = [3, 0, 4, 2, 7, 5, 1, 6] := rfl
  have step1 : afterEvent [[0, 3], [2], [4, 7], [5], [1], [6]] = [3, 0, 2, 7, 4, 5, 1, 6] := rfl
  have step2 : afterEvent [[0], [3], [2, 4, 7], [5], [1], [6]] = [0, 3, 7, 4, 2, 5, 1, 6] := rfl
  have step3 : afterEvent [[0, 3], [2], [4], [7], [5], [1, 6]] = [3, 0, 2, 4, 7, 5, 6, 1] := rfl
  have step4 : afterEvent [[0], [3], [2, 4], [7], [5], [1, 6]] = [0, 3, 4, 2, 7, 5, 6, 1] := rfl
  have step5 : afterEvent [[0], [3], [2], [4, 7], [5], [1, 6]] = [0, 3, 2, 7, 4, 5, 6, 1] := rfl
  have step6 : afterEvent [[0, 3], [2, 4, 7], [5], [1, 6]] = [3, 0, 7, 4, 2, 5, 6, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked116, checked117, checked118, checked119, checked120, checked121, checked122, out123, List.append_assoc]

def out125 : List Schedule := [] ++ (out107.map ([[0, 3], [2, 4], [1], [5], [7], [6]] :: ·) ++
  out123.map ([[0], [3], [2], [4], [1, 5, 7], [6]] :: ·) ++
  out124.map ([[0, 3], [2, 4], [1, 5, 7], [6]] :: ·) ++ [])

theorem checked125 : fastSearch 5 12 [0, 3, 2, 4, 1, 5, 7, 6] = out125 := by
  rewrite [fastSearch_step, next125]
  have terminal : [0, 3, 2, 4, 1, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [2, 4], [1], [5], [7], [6]] = [3, 0, 4, 2, 1, 5, 7, 6] := rfl
  have step1 : afterEvent [[0], [3], [2], [4], [1, 5, 7], [6]] = [0, 3, 2, 4, 7, 5, 1, 6] := rfl
  have step2 : afterEvent [[0, 3], [2, 4], [1, 5, 7], [6]] = [3, 0, 4, 2, 7, 5, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked107, checked123, checked124, out125, List.append_assoc]

def out129 : List Schedule := [] ++ (out108.map ([[3], [0, 2, 4], [1], [7], [6], [5]] :: ·) ++
  out127.map ([[3], [0, 2], [4], [1, 7], [6], [5]] :: ·) ++
  out128.map ([[3], [0], [2, 4], [1, 7], [6], [5]] :: ·) ++ [])

theorem checked129 : fastSearch 5 12 [3, 0, 2, 4, 1, 7, 6, 5] = out129 := by
  rewrite [fastSearch_step, next129]
  have terminal : [3, 0, 2, 4, 1, 7, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [0, 2, 4], [1], [7], [6], [5]] = [3, 4, 2, 0, 1, 7, 6, 5] := rfl
  have step1 : afterEvent [[3], [0, 2], [4], [1, 7], [6], [5]] = [3, 2, 0, 4, 7, 1, 6, 5] := rfl
  have step2 : afterEvent [[3], [0], [2, 4], [1, 7], [6], [5]] = [3, 0, 4, 2, 7, 1, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked108, checked127, checked128, out129, List.append_assoc]

def out133 : List Schedule := [] ++ (out112.map ([[0, 3], [2], [1, 4], [5], [6], [7]] :: ·) ++
  out113.map ([[0], [3], [2], [1], [4, 5, 6], [7]] :: ·) ++
  out114.map ([[0, 3], [2], [1, 4, 5, 6], [7]] :: ·) ++
  out115.map ([[0, 3], [2], [1], [4], [5], [6, 7]] :: ·) ++
  out125.map ([[0], [3], [2], [1, 4], [5], [6, 7]] :: ·) ++
  out126.map ([[0, 3], [2], [1, 4, 5], [6, 7]] :: ·) ++
  out129.map ([[0, 3], [2], [1, 4], [5, 6, 7]] :: ·) ++
  out130.map ([[0, 3], [2], [1], [4, 5, 6, 7]] :: ·) ++
  out131.map ([[0], [3], [2], [1, 4, 5, 6, 7]] :: ·) ++
  out132.map ([[0, 3], [2], [1, 4, 5, 6, 7]] :: ·) ++ [])

theorem checked133 : fastSearch 5 13 [0, 3, 2, 1, 4, 5, 6, 7] = out133 := by
  rewrite [fastSearch_step, next133]
  have terminal : [0, 3, 2, 1, 4, 5, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [2], [1, 4], [5], [6], [7]] = [3, 0, 2, 4, 1, 5, 6, 7] := rfl
  have step1 : afterEvent [[0], [3], [2], [1], [4, 5, 6], [7]] = [0, 3, 2, 1, 6, 5, 4, 7] := rfl
  have step2 : afterEvent [[0, 3], [2], [1, 4, 5, 6], [7]] = [3, 0, 2, 6, 5, 4, 1, 7] := rfl
  have step3 : afterEvent [[0, 3], [2], [1], [4], [5], [6, 7]] = [3, 0, 2, 1, 4, 5, 7, 6] := rfl
  have step4 : afterEvent [[0], [3], [2], [1, 4], [5], [6, 7]] = [0, 3, 2, 4, 1, 5, 7, 6] := rfl
  have step5 : afterEvent [[0, 3], [2], [1, 4, 5], [6, 7]] = [3, 0, 2, 5, 4, 1, 7, 6] := rfl
  have step6 : afterEvent [[0, 3], [2], [1, 4], [5, 6, 7]] = [3, 0, 2, 4, 1, 7, 6, 5] := rfl
  have step7 : afterEvent [[0, 3], [2], [1], [4, 5, 6, 7]] = [3, 0, 2, 1, 7, 6, 5, 4] := rfl
  have step8 : afterEvent [[0], [3], [2], [1, 4, 5, 6, 7]] = [0, 3, 2, 7, 6, 5, 4, 1] := rfl
  have step9 : afterEvent [[0, 3], [2], [1, 4, 5, 6, 7]] = [3, 0, 2, 7, 6, 5, 4, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked112, checked113, checked114, checked115, checked125, checked126, checked129, checked130, checked131, checked132, out133, List.append_assoc]

def out144 : List Schedule := [] ++ (out134.map ([[1, 4], [2], [0, 3], [5], [6], [7]] :: ·) ++
  out135.map ([[1], [4], [2], [0], [3, 5, 6], [7]] :: ·) ++
  out136.map ([[1, 4], [2], [0, 3, 5, 6], [7]] :: ·) ++
  out137.map ([[1, 4], [2], [0], [3], [5], [6, 7]] :: ·) ++
  out138.map ([[1], [4], [2], [0, 3], [5], [6, 7]] :: ·) ++
  out139.map ([[1, 4], [2], [0, 3, 5], [6, 7]] :: ·) ++
  out140.map ([[1, 4], [2], [0, 3], [5, 6, 7]] :: ·) ++
  out141.map ([[1, 4], [2], [0], [3, 5, 6, 7]] :: ·) ++
  out142.map ([[1], [4], [2], [0, 3, 5, 6, 7]] :: ·) ++
  out143.map ([[1, 4], [2], [0, 3, 5, 6, 7]] :: ·) ++ [])

theorem checked144 : fastSearch 5 12 [1, 4, 2, 0, 3, 5, 6, 7] = out144 := by
  rewrite [fastSearch_step, next144]
  have terminal : [1, 4, 2, 0, 3, 5, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 4], [2], [0, 3], [5], [6], [7]] = [4, 1, 2, 3, 0, 5, 6, 7] := rfl
  have step1 : afterEvent [[1], [4], [2], [0], [3, 5, 6], [7]] = [1, 4, 2, 0, 6, 5, 3, 7] := rfl
  have step2 : afterEvent [[1, 4], [2], [0, 3, 5, 6], [7]] = [4, 1, 2, 6, 5, 3, 0, 7] := rfl
  have step3 : afterEvent [[1, 4], [2], [0], [3], [5], [6, 7]] = [4, 1, 2, 0, 3, 5, 7, 6] := rfl
  have step4 : afterEvent [[1], [4], [2], [0, 3], [5], [6, 7]] = [1, 4, 2, 3, 0, 5, 7, 6] := rfl
  have step5 : afterEvent [[1, 4], [2], [0, 3, 5], [6, 7]] = [4, 1, 2, 5, 3, 0, 7, 6] := rfl
  have step6 : afterEvent [[1, 4], [2], [0, 3], [5, 6, 7]] = [4, 1, 2, 3, 0, 7, 6, 5] := rfl
  have step7 : afterEvent [[1, 4], [2], [0], [3, 5, 6, 7]] = [4, 1, 2, 0, 7, 6, 5, 3] := rfl
  have step8 : afterEvent [[1], [4], [2], [0, 3, 5, 6, 7]] = [1, 4, 2, 7, 6, 5, 3, 0] := rfl
  have step9 : afterEvent [[1, 4], [2], [0, 3, 5, 6, 7]] = [4, 1, 2, 7, 6, 5, 3, 0] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked134, checked135, checked136, checked137, checked138, checked139, checked140, checked141, checked142, checked143, out144, List.append_assoc]

def out149 : List Schedule := [] ++ (out145.map ([[1, 4], [2], [0], [5], [3, 6], [7]] :: ·) ++
  out146.map ([[1, 4], [2], [0], [5], [3], [6, 7]] :: ·) ++
  out147.map ([[1], [4], [2], [0], [5], [3, 6, 7]] :: ·) ++
  out148.map ([[1], [4], [2], [0, 5], [3, 6, 7]] :: ·) ++ [])

theorem checked149 : fastSearch 5 12 [1, 4, 2, 0, 5, 3, 6, 7] = out149 := by
  rewrite [fastSearch_step, next149]
  have terminal : [1, 4, 2, 0, 5, 3, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 4], [2], [0], [5], [3, 6], [7]] = [4, 1, 2, 0, 5, 6, 3, 7] := rfl
  have step1 : afterEvent [[1, 4], [2], [0], [5], [3], [6, 7]] = [4, 1, 2, 0, 5, 3, 7, 6] := rfl
  have step2 : afterEvent [[1], [4], [2], [0], [5], [3, 6, 7]] = [1, 4, 2, 0, 5, 7, 6, 3] := rfl
  have step3 : afterEvent [[1], [4], [2], [0, 5], [3, 6, 7]] = [1, 4, 2, 5, 0, 7, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked145, checked146, checked147, checked148, out149, List.append_assoc]

def out154 : List Schedule := [] ++ (out150.map ([[1, 4], [2], [0, 3], [6], [5], [7]] :: ·) ++
  out151.map ([[1, 4], [2], [0], [3, 6], [5], [7]] :: ·) ++
  out152.map ([[1], [4], [2], [0, 3, 6], [5], [7]] :: ·) ++
  out153.map ([[1], [4], [2], [0, 3, 6], [5, 7]] :: ·) ++ [])

theorem checked154 : fastSearch 5 12 [1, 4, 2, 0, 3, 6, 5, 7] = out154 := by
  rewrite [fastSearch_step, next154]
  have terminal : [1, 4, 2, 0, 3, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 4], [2], [0, 3], [6], [5], [7]] = [4, 1, 2, 3, 0, 6, 5, 7] := rfl
  have step1 : afterEvent [[1, 4], [2], [0], [3, 6], [5], [7]] = [4, 1, 2, 0, 6, 3, 5, 7] := rfl
  have step2 : afterEvent [[1], [4], [2], [0, 3, 6], [5], [7]] = [1, 4, 2, 6, 3, 0, 5, 7] := rfl
  have step3 : afterEvent [[1], [4], [2], [0, 3, 6], [5, 7]] = [1, 4, 2, 6, 3, 0, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked150, checked151, checked152, checked153, out154, List.append_assoc]

def out160 : List Schedule := [] ++ (out135.map ([[1], [0, 2, 4], [6], [5], [3], [7]] :: ·) ++
  out155.map ([[1], [0, 2], [4, 6], [5], [3], [7]] :: ·) ++
  out156.map ([[1], [0], [2, 4, 6], [5], [3], [7]] :: ·) ++
  out157.map ([[1], [0, 2], [4], [6], [5], [3, 7]] :: ·) ++
  out158.map ([[1], [0], [2, 4], [6], [5], [3, 7]] :: ·) ++
  out159.map ([[1], [0], [2], [4, 6], [5], [3, 7]] :: ·) ++ [])

theorem checked160 : fastSearch 5 12 [1, 0, 2, 4, 6, 5, 3, 7] = out160 := by
  rewrite [fastSearch_step, next160]
  have terminal : [1, 0, 2, 4, 6, 5, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 4], [6], [5], [3], [7]] = [1, 4, 2, 0, 6, 5, 3, 7] := rfl
  have step1 : afterEvent [[1], [0, 2], [4, 6], [5], [3], [7]] = [1, 2, 0, 6, 4, 5, 3, 7] := rfl
  have step2 : afterEvent [[1], [0], [2, 4, 6], [5], [3], [7]] = [1, 0, 6, 4, 2, 5, 3, 7] := rfl
  have step3 : afterEvent [[1], [0, 2], [4], [6], [5], [3, 7]] = [1, 2, 0, 4, 6, 5, 7, 3] := rfl
  have step4 : afterEvent [[1], [0], [2, 4], [6], [5], [3, 7]] = [1, 0, 4, 2, 6, 5, 7, 3] := rfl
  have step5 : afterEvent [[1], [0], [2], [4, 6], [5], [3, 7]] = [1, 0, 2, 6, 4, 5, 7, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5]
  simp only [checked135, checked155, checked156, checked157, checked158, checked159, out160, List.append_assoc]

def out170 : List Schedule := [] ++ (out163.map ([[1, 2], [0, 4], [7], [5], [3], [6]] :: ·) ++
  out164.map ([[1, 2], [0], [4, 7], [5], [3], [6]] :: ·) ++
  out165.map ([[1], [2], [0, 4, 7], [5], [3], [6]] :: ·) ++
  out166.map ([[1, 2], [0], [4], [7], [5], [3, 6]] :: ·) ++
  out167.map ([[1], [2], [0, 4], [7], [5], [3, 6]] :: ·) ++
  out168.map ([[1], [2], [0], [4, 7], [5], [3, 6]] :: ·) ++
  out169.map ([[1, 2], [0, 4, 7], [5], [3, 6]] :: ·) ++ [])

theorem checked170 : fastSearch 5 11 [1, 2, 0, 4, 7, 5, 3, 6] = out170 := by
  rewrite [fastSearch_step, next170]
  have terminal : [1, 2, 0, 4, 7, 5, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2], [0, 4], [7], [5], [3], [6]] = [2, 1, 4, 0, 7, 5, 3, 6] := rfl
  have step1 : afterEvent [[1, 2], [0], [4, 7], [5], [3], [6]] = [2, 1, 0, 7, 4, 5, 3, 6] := rfl
  have step2 : afterEvent [[1], [2], [0, 4, 7], [5], [3], [6]] = [1, 2, 7, 4, 0, 5, 3, 6] := rfl
  have step3 : afterEvent [[1, 2], [0], [4], [7], [5], [3, 6]] = [2, 1, 0, 4, 7, 5, 6, 3] := rfl
  have step4 : afterEvent [[1], [2], [0, 4], [7], [5], [3, 6]] = [1, 2, 4, 0, 7, 5, 6, 3] := rfl
  have step5 : afterEvent [[1], [2], [0], [4, 7], [5], [3, 6]] = [1, 2, 0, 7, 4, 5, 6, 3] := rfl
  have step6 : afterEvent [[1, 2], [0, 4, 7], [5], [3, 6]] = [2, 1, 7, 4, 0, 5, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked163, checked164, checked165, checked166, checked167, checked168, checked169, out170, List.append_assoc]

def out172 : List Schedule := [] ++ (out162.map ([[1, 2], [0, 4], [3], [5], [7], [6]] :: ·) ++
  out170.map ([[1], [2], [0], [4], [3, 5, 7], [6]] :: ·) ++
  out171.map ([[1, 2], [0, 4], [3, 5, 7], [6]] :: ·) ++ [])

theorem checked172 : fastSearch 5 12 [1, 2, 0, 4, 3, 5, 7, 6] = out172 := by
  rewrite [fastSearch_step, next172]
  have terminal : [1, 2, 0, 4, 3, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2], [0, 4], [3], [5], [7], [6]] = [2, 1, 4, 0, 3, 5, 7, 6] := rfl
  have step1 : afterEvent [[1], [2], [0], [4], [3, 5, 7], [6]] = [1, 2, 0, 4, 7, 5, 3, 6] := rfl
  have step2 : afterEvent [[1, 2], [0, 4], [3, 5, 7], [6]] = [2, 1, 4, 0, 7, 5, 3, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked162, checked170, checked171, out172, List.append_assoc]

def out176 : List Schedule := [] ++ (out173.map ([[1, 4], [0, 3], [2], [5], [7], [6]] :: ·) ++
  out174.map ([[1], [4], [0], [3], [2, 5, 7], [6]] :: ·) ++
  out175.map ([[1, 4], [0, 3], [2, 5, 7], [6]] :: ·) ++ [])

theorem checked176 : fastSearch 5 11 [1, 4, 0, 3, 2, 5, 7, 6] = out176 := by
  rewrite [fastSearch_step, next176]
  have terminal : [1, 4, 0, 3, 2, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 4], [0, 3], [2], [5], [7], [6]] = [4, 1, 3, 0, 2, 5, 7, 6] := rfl
  have step1 : afterEvent [[1], [4], [0], [3], [2, 5, 7], [6]] = [1, 4, 0, 3, 7, 5, 2, 6] := rfl
  have step2 : afterEvent [[1, 4], [0, 3], [2, 5, 7], [6]] = [4, 1, 3, 0, 7, 5, 2, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked173, checked174, checked175, out176, List.append_assoc]

def out180 : List Schedule := [] ++ (out177.map ([[1], [0, 4], [2, 7], [5], [3], [6]] :: ·) ++
  out178.map ([[1], [0, 4], [2], [7], [5], [3, 6]] :: ·) ++
  out179.map ([[1], [0], [4], [2, 7], [5], [3, 6]] :: ·) ++ [])

theorem checked180 : fastSearch 5 11 [1, 0, 4, 2, 7, 5, 3, 6] = out180 := by
  rewrite [fastSearch_step, next180]
  have terminal : [1, 0, 4, 2, 7, 5, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 4], [2, 7], [5], [3], [6]] = [1, 4, 0, 7, 2, 5, 3, 6] := rfl
  have step1 : afterEvent [[1], [0, 4], [2], [7], [5], [3, 6]] = [1, 4, 0, 2, 7, 5, 6, 3] := rfl
  have step2 : afterEvent [[1], [0], [4], [2, 7], [5], [3, 6]] = [1, 0, 4, 7, 2, 5, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked177, checked178, checked179, out180, List.append_assoc]

def out182 : List Schedule := [] ++ (out176.map ([[1], [0, 4], [2, 3], [5], [7], [6]] :: ·) ++
  out180.map ([[1], [0], [4], [2], [3, 5, 7], [6]] :: ·) ++
  out181.map ([[1], [0, 4], [2, 3, 5, 7], [6]] :: ·) ++ [])

theorem checked182 : fastSearch 5 12 [1, 0, 4, 2, 3, 5, 7, 6] = out182 := by
  rewrite [fastSearch_step, next182]
  have terminal : [1, 0, 4, 2, 3, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 4], [2, 3], [5], [7], [6]] = [1, 4, 0, 3, 2, 5, 7, 6] := rfl
  have step1 : afterEvent [[1], [0], [4], [2], [3, 5, 7], [6]] = [1, 0, 4, 2, 7, 5, 3, 6] := rfl
  have step2 : afterEvent [[1], [0, 4], [2, 3, 5, 7], [6]] = [1, 4, 0, 7, 5, 3, 2, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked176, checked180, checked181, out182, List.append_assoc]

def out187 : List Schedule := [] ++ (out144.map ([[1], [0, 2, 4], [3], [5], [6], [7]] :: ·) ++
  out149.map ([[1], [0, 2, 4], [3, 5], [6], [7]] :: ·) ++
  out154.map ([[1], [0, 2, 4], [3], [5, 6], [7]] :: ·) ++
  out160.map ([[1], [0], [2], [4], [3, 5, 6], [7]] :: ·) ++
  out161.map ([[1], [0, 2, 4], [3, 5, 6], [7]] :: ·) ++
  out172.map ([[1], [0, 2], [4], [3], [5], [6, 7]] :: ·) ++
  out182.map ([[1], [0], [2, 4], [3], [5], [6, 7]] :: ·) ++
  out183.map ([[1], [0, 2, 4], [3], [5, 6, 7]] :: ·) ++
  out184.map ([[1], [0, 2], [4], [3, 5, 6, 7]] :: ·) ++
  out185.map ([[1], [0], [2, 4], [3, 5, 6, 7]] :: ·) ++
  out186.map ([[1], [0, 2, 4], [3, 5, 6, 7]] :: ·) ++ [])

theorem checked187 : fastSearch 5 13 [1, 0, 2, 4, 3, 5, 6, 7] = out187 := by
  rewrite [fastSearch_step, next187]
  have terminal : [1, 0, 2, 4, 3, 5, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 4], [3], [5], [6], [7]] = [1, 4, 2, 0, 3, 5, 6, 7] := rfl
  have step1 : afterEvent [[1], [0, 2, 4], [3, 5], [6], [7]] = [1, 4, 2, 0, 5, 3, 6, 7] := rfl
  have step2 : afterEvent [[1], [0, 2, 4], [3], [5, 6], [7]] = [1, 4, 2, 0, 3, 6, 5, 7] := rfl
  have step3 : afterEvent [[1], [0], [2], [4], [3, 5, 6], [7]] = [1, 0, 2, 4, 6, 5, 3, 7] := rfl
  have step4 : afterEvent [[1], [0, 2, 4], [3, 5, 6], [7]] = [1, 4, 2, 0, 6, 5, 3, 7] := rfl
  have step5 : afterEvent [[1], [0, 2], [4], [3], [5], [6, 7]] = [1, 2, 0, 4, 3, 5, 7, 6] := rfl
  have step6 : afterEvent [[1], [0], [2, 4], [3], [5], [6, 7]] = [1, 0, 4, 2, 3, 5, 7, 6] := rfl
  have step7 : afterEvent [[1], [0, 2, 4], [3], [5, 6, 7]] = [1, 4, 2, 0, 3, 7, 6, 5] := rfl
  have step8 : afterEvent [[1], [0, 2], [4], [3, 5, 6, 7]] = [1, 2, 0, 4, 7, 6, 5, 3] := rfl
  have step9 : afterEvent [[1], [0], [2, 4], [3, 5, 6, 7]] = [1, 0, 4, 2, 7, 6, 5, 3] := rfl
  have step10 : afterEvent [[1], [0, 2, 4], [3, 5, 6, 7]] = [1, 4, 2, 0, 7, 6, 5, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked144, checked149, checked154, checked160, checked161, checked172, checked182, checked183, checked184, checked185, checked186, out187, List.append_assoc]

def out198 : List Schedule := [] ++ (out188.map ([[2, 4], [0, 3], [1], [5], [6], [7]] :: ·) ++
  out189.map ([[2], [4], [0], [3], [1, 5, 6], [7]] :: ·) ++
  out190.map ([[2, 4], [0, 3], [1, 5, 6], [7]] :: ·) ++
  out191.map ([[2, 4], [0], [3], [1], [5], [6, 7]] :: ·) ++
  out192.map ([[2], [4], [0, 3], [1], [5], [6, 7]] :: ·) ++
  out193.map ([[2, 4], [0, 3], [1, 5], [6, 7]] :: ·) ++
  out194.map ([[2, 4], [0, 3], [1], [5, 6, 7]] :: ·) ++
  out195.map ([[2, 4], [0], [3], [1, 5, 6, 7]] :: ·) ++
  out196.map ([[2], [4], [0, 3], [1, 5, 6, 7]] :: ·) ++
  out197.map ([[2, 4], [0, 3], [1, 5, 6, 7]] :: ·) ++ [])

theorem checked198 : fastSearch 5 11 [2, 4, 0, 3, 1, 5, 6, 7] = out198 := by
  rewrite [fastSearch_step, next198]
  have terminal : [2, 4, 0, 3, 1, 5, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2, 4], [0, 3], [1], [5], [6], [7]] = [4, 2, 3, 0, 1, 5, 6, 7] := rfl
  have step1 : afterEvent [[2], [4], [0], [3], [1, 5, 6], [7]] = [2, 4, 0, 3, 6, 5, 1, 7] := rfl
  have step2 : afterEvent [[2, 4], [0, 3], [1, 5, 6], [7]] = [4, 2, 3, 0, 6, 5, 1, 7] := rfl
  have step3 : afterEvent [[2, 4], [0], [3], [1], [5], [6, 7]] = [4, 2, 0, 3, 1, 5, 7, 6] := rfl
  have step4 : afterEvent [[2], [4], [0, 3], [1], [5], [6, 7]] = [2, 4, 3, 0, 1, 5, 7, 6] := rfl
  have step5 : afterEvent [[2, 4], [0, 3], [1, 5], [6, 7]] = [4, 2, 3, 0, 5, 1, 7, 6] := rfl
  have step6 : afterEvent [[2, 4], [0, 3], [1], [5, 6, 7]] = [4, 2, 3, 0, 1, 7, 6, 5] := rfl
  have step7 : afterEvent [[2, 4], [0], [3], [1, 5, 6, 7]] = [4, 2, 0, 3, 7, 6, 5, 1] := rfl
  have step8 : afterEvent [[2], [4], [0, 3], [1, 5, 6, 7]] = [2, 4, 3, 0, 7, 6, 5, 1] := rfl
  have step9 : afterEvent [[2, 4], [0, 3], [1, 5, 6, 7]] = [4, 2, 3, 0, 7, 6, 5, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked188, checked189, checked190, checked191, checked192, checked193, checked194, checked195, checked196, checked197, out198, List.append_assoc]

def out202 : List Schedule := [] ++ (out199.map ([[2], [0, 4], [1, 6], [5], [3], [7]] :: ·) ++
  out200.map ([[2], [0, 4], [1], [6], [5], [3, 7]] :: ·) ++
  out201.map ([[2], [0], [4], [1, 6], [5], [3, 7]] :: ·) ++ [])

theorem checked202 : fastSearch 5 11 [2, 0, 4, 1, 6, 5, 3, 7] = out202 := by
  rewrite [fastSearch_step, next202]
  have terminal : [2, 0, 4, 1, 6, 5, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 4], [1, 6], [5], [3], [7]] = [2, 4, 0, 6, 1, 5, 3, 7] := rfl
  have step1 : afterEvent [[2], [0, 4], [1], [6], [5], [3, 7]] = [2, 4, 0, 1, 6, 5, 7, 3] := rfl
  have step2 : afterEvent [[2], [0], [4], [1, 6], [5], [3, 7]] = [2, 0, 4, 6, 1, 5, 7, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked199, checked200, checked201, out202, List.append_assoc]

def out211 : List Schedule := [] ++ (out198.map ([[2], [0, 4], [1, 3], [5], [6], [7]] :: ·) ++
  out202.map ([[2], [0], [4], [1], [3, 5, 6], [7]] :: ·) ++
  out203.map ([[2], [0, 4], [1, 3, 5, 6], [7]] :: ·) ++
  out204.map ([[2], [0, 4], [1], [3], [5], [6, 7]] :: ·) ++
  out205.map ([[2], [0], [4], [1, 3], [5], [6, 7]] :: ·) ++
  out206.map ([[2], [0, 4], [1, 3, 5], [6, 7]] :: ·) ++
  out207.map ([[2], [0, 4], [1, 3], [5, 6, 7]] :: ·) ++
  out208.map ([[2], [0, 4], [1], [3, 5, 6, 7]] :: ·) ++
  out209.map ([[2], [0], [4], [1, 3, 5, 6, 7]] :: ·) ++
  out210.map ([[2], [0, 4], [1, 3, 5, 6, 7]] :: ·) ++ [])

theorem checked211 : fastSearch 5 12 [2, 0, 4, 1, 3, 5, 6, 7] = out211 := by
  rewrite [fastSearch_step, next211]
  have terminal : [2, 0, 4, 1, 3, 5, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 4], [1, 3], [5], [6], [7]] = [2, 4, 0, 3, 1, 5, 6, 7] := rfl
  have step1 : afterEvent [[2], [0], [4], [1], [3, 5, 6], [7]] = [2, 0, 4, 1, 6, 5, 3, 7] := rfl
  have step2 : afterEvent [[2], [0, 4], [1, 3, 5, 6], [7]] = [2, 4, 0, 6, 5, 3, 1, 7] := rfl
  have step3 : afterEvent [[2], [0, 4], [1], [3], [5], [6, 7]] = [2, 4, 0, 1, 3, 5, 7, 6] := rfl
  have step4 : afterEvent [[2], [0], [4], [1, 3], [5], [6, 7]] = [2, 0, 4, 3, 1, 5, 7, 6] := rfl
  have step5 : afterEvent [[2], [0, 4], [1, 3, 5], [6, 7]] = [2, 4, 0, 5, 3, 1, 7, 6] := rfl
  have step6 : afterEvent [[2], [0, 4], [1, 3], [5, 6, 7]] = [2, 4, 0, 3, 1, 7, 6, 5] := rfl
  have step7 : afterEvent [[2], [0, 4], [1], [3, 5, 6, 7]] = [2, 4, 0, 1, 7, 6, 5, 3] := rfl
  have step8 : afterEvent [[2], [0], [4], [1, 3, 5, 6, 7]] = [2, 0, 4, 7, 6, 5, 3, 1] := rfl
  have step9 : afterEvent [[2], [0, 4], [1, 3, 5, 6, 7]] = [2, 4, 0, 7, 6, 5, 3, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked198, checked202, checked203, checked204, checked205, checked206, checked207, checked208, checked209, checked210, out211, List.append_assoc]

def out218 : List Schedule := [] ++ (out202.map ([[0, 2], [1, 4], [6], [5], [3], [7]] :: ·) ++
  out212.map ([[0, 2], [1], [4, 6], [5], [3], [7]] :: ·) ++
  out213.map ([[0], [2], [1, 4, 6], [5], [3], [7]] :: ·) ++
  out214.map ([[0, 2], [1], [4], [6], [5], [3, 7]] :: ·) ++
  out215.map ([[0], [2], [1, 4], [6], [5], [3, 7]] :: ·) ++
  out216.map ([[0], [2], [1], [4, 6], [5], [3, 7]] :: ·) ++
  out217.map ([[0, 2], [1, 4, 6], [5], [3, 7]] :: ·) ++ [])

theorem checked218 : fastSearch 5 12 [0, 2, 1, 4, 6, 5, 3, 7] = out218 := by
  rewrite [fastSearch_step, next218]
  have terminal : [0, 2, 1, 4, 6, 5, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2], [1, 4], [6], [5], [3], [7]] = [2, 0, 4, 1, 6, 5, 3, 7] := rfl
  have step1 : afterEvent [[0, 2], [1], [4, 6], [5], [3], [7]] = [2, 0, 1, 6, 4, 5, 3, 7] := rfl
  have step2 : afterEvent [[0], [2], [1, 4, 6], [5], [3], [7]] = [0, 2, 6, 4, 1, 5, 3, 7] := rfl
  have step3 : afterEvent [[0, 2], [1], [4], [6], [5], [3, 7]] = [2, 0, 1, 4, 6, 5, 7, 3] := rfl
  have step4 : afterEvent [[0], [2], [1, 4], [6], [5], [3, 7]] = [0, 2, 4, 1, 6, 5, 7, 3] := rfl
  have step5 : afterEvent [[0], [2], [1], [4, 6], [5], [3, 7]] = [0, 2, 1, 6, 4, 5, 7, 3] := rfl
  have step6 : afterEvent [[0, 2], [1, 4, 6], [5], [3, 7]] = [2, 0, 6, 4, 1, 5, 7, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked202, checked212, checked213, checked214, checked215, checked216, checked217, out218, List.append_assoc]

def out222 : List Schedule := [] ++ (out219.map ([[2], [0, 4], [1, 6], [5], [3], [7]] :: ·) ++
  out220.map ([[2], [0, 4], [1], [6], [5], [3, 7]] :: ·) ++
  out221.map ([[2], [0], [4], [1, 6], [5], [3, 7]] :: ·) ++ [])

theorem checked222 : fastSearch 5 12 [2, 0, 4, 1, 6, 5, 3, 7] = out222 := by
  rewrite [fastSearch_step, next222]
  have terminal : [2, 0, 4, 1, 6, 5, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 4], [1, 6], [5], [3], [7]] = [2, 4, 0, 6, 1, 5, 3, 7] := rfl
  have step1 : afterEvent [[2], [0, 4], [1], [6], [5], [3, 7]] = [2, 4, 0, 1, 6, 5, 7, 3] := rfl
  have step2 : afterEvent [[2], [0], [4], [1, 6], [5], [3, 7]] = [2, 0, 4, 6, 1, 5, 7, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked219, checked220, checked221, out222, List.append_assoc]

def out228 : List Schedule := [] ++ (out223.map ([[2], [0, 1, 4], [3], [5], [7], [6]] :: ·) ++
  out224.map ([[2], [0, 1, 4], [3, 5], [7], [6]] :: ·) ++
  out225.map ([[2], [0, 1, 4], [3], [5, 7], [6]] :: ·) ++
  out226.map ([[2], [0], [1], [4], [3, 5, 7], [6]] :: ·) ++
  out227.map ([[2], [0, 1, 4], [3, 5, 7], [6]] :: ·) ++ [])

theorem checked228 : fastSearch 5 12 [2, 0, 1, 4, 3, 5, 7, 6] = out228 := by
  rewrite [fastSearch_step, next228]
  have terminal : [2, 0, 1, 4, 3, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 1, 4], [3], [5], [7], [6]] = [2, 4, 1, 0, 3, 5, 7, 6] := rfl
  have step1 : afterEvent [[2], [0, 1, 4], [3, 5], [7], [6]] = [2, 4, 1, 0, 5, 3, 7, 6] := rfl
  have step2 : afterEvent [[2], [0, 1, 4], [3], [5, 7], [6]] = [2, 4, 1, 0, 3, 7, 5, 6] := rfl
  have step3 : afterEvent [[2], [0], [1], [4], [3, 5, 7], [6]] = [2, 0, 1, 4, 7, 5, 3, 6] := rfl
  have step4 : afterEvent [[2], [0, 1, 4], [3, 5, 7], [6]] = [2, 4, 1, 0, 7, 5, 3, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4]
  simp only [checked223, checked224, checked225, checked226, checked227, out228, List.append_assoc]

def out241 : List Schedule := [] ++ (out234.map ([[0, 2, 4], [1], [7], [5], [3], [6]] :: ·) ++
  out235.map ([[0, 2], [4], [1, 7], [5], [3], [6]] :: ·) ++
  out236.map ([[0], [2, 4], [1, 7], [5], [3], [6]] :: ·) ++
  out237.map ([[0, 2], [4], [1], [7], [5], [3, 6]] :: ·) ++
  out238.map ([[0], [2, 4], [1], [7], [5], [3, 6]] :: ·) ++
  out239.map ([[0], [2], [4], [1, 7], [5], [3, 6]] :: ·) ++
  out240.map ([[0, 2, 4], [1, 7], [5], [3, 6]] :: ·) ++ [])

theorem checked241 : fastSearch 5 11 [0, 2, 4, 1, 7, 5, 3, 6] = out241 := by
  rewrite [fastSearch_step, next241]
  have terminal : [0, 2, 4, 1, 7, 5, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 4], [1], [7], [5], [3], [6]] = [4, 2, 0, 1, 7, 5, 3, 6] := rfl
  have step1 : afterEvent [[0, 2], [4], [1, 7], [5], [3], [6]] = [2, 0, 4, 7, 1, 5, 3, 6] := rfl
  have step2 : afterEvent [[0], [2, 4], [1, 7], [5], [3], [6]] = [0, 4, 2, 7, 1, 5, 3, 6] := rfl
  have step3 : afterEvent [[0, 2], [4], [1], [7], [5], [3, 6]] = [2, 0, 4, 1, 7, 5, 6, 3] := rfl
  have step4 : afterEvent [[0], [2, 4], [1], [7], [5], [3, 6]] = [0, 4, 2, 1, 7, 5, 6, 3] := rfl
  have step5 : afterEvent [[0], [2], [4], [1, 7], [5], [3, 6]] = [0, 2, 4, 7, 1, 5, 6, 3] := rfl
  have step6 : afterEvent [[0, 2, 4], [1, 7], [5], [3, 6]] = [4, 2, 0, 7, 1, 5, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked234, checked235, checked236, checked237, checked238, checked239, checked240, out241, List.append_assoc]

def out246 : List Schedule := [] ++ (out229.map ([[0, 2, 4], [1], [3], [5], [7], [6]] :: ·) ++
  out205.map ([[0, 2], [4], [1, 3], [5], [7], [6]] :: ·) ++
  out230.map ([[0], [2, 4], [1, 3], [5], [7], [6]] :: ·) ++
  out231.map ([[0, 2, 4], [1], [3, 5], [7], [6]] :: ·) ++
  out232.map ([[0, 2, 4], [1, 3, 5], [7], [6]] :: ·) ++
  out233.map ([[0, 2, 4], [1], [3], [5, 7], [6]] :: ·) ++
  out241.map ([[0], [2], [4], [1], [3, 5, 7], [6]] :: ·) ++
  out242.map ([[0, 2, 4], [1], [3, 5, 7], [6]] :: ·) ++
  out243.map ([[0, 2], [4], [1, 3, 5, 7], [6]] :: ·) ++
  out244.map ([[0], [2, 4], [1, 3, 5, 7], [6]] :: ·) ++
  out245.map ([[0, 2, 4], [1, 3, 5, 7], [6]] :: ·) ++ [])

theorem checked246 : fastSearch 5 12 [0, 2, 4, 1, 3, 5, 7, 6] = out246 := by
  rewrite [fastSearch_step, next246]
  have terminal : [0, 2, 4, 1, 3, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 4], [1], [3], [5], [7], [6]] = [4, 2, 0, 1, 3, 5, 7, 6] := rfl
  have step1 : afterEvent [[0, 2], [4], [1, 3], [5], [7], [6]] = [2, 0, 4, 3, 1, 5, 7, 6] := rfl
  have step2 : afterEvent [[0], [2, 4], [1, 3], [5], [7], [6]] = [0, 4, 2, 3, 1, 5, 7, 6] := rfl
  have step3 : afterEvent [[0, 2, 4], [1], [3, 5], [7], [6]] = [4, 2, 0, 1, 5, 3, 7, 6] := rfl
  have step4 : afterEvent [[0, 2, 4], [1, 3, 5], [7], [6]] = [4, 2, 0, 5, 3, 1, 7, 6] := rfl
  have step5 : afterEvent [[0, 2, 4], [1], [3], [5, 7], [6]] = [4, 2, 0, 1, 3, 7, 5, 6] := rfl
  have step6 : afterEvent [[0], [2], [4], [1], [3, 5, 7], [6]] = [0, 2, 4, 1, 7, 5, 3, 6] := rfl
  have step7 : afterEvent [[0, 2, 4], [1], [3, 5, 7], [6]] = [4, 2, 0, 1, 7, 5, 3, 6] := rfl
  have step8 : afterEvent [[0, 2], [4], [1, 3, 5, 7], [6]] = [2, 0, 4, 7, 5, 3, 1, 6] := rfl
  have step9 : afterEvent [[0], [2, 4], [1, 3, 5, 7], [6]] = [0, 4, 2, 7, 5, 3, 1, 6] := rfl
  have step10 : afterEvent [[0, 2, 4], [1, 3, 5, 7], [6]] = [4, 2, 0, 7, 5, 3, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked229, checked205, checked230, checked231, checked232, checked233, checked241, checked242, checked243, checked244, checked245, out246, List.append_assoc]

def out257 : List Schedule := [] ++ (out247.map ([[2, 4], [0, 1], [5], [7], [3], [6]] :: ·) ++
  out248.map ([[2], [4], [0], [1, 5, 7], [3], [6]] :: ·) ++
  out249.map ([[2, 4], [0, 1, 5, 7], [3], [6]] :: ·) ++
  out250.map ([[2, 4], [0], [1], [5], [7], [3, 6]] :: ·) ++
  out251.map ([[2], [4], [0, 1], [5], [7], [3, 6]] :: ·) ++
  out252.map ([[2, 4], [0, 1, 5], [7], [3, 6]] :: ·) ++
  out253.map ([[2, 4], [0, 1], [5, 7], [3, 6]] :: ·) ++
  out254.map ([[2, 4], [0], [1, 5, 7], [3, 6]] :: ·) ++
  out255.map ([[2], [4], [0, 1, 5, 7], [3, 6]] :: ·) ++
  out256.map ([[2, 4], [0, 1, 5, 7], [3, 6]] :: ·) ++ [])

theorem checked257 : fastSearch 5 11 [2, 4, 0, 1, 5, 7, 3, 6] = out257 := by
  rewrite [fastSearch_step, next257]
  have terminal : [2, 4, 0, 1, 5, 7, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2, 4], [0, 1], [5], [7], [3], [6]] = [4, 2, 1, 0, 5, 7, 3, 6] := rfl
  have step1 : afterEvent [[2], [4], [0], [1, 5, 7], [3], [6]] = [2, 4, 0, 7, 5, 1, 3, 6] := rfl
  have step2 : afterEvent [[2, 4], [0, 1, 5, 7], [3], [6]] = [4, 2, 7, 5, 1, 0, 3, 6] := rfl
  have step3 : afterEvent [[2, 4], [0], [1], [5], [7], [3, 6]] = [4, 2, 0, 1, 5, 7, 6, 3] := rfl
  have step4 : afterEvent [[2], [4], [0, 1], [5], [7], [3, 6]] = [2, 4, 1, 0, 5, 7, 6, 3] := rfl
  have step5 : afterEvent [[2, 4], [0, 1, 5], [7], [3, 6]] = [4, 2, 5, 1, 0, 7, 6, 3] := rfl
  have step6 : afterEvent [[2, 4], [0, 1], [5, 7], [3, 6]] = [4, 2, 1, 0, 7, 5, 6, 3] := rfl
  have step7 : afterEvent [[2, 4], [0], [1, 5, 7], [3, 6]] = [4, 2, 0, 7, 5, 1, 6, 3] := rfl
  have step8 : afterEvent [[2], [4], [0, 1, 5, 7], [3, 6]] = [2, 4, 7, 5, 1, 0, 6, 3] := rfl
  have step9 : afterEvent [[2, 4], [0, 1, 5, 7], [3, 6]] = [4, 2, 7, 5, 1, 0, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked247, checked248, checked249, checked250, checked251, checked252, checked253, checked254, checked255, checked256, out257, List.append_assoc]

end MarkedDeterminantCoverage5
