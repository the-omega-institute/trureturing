/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/Paths/Part01
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/Paths/Part01.checked14
   digest: Combine exact sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction0
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction1
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction2
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction3
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction4
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction5
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction6
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction7
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction8
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction9
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction10
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction11
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction12
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction13
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction14
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction15
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction16
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction17
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction18
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction19
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction20
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction21
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction22
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction23
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction24
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction25
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction26
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction27
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction28
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction29
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction30
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction31
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction32
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction33
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction34

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0

attribute [local irreducible] fastSearch

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out14 : List Schedule := [] ++ (out0.map ([[3], [0, 2, 4], [1], [5], [6], [7]] :: ·) ++
  out1.map ([[3], [0], [2], [4], [1, 5, 6], [7]] :: ·) ++
  out2.map ([[3], [0, 2], [4], [1, 5, 6], [7]] :: ·) ++
  out3.map ([[3], [0], [2, 4], [1, 5, 6], [7]] :: ·) ++
  out4.map ([[3], [0, 2, 4], [1, 5, 6], [7]] :: ·) ++
  out5.map ([[3], [0], [2], [4], [1, 5], [6, 7]] :: ·) ++
  out6.map ([[3], [0, 2, 4], [1, 5], [6, 7]] :: ·) ++
  out7.map ([[3], [0], [2], [4], [1], [5, 6, 7]] :: ·) ++
  out8.map ([[3], [0, 2], [4], [1], [5, 6, 7]] :: ·) ++
  out9.map ([[3], [0], [2, 4], [1], [5, 6, 7]] :: ·) ++
  out10.map ([[3], [0, 2, 4], [1], [5, 6, 7]] :: ·) ++
  out11.map ([[3], [0, 2], [4], [1, 5, 6, 7]] :: ·) ++
  out12.map ([[3], [0], [2, 4], [1, 5, 6, 7]] :: ·) ++
  out13.map ([[3], [0, 2, 4], [1, 5, 6, 7]] :: ·) ++ [])

theorem checked14 : fastSearch 2 12 [3, 0, 2, 4, 1, 5, 6, 7] = out14 := by
  rewrite [fastSearch_step, next14]
  have terminal : [3, 0, 2, 4, 1, 5, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [0, 2, 4], [1], [5], [6], [7]] = [3, 4, 2, 0, 1, 5, 6, 7] := rfl
  have step1 : afterEvent [[3], [0], [2], [4], [1, 5, 6], [7]] = [3, 0, 2, 4, 6, 5, 1, 7] := rfl
  have step2 : afterEvent [[3], [0, 2], [4], [1, 5, 6], [7]] = [3, 2, 0, 4, 6, 5, 1, 7] := rfl
  have step3 : afterEvent [[3], [0], [2, 4], [1, 5, 6], [7]] = [3, 0, 4, 2, 6, 5, 1, 7] := rfl
  have step4 : afterEvent [[3], [0, 2, 4], [1, 5, 6], [7]] = [3, 4, 2, 0, 6, 5, 1, 7] := rfl
  have step5 : afterEvent [[3], [0], [2], [4], [1, 5], [6, 7]] = [3, 0, 2, 4, 5, 1, 7, 6] := rfl
  have step6 : afterEvent [[3], [0, 2, 4], [1, 5], [6, 7]] = [3, 4, 2, 0, 5, 1, 7, 6] := rfl
  have step7 : afterEvent [[3], [0], [2], [4], [1], [5, 6, 7]] = [3, 0, 2, 4, 1, 7, 6, 5] := rfl
  have step8 : afterEvent [[3], [0, 2], [4], [1], [5, 6, 7]] = [3, 2, 0, 4, 1, 7, 6, 5] := rfl
  have step9 : afterEvent [[3], [0], [2, 4], [1], [5, 6, 7]] = [3, 0, 4, 2, 1, 7, 6, 5] := rfl
  have step10 : afterEvent [[3], [0, 2, 4], [1], [5, 6, 7]] = [3, 4, 2, 0, 1, 7, 6, 5] := rfl
  have step11 : afterEvent [[3], [0, 2], [4], [1, 5, 6, 7]] = [3, 2, 0, 4, 7, 6, 5, 1] := rfl
  have step12 : afterEvent [[3], [0], [2, 4], [1, 5, 6, 7]] = [3, 0, 4, 2, 7, 6, 5, 1] := rfl
  have step13 : afterEvent [[3], [0, 2, 4], [1, 5, 6, 7]] = [3, 4, 2, 0, 7, 6, 5, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]
  simp only [checked0, checked1, checked2, checked3, checked4, checked5, checked6, checked7, checked8, checked9, checked10, checked11, checked12, checked13, out14, List.append_assoc]

def out19 : List Schedule := [] ++ (out15.map ([[3], [0], [2], [1, 5], [4, 6], [7]] :: ·) ++
  out16.map ([[3], [0], [2], [1, 5], [4], [6, 7]] :: ·) ++
  out17.map ([[3], [0], [2], [1], [5], [4, 6, 7]] :: ·) ++
  out18.map ([[3], [0, 2], [1], [5], [4, 6, 7]] :: ·) ++ [])

theorem checked19 : fastSearch 2 12 [3, 0, 2, 1, 5, 4, 6, 7] = out19 := by
  rewrite [fastSearch_step, next19]
  have terminal : [3, 0, 2, 1, 5, 4, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [0], [2], [1, 5], [4, 6], [7]] = [3, 0, 2, 5, 1, 6, 4, 7] := rfl
  have step1 : afterEvent [[3], [0], [2], [1, 5], [4], [6, 7]] = [3, 0, 2, 5, 1, 4, 7, 6] := rfl
  have step2 : afterEvent [[3], [0], [2], [1], [5], [4, 6, 7]] = [3, 0, 2, 1, 5, 7, 6, 4] := rfl
  have step3 : afterEvent [[3], [0, 2], [1], [5], [4, 6, 7]] = [3, 2, 0, 1, 5, 7, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked15, checked16, checked17, checked18, out19, List.append_assoc]

def out25 : List Schedule := [] ++ (out21.map ([[3], [0], [2], [1, 4, 6], [5], [7]] :: ·) ++
  out22.map ([[3], [0, 2], [1, 4, 6], [5], [7]] :: ·) ++
  out23.map ([[3], [0], [2], [1, 4], [6], [5, 7]] :: ·) ++
  out24.map ([[3], [0], [2], [1], [4, 6], [5, 7]] :: ·) ++ [])

theorem checked25 : fastSearch 2 12 [3, 0, 2, 1, 4, 6, 5, 7] = out25 := by
  rewrite [fastSearch_step, next25]
  have terminal : [3, 0, 2, 1, 4, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [0], [2], [1, 4, 6], [5], [7]] = [3, 0, 2, 6, 4, 1, 5, 7] := rfl
  have step1 : afterEvent [[3], [0, 2], [1, 4, 6], [5], [7]] = [3, 2, 0, 6, 4, 1, 5, 7] := rfl
  have step2 : afterEvent [[3], [0], [2], [1, 4], [6], [5, 7]] = [3, 0, 2, 4, 1, 6, 7, 5] := rfl
  have step3 : afterEvent [[3], [0], [2], [1], [4, 6], [5, 7]] = [3, 0, 2, 1, 6, 4, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked21, checked22, checked23, checked24, out25, List.append_assoc]

def out29 : List Schedule := [] ++ (out26.map ([[0, 3], [2], [4], [1, 6], [5], [7]] :: ·) ++
  out23.map ([[0, 3], [2], [4], [1], [6], [5, 7]] :: ·) ++
  out27.map ([[0], [3], [2], [4], [1, 6], [5, 7]] :: ·) ++
  out28.map ([[0, 3], [2, 4], [1, 6], [5, 7]] :: ·) ++ [])

theorem checked29 : fastSearch 2 12 [0, 3, 2, 4, 1, 6, 5, 7] = out29 := by
  rewrite [fastSearch_step, next29]
  have terminal : [0, 3, 2, 4, 1, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [2], [4], [1, 6], [5], [7]] = [3, 0, 2, 4, 6, 1, 5, 7] := rfl
  have step1 : afterEvent [[0, 3], [2], [4], [1], [6], [5, 7]] = [3, 0, 2, 4, 1, 6, 7, 5] := rfl
  have step2 : afterEvent [[0], [3], [2], [4], [1, 6], [5, 7]] = [0, 3, 2, 4, 6, 1, 7, 5] := rfl
  have step3 : afterEvent [[0, 3], [2, 4], [1, 6], [5, 7]] = [3, 0, 4, 2, 6, 1, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked26, checked23, checked27, checked28, out29, List.append_assoc]

def out35 : List Schedule := [] ++ (out5.map ([[0, 3], [2], [4], [1, 5], [7], [6]] :: ·) ++
  out32.map ([[0, 3], [2], [4], [1], [5, 7], [6]] :: ·) ++
  out33.map ([[0], [3], [2], [4], [1, 5, 7], [6]] :: ·) ++
  out34.map ([[0], [3], [2, 4], [1, 5, 7], [6]] :: ·) ++ [])

theorem checked35 : fastSearch 2 12 [0, 3, 2, 4, 1, 5, 7, 6] = out35 := by
  rewrite [fastSearch_step, next35]
  have terminal : [0, 3, 2, 4, 1, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [2], [4], [1, 5], [7], [6]] = [3, 0, 2, 4, 5, 1, 7, 6] := rfl
  have step1 : afterEvent [[0, 3], [2], [4], [1], [5, 7], [6]] = [3, 0, 2, 4, 1, 7, 5, 6] := rfl
  have step2 : afterEvent [[0], [3], [2], [4], [1, 5, 7], [6]] = [0, 3, 2, 4, 7, 5, 1, 6] := rfl
  have step3 : afterEvent [[0], [3], [2, 4], [1, 5, 7], [6]] = [0, 3, 4, 2, 7, 5, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked5, checked32, checked33, checked34, out35, List.append_assoc]

def out38 : List Schedule := [] ++ (out16.map ([[0, 3], [2], [1, 5], [4], [7], [6]] :: ·) ++
  out36.map ([[0, 3], [2], [1], [5], [4, 7], [6]] :: ·) ++
  out37.map ([[0], [3], [2], [1, 5], [4, 7], [6]] :: ·) ++ [])

theorem checked38 : fastSearch 2 12 [0, 3, 2, 1, 5, 4, 7, 6] = out38 := by
  rewrite [fastSearch_step, next38]
  have terminal : [0, 3, 2, 1, 5, 4, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [2], [1, 5], [4], [7], [6]] = [3, 0, 2, 5, 1, 4, 7, 6] := rfl
  have step1 : afterEvent [[0, 3], [2], [1], [5], [4, 7], [6]] = [3, 0, 2, 1, 5, 7, 4, 6] := rfl
  have step2 : afterEvent [[0], [3], [2], [1, 5], [4, 7], [6]] = [0, 3, 2, 5, 1, 7, 4, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked16, checked36, checked37, out38, List.append_assoc]

def out43 : List Schedule := [] ++ (out14.map ([[0, 3], [2], [1, 4], [5], [6], [7]] :: ·) ++
  out19.map ([[0, 3], [2], [1], [4, 5], [6], [7]] :: ·) ++
  out20.map ([[0], [3], [2], [1, 4, 5], [6], [7]] :: ·) ++
  out25.map ([[0, 3], [2], [1], [4], [5, 6], [7]] :: ·) ++
  out29.map ([[0], [3], [2], [1, 4], [5, 6], [7]] :: ·) ++
  out30.map ([[0], [3], [2], [1], [4, 5, 6], [7]] :: ·) ++
  out31.map ([[0, 3], [2], [1], [4], [5], [6, 7]] :: ·) ++
  out35.map ([[0], [3], [2], [1, 4], [5], [6, 7]] :: ·) ++
  out38.map ([[0], [3], [2], [1], [4, 5], [6, 7]] :: ·) ++
  out39.map ([[0, 3], [2], [1, 4, 5], [6, 7]] :: ·) ++
  out40.map ([[0], [3], [2], [1], [4], [5, 6, 7]] :: ·) ++
  out41.map ([[0, 3], [2], [1, 4], [5, 6, 7]] :: ·) ++
  out42.map ([[0], [3], [2], [1, 4, 5, 6, 7]] :: ·) ++ [])

theorem checked43 : fastSearch 2 13 [0, 3, 2, 1, 4, 5, 6, 7] = out43 := by
  rewrite [fastSearch_step, next43]
  have terminal : [0, 3, 2, 1, 4, 5, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [2], [1, 4], [5], [6], [7]] = [3, 0, 2, 4, 1, 5, 6, 7] := rfl
  have step1 : afterEvent [[0, 3], [2], [1], [4, 5], [6], [7]] = [3, 0, 2, 1, 5, 4, 6, 7] := rfl
  have step2 : afterEvent [[0], [3], [2], [1, 4, 5], [6], [7]] = [0, 3, 2, 5, 4, 1, 6, 7] := rfl
  have step3 : afterEvent [[0, 3], [2], [1], [4], [5, 6], [7]] = [3, 0, 2, 1, 4, 6, 5, 7] := rfl
  have step4 : afterEvent [[0], [3], [2], [1, 4], [5, 6], [7]] = [0, 3, 2, 4, 1, 6, 5, 7] := rfl
  have step5 : afterEvent [[0], [3], [2], [1], [4, 5, 6], [7]] = [0, 3, 2, 1, 6, 5, 4, 7] := rfl
  have step6 : afterEvent [[0, 3], [2], [1], [4], [5], [6, 7]] = [3, 0, 2, 1, 4, 5, 7, 6] := rfl
  have step7 : afterEvent [[0], [3], [2], [1, 4], [5], [6, 7]] = [0, 3, 2, 4, 1, 5, 7, 6] := rfl
  have step8 : afterEvent [[0], [3], [2], [1], [4, 5], [6, 7]] = [0, 3, 2, 1, 5, 4, 7, 6] := rfl
  have step9 : afterEvent [[0, 3], [2], [1, 4, 5], [6, 7]] = [3, 0, 2, 5, 4, 1, 7, 6] := rfl
  have step10 : afterEvent [[0], [3], [2], [1], [4], [5, 6, 7]] = [0, 3, 2, 1, 4, 7, 6, 5] := rfl
  have step11 : afterEvent [[0, 3], [2], [1, 4], [5, 6, 7]] = [3, 0, 2, 4, 1, 7, 6, 5] := rfl
  have step12 : afterEvent [[0], [3], [2], [1, 4, 5, 6, 7]] = [0, 3, 2, 7, 6, 5, 4, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12]
  simp only [checked14, checked19, checked20, checked25, checked29, checked30, checked31, checked35, checked38, checked39, checked40, checked41, checked42, out43, List.append_assoc]

def out55 : List Schedule := [] ++ (out52.map ([[1, 4], [2], [0, 5], [3], [7], [6]] :: ·) ++
  out53.map ([[1, 4], [2], [0], [5], [3, 7], [6]] :: ·) ++
  out54.map ([[1], [4], [2], [0, 5], [3, 7], [6]] :: ·) ++ [])

theorem checked55 : fastSearch 2 11 [1, 4, 2, 0, 5, 3, 7, 6] = out55 := by
  rewrite [fastSearch_step, next55]
  have terminal : [1, 4, 2, 0, 5, 3, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 4], [2], [0, 5], [3], [7], [6]] = [4, 1, 2, 5, 0, 3, 7, 6] := rfl
  have step1 : afterEvent [[1, 4], [2], [0], [5], [3, 7], [6]] = [4, 1, 2, 0, 5, 7, 3, 6] := rfl
  have step2 : afterEvent [[1], [4], [2], [0, 5], [3, 7], [6]] = [1, 4, 2, 5, 0, 7, 3, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked52, checked53, checked54, out55, List.append_assoc]

def out60 : List Schedule := [] ++ (out44.map ([[1, 4], [2], [0, 3], [5], [6], [7]] :: ·) ++
  out45.map ([[1, 4], [2], [0], [3, 5], [6], [7]] :: ·) ++
  out46.map ([[1], [4], [2], [0, 3, 5], [6], [7]] :: ·) ++
  out47.map ([[1, 4], [2], [0], [3], [5, 6], [7]] :: ·) ++
  out48.map ([[1], [4], [2], [0, 3], [5, 6], [7]] :: ·) ++
  out49.map ([[1], [4], [2], [0], [3, 5, 6], [7]] :: ·) ++
  out50.map ([[1, 4], [2], [0], [3], [5], [6, 7]] :: ·) ++
  out51.map ([[1], [4], [2], [0, 3], [5], [6, 7]] :: ·) ++
  out55.map ([[1], [4], [2], [0], [3, 5], [6, 7]] :: ·) ++
  out56.map ([[1, 4], [2], [0, 3, 5], [6, 7]] :: ·) ++
  out57.map ([[1], [4], [2], [0], [3], [5, 6, 7]] :: ·) ++
  out58.map ([[1, 4], [2], [0, 3], [5, 6, 7]] :: ·) ++
  out59.map ([[1], [4], [2], [0, 3, 5, 6, 7]] :: ·) ++ [])

theorem checked60 : fastSearch 2 12 [1, 4, 2, 0, 3, 5, 6, 7] = out60 := by
  rewrite [fastSearch_step, next60]
  have terminal : [1, 4, 2, 0, 3, 5, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 4], [2], [0, 3], [5], [6], [7]] = [4, 1, 2, 3, 0, 5, 6, 7] := rfl
  have step1 : afterEvent [[1, 4], [2], [0], [3, 5], [6], [7]] = [4, 1, 2, 0, 5, 3, 6, 7] := rfl
  have step2 : afterEvent [[1], [4], [2], [0, 3, 5], [6], [7]] = [1, 4, 2, 5, 3, 0, 6, 7] := rfl
  have step3 : afterEvent [[1, 4], [2], [0], [3], [5, 6], [7]] = [4, 1, 2, 0, 3, 6, 5, 7] := rfl
  have step4 : afterEvent [[1], [4], [2], [0, 3], [5, 6], [7]] = [1, 4, 2, 3, 0, 6, 5, 7] := rfl
  have step5 : afterEvent [[1], [4], [2], [0], [3, 5, 6], [7]] = [1, 4, 2, 0, 6, 5, 3, 7] := rfl
  have step6 : afterEvent [[1, 4], [2], [0], [3], [5], [6, 7]] = [4, 1, 2, 0, 3, 5, 7, 6] := rfl
  have step7 : afterEvent [[1], [4], [2], [0, 3], [5], [6, 7]] = [1, 4, 2, 3, 0, 5, 7, 6] := rfl
  have step8 : afterEvent [[1], [4], [2], [0], [3, 5], [6, 7]] = [1, 4, 2, 0, 5, 3, 7, 6] := rfl
  have step9 : afterEvent [[1, 4], [2], [0, 3, 5], [6, 7]] = [4, 1, 2, 5, 3, 0, 7, 6] := rfl
  have step10 : afterEvent [[1], [4], [2], [0], [3], [5, 6, 7]] = [1, 4, 2, 0, 3, 7, 6, 5] := rfl
  have step11 : afterEvent [[1, 4], [2], [0, 3], [5, 6, 7]] = [4, 1, 2, 3, 0, 7, 6, 5] := rfl
  have step12 : afterEvent [[1], [4], [2], [0, 3, 5, 6, 7]] = [1, 4, 2, 7, 6, 5, 3, 0] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12]
  simp only [checked44, checked45, checked46, checked47, checked48, checked49, checked50, checked51, checked55, checked56, checked57, checked58, checked59, out60, List.append_assoc]

def out66 : List Schedule := [] ++ (out62.map ([[1], [2], [0, 4, 6], [5], [3], [7]] :: ·) ++
  out63.map ([[1, 2], [0, 4, 6], [5], [3], [7]] :: ·) ++
  out64.map ([[1], [2], [0, 4], [6], [5], [3, 7]] :: ·) ++
  out65.map ([[1], [2], [0], [4, 6], [5], [3, 7]] :: ·) ++ [])

theorem checked66 : fastSearch 2 12 [1, 2, 0, 4, 6, 5, 3, 7] = out66 := by
  rewrite [fastSearch_step, next66]
  have terminal : [1, 2, 0, 4, 6, 5, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [2], [0, 4, 6], [5], [3], [7]] = [1, 2, 6, 4, 0, 5, 3, 7] := rfl
  have step1 : afterEvent [[1, 2], [0, 4, 6], [5], [3], [7]] = [2, 1, 6, 4, 0, 5, 3, 7] := rfl
  have step2 : afterEvent [[1], [2], [0, 4], [6], [5], [3, 7]] = [1, 2, 4, 0, 6, 5, 7, 3] := rfl
  have step3 : afterEvent [[1], [2], [0], [4, 6], [5], [3, 7]] = [1, 2, 0, 6, 4, 5, 7, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked62, checked63, checked64, checked65, out66, List.append_assoc]

def out72 : List Schedule := [] ++ (out69.map ([[1], [0, 2, 5], [4], [7], [3], [6]] :: ·) ++
  out70.map ([[1], [0], [2], [5], [4, 7], [3, 6]] :: ·) ++
  out71.map ([[1], [0, 2, 5], [4, 7], [3, 6]] :: ·) ++ [])

theorem checked72 : fastSearch 2 11 [1, 0, 2, 5, 4, 7, 3, 6] = out72 := by
  rewrite [fastSearch_step, next72]
  have terminal : [1, 0, 2, 5, 4, 7, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 5], [4], [7], [3], [6]] = [1, 5, 2, 0, 4, 7, 3, 6] := rfl
  have step1 : afterEvent [[1], [0], [2], [5], [4, 7], [3, 6]] = [1, 0, 2, 5, 7, 4, 6, 3] := rfl
  have step2 : afterEvent [[1], [0, 2, 5], [4, 7], [3, 6]] = [1, 5, 2, 0, 7, 4, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked69, checked70, checked71, out72, List.append_assoc]

def out74 : List Schedule := [] ++ (out55.map ([[1], [0, 2, 4], [5], [3], [7], [6]] :: ·) ++
  out72.map ([[1], [0], [2], [4, 5], [3, 7], [6]] :: ·) ++
  out73.map ([[1], [0, 2, 4, 5], [3, 7], [6]] :: ·) ++ [])

theorem checked74 : fastSearch 2 12 [1, 0, 2, 4, 5, 3, 7, 6] = out74 := by
  rewrite [fastSearch_step, next74]
  have terminal : [1, 0, 2, 4, 5, 3, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 4], [5], [3], [7], [6]] = [1, 4, 2, 0, 5, 3, 7, 6] := rfl
  have step1 : afterEvent [[1], [0], [2], [4, 5], [3, 7], [6]] = [1, 0, 2, 5, 4, 7, 3, 6] := rfl
  have step2 : afterEvent [[1], [0, 2, 4, 5], [3, 7], [6]] = [1, 5, 4, 2, 0, 7, 3, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked55, checked72, checked73, out74, List.append_assoc]

def out78 : List Schedule := [] ++ (out75.map ([[1, 4], [2], [0, 5], [3], [7], [6]] :: ·) ++
  out76.map ([[1, 4], [2], [0], [5], [3, 7], [6]] :: ·) ++
  out77.map ([[1], [4], [2], [0, 5], [3, 7], [6]] :: ·) ++ [])

theorem checked78 : fastSearch 2 12 [1, 4, 2, 0, 5, 3, 7, 6] = out78 := by
  rewrite [fastSearch_step, next78]
  have terminal : [1, 4, 2, 0, 5, 3, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 4], [2], [0, 5], [3], [7], [6]] = [4, 1, 2, 5, 0, 3, 7, 6] := rfl
  have step1 : afterEvent [[1, 4], [2], [0], [5], [3, 7], [6]] = [4, 1, 2, 0, 5, 7, 3, 6] := rfl
  have step2 : afterEvent [[1], [4], [2], [0, 5], [3, 7], [6]] = [1, 4, 2, 5, 0, 7, 3, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked75, checked76, checked77, out78, List.append_assoc]

def out86 : List Schedule := [] ++ (out60.map ([[1], [0, 2, 4], [3], [5], [6], [7]] :: ·) ++
  out61.map ([[1], [0], [2], [4], [3, 5, 6], [7]] :: ·) ++
  out66.map ([[1], [0, 2], [4], [3, 5, 6], [7]] :: ·) ++
  out67.map ([[1], [0], [2, 4], [3, 5, 6], [7]] :: ·) ++
  out68.map ([[1], [0, 2, 4], [3, 5, 6], [7]] :: ·) ++
  out74.map ([[1], [0], [2], [4], [3, 5], [6, 7]] :: ·) ++
  out78.map ([[1], [0, 2, 4], [3, 5], [6, 7]] :: ·) ++
  out79.map ([[1], [0], [2], [4], [3], [5, 6, 7]] :: ·) ++
  out80.map ([[1], [0, 2], [4], [3], [5, 6, 7]] :: ·) ++
  out81.map ([[1], [0], [2, 4], [3], [5, 6, 7]] :: ·) ++
  out82.map ([[1], [0, 2, 4], [3], [5, 6, 7]] :: ·) ++
  out83.map ([[1], [0, 2], [4], [3, 5, 6, 7]] :: ·) ++
  out84.map ([[1], [0], [2, 4], [3, 5, 6, 7]] :: ·) ++
  out85.map ([[1], [0, 2, 4], [3, 5, 6, 7]] :: ·) ++ [])

theorem checked86 : fastSearch 2 13 [1, 0, 2, 4, 3, 5, 6, 7] = out86 := by
  rewrite [fastSearch_step, next86]
  have terminal : [1, 0, 2, 4, 3, 5, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 4], [3], [5], [6], [7]] = [1, 4, 2, 0, 3, 5, 6, 7] := rfl
  have step1 : afterEvent [[1], [0], [2], [4], [3, 5, 6], [7]] = [1, 0, 2, 4, 6, 5, 3, 7] := rfl
  have step2 : afterEvent [[1], [0, 2], [4], [3, 5, 6], [7]] = [1, 2, 0, 4, 6, 5, 3, 7] := rfl
  have step3 : afterEvent [[1], [0], [2, 4], [3, 5, 6], [7]] = [1, 0, 4, 2, 6, 5, 3, 7] := rfl
  have step4 : afterEvent [[1], [0, 2, 4], [3, 5, 6], [7]] = [1, 4, 2, 0, 6, 5, 3, 7] := rfl
  have step5 : afterEvent [[1], [0], [2], [4], [3, 5], [6, 7]] = [1, 0, 2, 4, 5, 3, 7, 6] := rfl
  have step6 : afterEvent [[1], [0, 2, 4], [3, 5], [6, 7]] = [1, 4, 2, 0, 5, 3, 7, 6] := rfl
  have step7 : afterEvent [[1], [0], [2], [4], [3], [5, 6, 7]] = [1, 0, 2, 4, 3, 7, 6, 5] := rfl
  have step8 : afterEvent [[1], [0, 2], [4], [3], [5, 6, 7]] = [1, 2, 0, 4, 3, 7, 6, 5] := rfl
  have step9 : afterEvent [[1], [0], [2, 4], [3], [5, 6, 7]] = [1, 0, 4, 2, 3, 7, 6, 5] := rfl
  have step10 : afterEvent [[1], [0, 2, 4], [3], [5, 6, 7]] = [1, 4, 2, 0, 3, 7, 6, 5] := rfl
  have step11 : afterEvent [[1], [0, 2], [4], [3, 5, 6, 7]] = [1, 2, 0, 4, 7, 6, 5, 3] := rfl
  have step12 : afterEvent [[1], [0], [2, 4], [3, 5, 6, 7]] = [1, 0, 4, 2, 7, 6, 5, 3] := rfl
  have step13 : afterEvent [[1], [0, 2, 4], [3, 5, 6, 7]] = [1, 4, 2, 0, 7, 6, 5, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]
  simp only [checked60, checked61, checked66, checked67, checked68, checked74, checked78, checked79, checked80, checked81, checked82, checked83, checked84, checked85, out86, List.append_assoc]

def out95 : List Schedule := [] ++ (out88.map ([[1, 3], [2], [0, 5], [4], [6], [7]] :: ·) ++
  out89.map ([[1, 3], [2], [0], [5], [4, 6], [7]] :: ·) ++
  out90.map ([[1], [3], [2], [0, 5], [4, 6], [7]] :: ·) ++
  out91.map ([[1, 3], [2], [0], [5], [4], [6, 7]] :: ·) ++
  out92.map ([[1], [3], [2], [0, 5], [4], [6, 7]] :: ·) ++
  out93.map ([[1], [3], [2], [0], [5], [4, 6, 7]] :: ·) ++
  out94.map ([[1, 3], [2], [0, 5], [4, 6, 7]] :: ·) ++ [])

theorem checked95 : fastSearch 2 12 [1, 3, 2, 0, 5, 4, 6, 7] = out95 := by
  rewrite [fastSearch_step, next95]
  have terminal : [1, 3, 2, 0, 5, 4, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [2], [0, 5], [4], [6], [7]] = [3, 1, 2, 5, 0, 4, 6, 7] := rfl
  have step1 : afterEvent [[1, 3], [2], [0], [5], [4, 6], [7]] = [3, 1, 2, 0, 5, 6, 4, 7] := rfl
  have step2 : afterEvent [[1], [3], [2], [0, 5], [4, 6], [7]] = [1, 3, 2, 5, 0, 6, 4, 7] := rfl
  have step3 : afterEvent [[1, 3], [2], [0], [5], [4], [6, 7]] = [3, 1, 2, 0, 5, 4, 7, 6] := rfl
  have step4 : afterEvent [[1], [3], [2], [0, 5], [4], [6, 7]] = [1, 3, 2, 5, 0, 4, 7, 6] := rfl
  have step5 : afterEvent [[1], [3], [2], [0], [5], [4, 6, 7]] = [1, 3, 2, 0, 5, 7, 6, 4] := rfl
  have step6 : afterEvent [[1, 3], [2], [0, 5], [4, 6, 7]] = [3, 1, 2, 5, 0, 7, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked88, checked89, checked90, checked91, checked92, checked93, checked94, out95, List.append_assoc]

def out103 : List Schedule := [] ++ (out96.map ([[1, 5], [2], [0, 3], [6], [4], [7]] :: ·) ++
  out97.map ([[1, 5], [2], [0], [3, 6], [4], [7]] :: ·) ++
  out98.map ([[1], [5], [2], [0, 3, 6], [4], [7]] :: ·) ++
  out99.map ([[1, 5], [2], [0], [3], [6], [4, 7]] :: ·) ++
  out100.map ([[1], [5], [2], [0, 3], [6], [4, 7]] :: ·) ++
  out101.map ([[1], [5], [2], [0], [3, 6], [4, 7]] :: ·) ++
  out102.map ([[1, 5], [2], [0, 3, 6], [4, 7]] :: ·) ++ [])

theorem checked103 : fastSearch 2 11 [1, 5, 2, 0, 3, 6, 4, 7] = out103 := by
  rewrite [fastSearch_step, next103]
  have terminal : [1, 5, 2, 0, 3, 6, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 5], [2], [0, 3], [6], [4], [7]] = [5, 1, 2, 3, 0, 6, 4, 7] := rfl
  have step1 : afterEvent [[1, 5], [2], [0], [3, 6], [4], [7]] = [5, 1, 2, 0, 6, 3, 4, 7] := rfl
  have step2 : afterEvent [[1], [5], [2], [0, 3, 6], [4], [7]] = [1, 5, 2, 6, 3, 0, 4, 7] := rfl
  have step3 : afterEvent [[1, 5], [2], [0], [3], [6], [4, 7]] = [5, 1, 2, 0, 3, 6, 7, 4] := rfl
  have step4 : afterEvent [[1], [5], [2], [0, 3], [6], [4, 7]] = [1, 5, 2, 3, 0, 6, 7, 4] := rfl
  have step5 : afterEvent [[1], [5], [2], [0], [3, 6], [4, 7]] = [1, 5, 2, 0, 6, 3, 7, 4] := rfl
  have step6 : afterEvent [[1, 5], [2], [0, 3, 6], [4, 7]] = [5, 1, 2, 6, 3, 0, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked96, checked97, checked98, checked99, checked100, checked101, checked102, out103, List.append_assoc]

def out106 : List Schedule := [] ++ (out101.map ([[1], [0, 2, 5], [6], [3], [7], [4]] :: ·) ++
  out104.map ([[1], [0], [2], [5, 6], [3, 7], [4]] :: ·) ++
  out105.map ([[1], [0, 2, 5, 6], [3, 7], [4]] :: ·) ++ [])

theorem checked106 : fastSearch 2 11 [1, 0, 2, 5, 6, 3, 7, 4] = out106 := by
  rewrite [fastSearch_step, next106]
  have terminal : [1, 0, 2, 5, 6, 3, 7, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 5], [6], [3], [7], [4]] = [1, 5, 2, 0, 6, 3, 7, 4] := rfl
  have step1 : afterEvent [[1], [0], [2], [5, 6], [3, 7], [4]] = [1, 0, 2, 6, 5, 7, 3, 4] := rfl
  have step2 : afterEvent [[1], [0, 2, 5, 6], [3, 7], [4]] = [1, 6, 5, 2, 0, 7, 3, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked101, checked104, checked105, out106, List.append_assoc]

def out108 : List Schedule := [] ++ (out103.map ([[1], [0, 2, 5], [3], [6], [4], [7]] :: ·) ++
  out106.map ([[1], [0], [2], [5], [3, 6], [4, 7]] :: ·) ++
  out107.map ([[1], [0, 2, 5], [3, 6], [4, 7]] :: ·) ++ [])

theorem checked108 : fastSearch 2 12 [1, 0, 2, 5, 3, 6, 4, 7] = out108 := by
  rewrite [fastSearch_step, next108]
  have terminal : [1, 0, 2, 5, 3, 6, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 5], [3], [6], [4], [7]] = [1, 5, 2, 0, 3, 6, 4, 7] := rfl
  have step1 : afterEvent [[1], [0], [2], [5], [3, 6], [4, 7]] = [1, 0, 2, 5, 6, 3, 7, 4] := rfl
  have step2 : afterEvent [[1], [0, 2, 5], [3, 6], [4, 7]] = [1, 5, 2, 0, 6, 3, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked103, checked106, checked107, out108, List.append_assoc]

def out116 : List Schedule := [] ++ (out110.map ([[1, 5], [2], [0, 3], [4], [7], [6]] :: ·) ++
  out111.map ([[1, 5], [2], [0], [3, 4], [7], [6]] :: ·) ++
  out112.map ([[1], [5], [2], [0, 3, 4], [7], [6]] :: ·) ++
  out113.map ([[1, 5], [2], [0], [3], [4, 7], [6]] :: ·) ++
  out114.map ([[1], [5], [2], [0, 3], [4, 7], [6]] :: ·) ++
  out115.map ([[1], [5], [2], [0], [3, 4, 7], [6]] :: ·) ++ [])

theorem checked116 : fastSearch 2 11 [1, 5, 2, 0, 3, 4, 7, 6] = out116 := by
  rewrite [fastSearch_step, next116]
  have terminal : [1, 5, 2, 0, 3, 4, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 5], [2], [0, 3], [4], [7], [6]] = [5, 1, 2, 3, 0, 4, 7, 6] := rfl
  have step1 : afterEvent [[1, 5], [2], [0], [3, 4], [7], [6]] = [5, 1, 2, 0, 4, 3, 7, 6] := rfl
  have step2 : afterEvent [[1], [5], [2], [0, 3, 4], [7], [6]] = [1, 5, 2, 4, 3, 0, 7, 6] := rfl
  have step3 : afterEvent [[1, 5], [2], [0], [3], [4, 7], [6]] = [5, 1, 2, 0, 3, 7, 4, 6] := rfl
  have step4 : afterEvent [[1], [5], [2], [0, 3], [4, 7], [6]] = [1, 5, 2, 3, 0, 7, 4, 6] := rfl
  have step5 : afterEvent [[1], [5], [2], [0], [3, 4, 7], [6]] = [1, 5, 2, 0, 7, 4, 3, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5]
  simp only [checked110, checked111, checked112, checked113, checked114, checked115, out116, List.append_assoc]

def out121 : List Schedule := [] ++ (out116.map ([[1], [0, 2, 5], [3], [4], [7], [6]] :: ·) ++
  out117.map ([[1], [0], [2], [5], [3, 4, 7], [6]] :: ·) ++
  out118.map ([[1], [0, 2], [5], [3, 4, 7], [6]] :: ·) ++
  out119.map ([[1], [0], [2, 5], [3, 4, 7], [6]] :: ·) ++
  out120.map ([[1], [0, 2, 5], [3, 4, 7], [6]] :: ·) ++ [])

theorem checked121 : fastSearch 2 12 [1, 0, 2, 5, 3, 4, 7, 6] = out121 := by
  rewrite [fastSearch_step, next121]
  have terminal : [1, 0, 2, 5, 3, 4, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 5], [3], [4], [7], [6]] = [1, 5, 2, 0, 3, 4, 7, 6] := rfl
  have step1 : afterEvent [[1], [0], [2], [5], [3, 4, 7], [6]] = [1, 0, 2, 5, 7, 4, 3, 6] := rfl
  have step2 : afterEvent [[1], [0, 2], [5], [3, 4, 7], [6]] = [1, 2, 0, 5, 7, 4, 3, 6] := rfl
  have step3 : afterEvent [[1], [0], [2, 5], [3, 4, 7], [6]] = [1, 0, 5, 2, 7, 4, 3, 6] := rfl
  have step4 : afterEvent [[1], [0, 2, 5], [3, 4, 7], [6]] = [1, 5, 2, 0, 7, 4, 3, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4]
  simp only [checked116, checked117, checked118, checked119, checked120, out121, List.append_assoc]

def out129 : List Schedule := [] ++ (out95.map ([[1], [0, 2, 3], [5], [4], [6], [7]] :: ·) ++
  out108.map ([[1], [0], [2], [3, 5], [4, 6], [7]] :: ·) ++
  out109.map ([[1], [0, 2, 3, 5], [4, 6], [7]] :: ·) ++
  out121.map ([[1], [0], [2], [3, 5], [4], [6, 7]] :: ·) ++
  out122.map ([[1], [0, 2, 3, 5], [4], [6, 7]] :: ·) ++
  out123.map ([[1], [0], [2], [3], [5], [4, 6, 7]] :: ·) ++
  out124.map ([[1], [0, 2], [3], [5], [4, 6, 7]] :: ·) ++
  out125.map ([[1], [0], [2, 3], [5], [4, 6, 7]] :: ·) ++
  out126.map ([[1], [0, 2, 3], [5], [4, 6, 7]] :: ·) ++
  out127.map ([[1], [0], [2, 3, 5], [4, 6, 7]] :: ·) ++
  out128.map ([[1], [0, 2, 3, 5], [4, 6, 7]] :: ·) ++ [])

theorem checked129 : fastSearch 2 13 [1, 0, 2, 3, 5, 4, 6, 7] = out129 := by
  rewrite [fastSearch_step, next129]
  have terminal : [1, 0, 2, 3, 5, 4, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 3], [5], [4], [6], [7]] = [1, 3, 2, 0, 5, 4, 6, 7] := rfl
  have step1 : afterEvent [[1], [0], [2], [3, 5], [4, 6], [7]] = [1, 0, 2, 5, 3, 6, 4, 7] := rfl
  have step2 : afterEvent [[1], [0, 2, 3, 5], [4, 6], [7]] = [1, 5, 3, 2, 0, 6, 4, 7] := rfl
  have step3 : afterEvent [[1], [0], [2], [3, 5], [4], [6, 7]] = [1, 0, 2, 5, 3, 4, 7, 6] := rfl
  have step4 : afterEvent [[1], [0, 2, 3, 5], [4], [6, 7]] = [1, 5, 3, 2, 0, 4, 7, 6] := rfl
  have step5 : afterEvent [[1], [0], [2], [3], [5], [4, 6, 7]] = [1, 0, 2, 3, 5, 7, 6, 4] := rfl
  have step6 : afterEvent [[1], [0, 2], [3], [5], [4, 6, 7]] = [1, 2, 0, 3, 5, 7, 6, 4] := rfl
  have step7 : afterEvent [[1], [0], [2, 3], [5], [4, 6, 7]] = [1, 0, 3, 2, 5, 7, 6, 4] := rfl
  have step8 : afterEvent [[1], [0, 2, 3], [5], [4, 6, 7]] = [1, 3, 2, 0, 5, 7, 6, 4] := rfl
  have step9 : afterEvent [[1], [0], [2, 3, 5], [4, 6, 7]] = [1, 0, 5, 3, 2, 7, 6, 4] := rfl
  have step10 : afterEvent [[1], [0, 2, 3, 5], [4, 6, 7]] = [1, 5, 3, 2, 0, 7, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked95, checked108, checked109, checked121, checked122, checked123, checked124, checked125, checked126, checked127, checked128, out129, List.append_assoc]

def out138 : List Schedule := [] ++ (out131.map ([[0, 5], [2], [1, 4], [3], [6], [7]] :: ·) ++
  out132.map ([[0, 5], [2], [1], [4], [3, 6], [7]] :: ·) ++
  out133.map ([[0], [5], [2], [1, 4], [3, 6], [7]] :: ·) ++
  out134.map ([[0, 5], [2], [1], [4], [3], [6, 7]] :: ·) ++
  out135.map ([[0], [5], [2], [1, 4], [3], [6, 7]] :: ·) ++
  out136.map ([[0], [5], [2], [1], [4], [3, 6, 7]] :: ·) ++
  out137.map ([[0, 5], [2], [1, 4], [3, 6, 7]] :: ·) ++ [])

theorem checked138 : fastSearch 2 12 [0, 5, 2, 1, 4, 3, 6, 7] = out138 := by
  rewrite [fastSearch_step, next138]
  have terminal : [0, 5, 2, 1, 4, 3, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 5], [2], [1, 4], [3], [6], [7]] = [5, 0, 2, 4, 1, 3, 6, 7] := rfl
  have step1 : afterEvent [[0, 5], [2], [1], [4], [3, 6], [7]] = [5, 0, 2, 1, 4, 6, 3, 7] := rfl
  have step2 : afterEvent [[0], [5], [2], [1, 4], [3, 6], [7]] = [0, 5, 2, 4, 1, 6, 3, 7] := rfl
  have step3 : afterEvent [[0, 5], [2], [1], [4], [3], [6, 7]] = [5, 0, 2, 1, 4, 3, 7, 6] := rfl
  have step4 : afterEvent [[0], [5], [2], [1, 4], [3], [6, 7]] = [0, 5, 2, 4, 1, 3, 7, 6] := rfl
  have step5 : afterEvent [[0], [5], [2], [1], [4], [3, 6, 7]] = [0, 5, 2, 1, 4, 7, 6, 3] := rfl
  have step6 : afterEvent [[0, 5], [2], [1, 4], [3, 6, 7]] = [5, 0, 2, 4, 1, 7, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked131, checked132, checked133, checked134, checked135, checked136, checked137, out138, List.append_assoc]

def out142 : List Schedule := [] ++ (out139.map ([[1], [0, 2, 5], [4], [6], [3], [7]] :: ·) ++
  out140.map ([[1], [0], [2], [5], [4, 6], [3, 7]] :: ·) ++
  out141.map ([[1], [0, 2, 5], [4, 6], [3, 7]] :: ·) ++ [])

theorem checked142 : fastSearch 2 12 [1, 0, 2, 5, 4, 6, 3, 7] = out142 := by
  rewrite [fastSearch_step, next142]
  have terminal : [1, 0, 2, 5, 4, 6, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 5], [4], [6], [3], [7]] = [1, 5, 2, 0, 4, 6, 3, 7] := rfl
  have step1 : afterEvent [[1], [0], [2], [5], [4, 6], [3, 7]] = [1, 0, 2, 5, 6, 4, 7, 3] := rfl
  have step2 : afterEvent [[1], [0, 2, 5], [4, 6], [3, 7]] = [1, 5, 2, 0, 6, 4, 7, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked139, checked140, checked141, out142, List.append_assoc]

def out152 : List Schedule := [] ++ (out138.map ([[0], [1, 2, 5], [4], [3], [6], [7]] :: ·) ++
  out142.map ([[0, 1], [2], [5], [4], [3, 6], [7]] :: ·) ++
  out143.map ([[0, 1, 2, 5], [4], [3, 6], [7]] :: ·) ++
  out144.map ([[0, 1], [2], [5], [4], [3], [6, 7]] :: ·) ++
  out145.map ([[0, 1, 2, 5], [4], [3], [6, 7]] :: ·) ++
  out146.map ([[0], [1], [2], [5], [4], [3, 6, 7]] :: ·) ++
  out147.map ([[0], [1, 2], [5], [4], [3, 6, 7]] :: ·) ++
  out148.map ([[0, 1, 2], [5], [4], [3, 6, 7]] :: ·) ++
  out149.map ([[0], [1], [2, 5], [4], [3, 6, 7]] :: ·) ++
  out150.map ([[0], [1, 2, 5], [4], [3, 6, 7]] :: ·) ++
  out151.map ([[0, 1, 2, 5], [4], [3, 6, 7]] :: ·) ++ [])

theorem checked152 : fastSearch 2 13 [0, 1, 2, 5, 4, 3, 6, 7] = out152 := by
  rewrite [fastSearch_step, next152]
  have terminal : [0, 1, 2, 5, 4, 3, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [1, 2, 5], [4], [3], [6], [7]] = [0, 5, 2, 1, 4, 3, 6, 7] := rfl
  have step1 : afterEvent [[0, 1], [2], [5], [4], [3, 6], [7]] = [1, 0, 2, 5, 4, 6, 3, 7] := rfl
  have step2 : afterEvent [[0, 1, 2, 5], [4], [3, 6], [7]] = [5, 2, 1, 0, 4, 6, 3, 7] := rfl
  have step3 : afterEvent [[0, 1], [2], [5], [4], [3], [6, 7]] = [1, 0, 2, 5, 4, 3, 7, 6] := rfl
  have step4 : afterEvent [[0, 1, 2, 5], [4], [3], [6, 7]] = [5, 2, 1, 0, 4, 3, 7, 6] := rfl
  have step5 : afterEvent [[0], [1], [2], [5], [4], [3, 6, 7]] = [0, 1, 2, 5, 4, 7, 6, 3] := rfl
  have step6 : afterEvent [[0], [1, 2], [5], [4], [3, 6, 7]] = [0, 2, 1, 5, 4, 7, 6, 3] := rfl
  have step7 : afterEvent [[0, 1, 2], [5], [4], [3, 6, 7]] = [2, 1, 0, 5, 4, 7, 6, 3] := rfl
  have step8 : afterEvent [[0], [1], [2, 5], [4], [3, 6, 7]] = [0, 1, 5, 2, 4, 7, 6, 3] := rfl
  have step9 : afterEvent [[0], [1, 2, 5], [4], [3, 6, 7]] = [0, 5, 2, 1, 4, 7, 6, 3] := rfl
  have step10 : afterEvent [[0, 1, 2, 5], [4], [3, 6, 7]] = [5, 2, 1, 0, 4, 7, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked138, checked142, checked143, checked144, checked145, checked146, checked147, checked148, checked149, checked150, checked151, out152, List.append_assoc]

def out163 : List Schedule := [] ++ (out153.map ([[0, 2, 5], [1], [4], [6], [3], [7]] :: ·) ++
  out154.map ([[0], [2], [5], [1, 4, 6], [3], [7]] :: ·) ++
  out155.map ([[0, 2], [5], [1, 4, 6], [3], [7]] :: ·) ++
  out156.map ([[0], [2, 5], [1, 4, 6], [3], [7]] :: ·) ++
  out157.map ([[0, 2, 5], [1, 4, 6], [3], [7]] :: ·) ++
  out158.map ([[0], [2], [5], [1, 4], [6], [3, 7]] :: ·) ++
  out159.map ([[0, 2, 5], [1, 4], [6], [3, 7]] :: ·) ++
  out160.map ([[0], [2], [5], [1], [4, 6], [3, 7]] :: ·) ++
  out161.map ([[0, 2, 5], [1], [4, 6], [3, 7]] :: ·) ++
  out162.map ([[0, 2, 5], [1, 4, 6], [3, 7]] :: ·) ++ [])

theorem checked163 : fastSearch 2 12 [0, 2, 5, 1, 4, 6, 3, 7] = out163 := by
  rewrite [fastSearch_step, next163]
  have terminal : [0, 2, 5, 1, 4, 6, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 5], [1], [4], [6], [3], [7]] = [5, 2, 0, 1, 4, 6, 3, 7] := rfl
  have step1 : afterEvent [[0], [2], [5], [1, 4, 6], [3], [7]] = [0, 2, 5, 6, 4, 1, 3, 7] := rfl
  have step2 : afterEvent [[0, 2], [5], [1, 4, 6], [3], [7]] = [2, 0, 5, 6, 4, 1, 3, 7] := rfl
  have step3 : afterEvent [[0], [2, 5], [1, 4, 6], [3], [7]] = [0, 5, 2, 6, 4, 1, 3, 7] := rfl
  have step4 : afterEvent [[0, 2, 5], [1, 4, 6], [3], [7]] = [5, 2, 0, 6, 4, 1, 3, 7] := rfl
  have step5 : afterEvent [[0], [2], [5], [1, 4], [6], [3, 7]] = [0, 2, 5, 4, 1, 6, 7, 3] := rfl
  have step6 : afterEvent [[0, 2, 5], [1, 4], [6], [3, 7]] = [5, 2, 0, 4, 1, 6, 7, 3] := rfl
  have step7 : afterEvent [[0], [2], [5], [1], [4, 6], [3, 7]] = [0, 2, 5, 1, 6, 4, 7, 3] := rfl
  have step8 : afterEvent [[0, 2, 5], [1], [4, 6], [3, 7]] = [5, 2, 0, 1, 6, 4, 7, 3] := rfl
  have step9 : afterEvent [[0, 2, 5], [1, 4, 6], [3, 7]] = [5, 2, 0, 6, 4, 1, 7, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked153, checked154, checked155, checked156, checked157, checked158, checked159, checked160, checked161, checked162, out163, List.append_assoc]

def out166 : List Schedule := [] ++ (out163.map ([[0], [2], [1, 5], [4], [3, 6], [7]] :: ·) ++
  out164.map ([[0], [2], [1, 5], [4], [3], [6, 7]] :: ·) ++
  out147.map ([[0], [2], [1], [5], [4], [3, 6, 7]] :: ·) ++
  out165.map ([[0, 2], [1], [5], [4], [3, 6, 7]] :: ·) ++ [])

theorem checked166 : fastSearch 2 13 [0, 2, 1, 5, 4, 3, 6, 7] = out166 := by
  rewrite [fastSearch_step, next166]
  have terminal : [0, 2, 1, 5, 4, 3, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [2], [1, 5], [4], [3, 6], [7]] = [0, 2, 5, 1, 4, 6, 3, 7] := rfl
  have step1 : afterEvent [[0], [2], [1, 5], [4], [3], [6, 7]] = [0, 2, 5, 1, 4, 3, 7, 6] := rfl
  have step2 : afterEvent [[0], [2], [1], [5], [4], [3, 6, 7]] = [0, 2, 1, 5, 4, 7, 6, 3] := rfl
  have step3 : afterEvent [[0, 2], [1], [5], [4], [3, 6, 7]] = [2, 0, 1, 5, 4, 7, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked163, checked164, checked147, checked165, out166, List.append_assoc]

def out174 : List Schedule := [] ++ (out167.map ([[2], [1, 5], [0, 4], [6], [3], [7]] :: ·) ++
  out168.map ([[2], [1, 5], [0], [4, 6], [3], [7]] :: ·) ++
  out169.map ([[2], [1], [5], [0, 4, 6], [3], [7]] :: ·) ++
  out170.map ([[2], [1, 5], [0], [4], [6], [3, 7]] :: ·) ++
  out171.map ([[2], [1], [5], [0, 4], [6], [3, 7]] :: ·) ++
  out172.map ([[2], [1], [5], [0], [4, 6], [3, 7]] :: ·) ++
  out173.map ([[2], [1, 5], [0, 4, 6], [3, 7]] :: ·) ++ [])

theorem checked174 : fastSearch 2 12 [2, 1, 5, 0, 4, 6, 3, 7] = out174 := by
  rewrite [fastSearch_step, next174]
  have terminal : [2, 1, 5, 0, 4, 6, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 5], [0, 4], [6], [3], [7]] = [2, 5, 1, 4, 0, 6, 3, 7] := rfl
  have step1 : afterEvent [[2], [1, 5], [0], [4, 6], [3], [7]] = [2, 5, 1, 0, 6, 4, 3, 7] := rfl
  have step2 : afterEvent [[2], [1], [5], [0, 4, 6], [3], [7]] = [2, 1, 5, 6, 4, 0, 3, 7] := rfl
  have step3 : afterEvent [[2], [1, 5], [0], [4], [6], [3, 7]] = [2, 5, 1, 0, 4, 6, 7, 3] := rfl
  have step4 : afterEvent [[2], [1], [5], [0, 4], [6], [3, 7]] = [2, 1, 5, 4, 0, 6, 7, 3] := rfl
  have step5 : afterEvent [[2], [1], [5], [0], [4, 6], [3, 7]] = [2, 1, 5, 0, 6, 4, 7, 3] := rfl
  have step6 : afterEvent [[2], [1, 5], [0, 4, 6], [3, 7]] = [2, 5, 1, 6, 4, 0, 7, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked167, checked168, checked169, checked170, checked171, checked172, checked173, out174, List.append_assoc]

def out178 : List Schedule := [] ++ (out175.map ([[2], [1, 5], [0, 4], [3], [7], [6]] :: ·) ++
  out176.map ([[2], [1, 5], [0], [4], [3, 7], [6]] :: ·) ++
  out177.map ([[2], [1], [5], [0, 4], [3, 7], [6]] :: ·) ++ [])

theorem checked178 : fastSearch 2 12 [2, 1, 5, 0, 4, 3, 7, 6] = out178 := by
  rewrite [fastSearch_step, next178]
  have terminal : [2, 1, 5, 0, 4, 3, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 5], [0, 4], [3], [7], [6]] = [2, 5, 1, 4, 0, 3, 7, 6] := rfl
  have step1 : afterEvent [[2], [1, 5], [0], [4], [3, 7], [6]] = [2, 5, 1, 0, 4, 7, 3, 6] := rfl
  have step2 : afterEvent [[2], [1], [5], [0, 4], [3, 7], [6]] = [2, 1, 5, 4, 0, 7, 3, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked175, checked176, checked177, out178, List.append_assoc]

def out179 : List Schedule := [] ++ (out174.map ([[2], [1], [0, 5], [4], [3, 6], [7]] :: ·) ++
  out178.map ([[2], [1], [0, 5], [4], [3], [6, 7]] :: ·) ++
  out148.map ([[2], [1], [0], [5], [4], [3, 6, 7]] :: ·) ++ [])

theorem checked179 : fastSearch 2 13 [2, 1, 0, 5, 4, 3, 6, 7] = out179 := by
  rewrite [fastSearch_step, next179]
  have terminal : [2, 1, 0, 5, 4, 3, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0, 5], [4], [3, 6], [7]] = [2, 1, 5, 0, 4, 6, 3, 7] := rfl
  have step1 : afterEvent [[2], [1], [0, 5], [4], [3], [6, 7]] = [2, 1, 5, 0, 4, 3, 7, 6] := rfl
  have step2 : afterEvent [[2], [1], [0], [5], [4], [3, 6, 7]] = [2, 1, 0, 5, 4, 7, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked174, checked178, checked148, out179, List.append_assoc]

def out190 : List Schedule := [] ++ (out183.map ([[1, 3], [2], [0, 4], [6], [5], [7]] :: ·) ++
  out184.map ([[1, 3], [2], [0], [4, 6], [5], [7]] :: ·) ++
  out185.map ([[1], [3], [2], [0, 4, 6], [5], [7]] :: ·) ++
  out186.map ([[1, 3], [2], [0], [4], [6], [5, 7]] :: ·) ++
  out187.map ([[1], [3], [2], [0, 4], [6], [5, 7]] :: ·) ++
  out188.map ([[1], [3], [2], [0], [4, 6], [5, 7]] :: ·) ++
  out189.map ([[1, 3], [2], [0, 4, 6], [5, 7]] :: ·) ++ [])

theorem checked190 : fastSearch 2 12 [1, 3, 2, 0, 4, 6, 5, 7] = out190 := by
  rewrite [fastSearch_step, next190]
  have terminal : [1, 3, 2, 0, 4, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [2], [0, 4], [6], [5], [7]] = [3, 1, 2, 4, 0, 6, 5, 7] := rfl
  have step1 : afterEvent [[1, 3], [2], [0], [4, 6], [5], [7]] = [3, 1, 2, 0, 6, 4, 5, 7] := rfl
  have step2 : afterEvent [[1], [3], [2], [0, 4, 6], [5], [7]] = [1, 3, 2, 6, 4, 0, 5, 7] := rfl
  have step3 : afterEvent [[1, 3], [2], [0], [4], [6], [5, 7]] = [3, 1, 2, 0, 4, 6, 7, 5] := rfl
  have step4 : afterEvent [[1], [3], [2], [0, 4], [6], [5, 7]] = [1, 3, 2, 4, 0, 6, 7, 5] := rfl
  have step5 : afterEvent [[1], [3], [2], [0], [4, 6], [5, 7]] = [1, 3, 2, 0, 6, 4, 7, 5] := rfl
  have step6 : afterEvent [[1, 3], [2], [0, 4, 6], [5, 7]] = [3, 1, 2, 6, 4, 0, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked183, checked184, checked185, checked186, checked187, checked188, checked189, out190, List.append_assoc]

def out198 : List Schedule := [] ++ (out191.map ([[1, 6], [2], [0, 4], [3], [5], [7]] :: ·) ++
  out192.map ([[1, 6], [2], [0], [4], [3, 5], [7]] :: ·) ++
  out193.map ([[1], [6], [2], [0, 4], [3, 5], [7]] :: ·) ++
  out194.map ([[1, 6], [2], [0], [4], [3], [5, 7]] :: ·) ++
  out195.map ([[1], [6], [2], [0, 4], [3], [5, 7]] :: ·) ++
  out196.map ([[1], [6], [2], [0], [4], [3, 5, 7]] :: ·) ++
  out197.map ([[1, 6], [2], [0, 4], [3, 5, 7]] :: ·) ++ [])

theorem checked198 : fastSearch 2 11 [1, 6, 2, 0, 4, 3, 5, 7] = out198 := by
  rewrite [fastSearch_step, next198]
  have terminal : [1, 6, 2, 0, 4, 3, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 6], [2], [0, 4], [3], [5], [7]] = [6, 1, 2, 4, 0, 3, 5, 7] := rfl
  have step1 : afterEvent [[1, 6], [2], [0], [4], [3, 5], [7]] = [6, 1, 2, 0, 4, 5, 3, 7] := rfl
  have step2 : afterEvent [[1], [6], [2], [0, 4], [3, 5], [7]] = [1, 6, 2, 4, 0, 5, 3, 7] := rfl
  have step3 : afterEvent [[1, 6], [2], [0], [4], [3], [5, 7]] = [6, 1, 2, 0, 4, 3, 7, 5] := rfl
  have step4 : afterEvent [[1], [6], [2], [0, 4], [3], [5, 7]] = [1, 6, 2, 4, 0, 3, 7, 5] := rfl
  have step5 : afterEvent [[1], [6], [2], [0], [4], [3, 5, 7]] = [1, 6, 2, 0, 4, 7, 5, 3] := rfl
  have step6 : afterEvent [[1, 6], [2], [0, 4], [3, 5, 7]] = [6, 1, 2, 4, 0, 7, 5, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked191, checked192, checked193, checked194, checked195, checked196, checked197, out198, List.append_assoc]

def out203 : List Schedule := [] ++ (out198.map ([[1], [0, 2, 6], [4], [3], [5], [7]] :: ·) ++
  out199.map ([[1], [0], [2], [6], [4], [3, 5, 7]] :: ·) ++
  out200.map ([[1], [0, 2], [6], [4], [3, 5, 7]] :: ·) ++
  out201.map ([[1], [0], [2, 6], [4], [3, 5, 7]] :: ·) ++
  out202.map ([[1], [0, 2, 6], [4], [3, 5, 7]] :: ·) ++ [])

theorem checked203 : fastSearch 2 12 [1, 0, 2, 6, 4, 3, 5, 7] = out203 := by
  rewrite [fastSearch_step, next203]
  have terminal : [1, 0, 2, 6, 4, 3, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 6], [4], [3], [5], [7]] = [1, 6, 2, 0, 4, 3, 5, 7] := rfl
  have step1 : afterEvent [[1], [0], [2], [6], [4], [3, 5, 7]] = [1, 0, 2, 6, 4, 7, 5, 3] := rfl
  have step2 : afterEvent [[1], [0, 2], [6], [4], [3, 5, 7]] = [1, 2, 0, 6, 4, 7, 5, 3] := rfl
  have step3 : afterEvent [[1], [0], [2, 6], [4], [3, 5, 7]] = [1, 0, 6, 2, 4, 7, 5, 3] := rfl
  have step4 : afterEvent [[1], [0, 2, 6], [4], [3, 5, 7]] = [1, 6, 2, 0, 4, 7, 5, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4]
  simp only [checked198, checked199, checked200, checked201, checked202, out203, List.append_assoc]

def out207 : List Schedule := [] ++ (out204.map ([[1], [2], [0, 6], [4], [3, 5], [7]] :: ·) ++
  out205.map ([[1], [2], [0, 6], [4], [3], [5, 7]] :: ·) ++
  out200.map ([[1], [2], [0], [6], [4], [3, 5, 7]] :: ·) ++
  out206.map ([[1, 2], [0], [6], [4], [3, 5, 7]] :: ·) ++ [])

theorem checked207 : fastSearch 2 12 [1, 2, 0, 6, 4, 3, 5, 7] = out207 := by
  rewrite [fastSearch_step, next207]
  have terminal : [1, 2, 0, 6, 4, 3, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [2], [0, 6], [4], [3, 5], [7]] = [1, 2, 6, 0, 4, 5, 3, 7] := rfl
  have step1 : afterEvent [[1], [2], [0, 6], [4], [3], [5, 7]] = [1, 2, 6, 0, 4, 3, 7, 5] := rfl
  have step2 : afterEvent [[1], [2], [0], [6], [4], [3, 5, 7]] = [1, 2, 0, 6, 4, 7, 5, 3] := rfl
  have step3 : afterEvent [[1, 2], [0], [6], [4], [3, 5, 7]] = [2, 1, 0, 6, 4, 7, 5, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked204, checked205, checked200, checked206, out207, List.append_assoc]

def out214 : List Schedule := [] ++ (out209.map ([[1], [0, 2, 4], [3], [6], [7], [5]] :: ·) ++
  out210.map ([[1], [0], [2], [4], [3, 6, 7], [5]] :: ·) ++
  out211.map ([[1], [0, 2], [4], [3, 6, 7], [5]] :: ·) ++
  out212.map ([[1], [0], [2, 4], [3, 6, 7], [5]] :: ·) ++
  out213.map ([[1], [0, 2, 4], [3, 6, 7], [5]] :: ·) ++ [])

theorem checked214 : fastSearch 2 12 [1, 0, 2, 4, 3, 6, 7, 5] = out214 := by
  rewrite [fastSearch_step, next214]
  have terminal : [1, 0, 2, 4, 3, 6, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 4], [3], [6], [7], [5]] = [1, 4, 2, 0, 3, 6, 7, 5] := rfl
  have step1 : afterEvent [[1], [0], [2], [4], [3, 6, 7], [5]] = [1, 0, 2, 4, 7, 6, 3, 5] := rfl
  have step2 : afterEvent [[1], [0, 2], [4], [3, 6, 7], [5]] = [1, 2, 0, 4, 7, 6, 3, 5] := rfl
  have step3 : afterEvent [[1], [0], [2, 4], [3, 6, 7], [5]] = [1, 0, 4, 2, 7, 6, 3, 5] := rfl
  have step4 : afterEvent [[1], [0, 2, 4], [3, 6, 7], [5]] = [1, 4, 2, 0, 7, 6, 3, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4]
  simp only [checked209, checked210, checked211, checked212, checked213, out214, List.append_assoc]

def out223 : List Schedule := [] ++ (out216.map ([[1, 6], [2], [0, 3], [7], [4], [5]] :: ·) ++
  out217.map ([[1, 6], [2], [0], [3, 7], [4], [5]] :: ·) ++
  out218.map ([[1], [6], [2], [0, 3, 7], [4], [5]] :: ·) ++
  out219.map ([[1, 6], [2], [0], [3], [7], [4, 5]] :: ·) ++
  out220.map ([[1], [6], [2], [0, 3], [7], [4, 5]] :: ·) ++
  out221.map ([[1], [6], [2], [0], [3, 7], [4, 5]] :: ·) ++
  out222.map ([[1, 6], [2], [0, 3, 7], [4, 5]] :: ·) ++ [])

theorem checked223 : fastSearch 2 10 [1, 6, 2, 0, 3, 7, 4, 5] = out223 := by
  rewrite [fastSearch_step, next223]
  have terminal : [1, 6, 2, 0, 3, 7, 4, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 6], [2], [0, 3], [7], [4], [5]] = [6, 1, 2, 3, 0, 7, 4, 5] := rfl
  have step1 : afterEvent [[1, 6], [2], [0], [3, 7], [4], [5]] = [6, 1, 2, 0, 7, 3, 4, 5] := rfl
  have step2 : afterEvent [[1], [6], [2], [0, 3, 7], [4], [5]] = [1, 6, 2, 7, 3, 0, 4, 5] := rfl
  have step3 : afterEvent [[1, 6], [2], [0], [3], [7], [4, 5]] = [6, 1, 2, 0, 3, 7, 5, 4] := rfl
  have step4 : afterEvent [[1], [6], [2], [0, 3], [7], [4, 5]] = [1, 6, 2, 3, 0, 7, 5, 4] := rfl
  have step5 : afterEvent [[1], [6], [2], [0], [3, 7], [4, 5]] = [1, 6, 2, 0, 7, 3, 5, 4] := rfl
  have step6 : afterEvent [[1, 6], [2], [0, 3, 7], [4, 5]] = [6, 1, 2, 7, 3, 0, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked216, checked217, checked218, checked219, checked220, checked221, checked222, out223, List.append_assoc]

def out226 : List Schedule := [] ++ (out223.map ([[1], [0, 2, 6], [3], [7], [4], [5]] :: ·) ++
  out224.map ([[1], [0], [2], [6], [3, 7], [4, 5]] :: ·) ++
  out225.map ([[1], [0, 2, 6], [3, 7], [4, 5]] :: ·) ++ [])

theorem checked226 : fastSearch 2 11 [1, 0, 2, 6, 3, 7, 4, 5] = out226 := by
  rewrite [fastSearch_step, next226]
  have terminal : [1, 0, 2, 6, 3, 7, 4, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 6], [3], [7], [4], [5]] = [1, 6, 2, 0, 3, 7, 4, 5] := rfl
  have step1 : afterEvent [[1], [0], [2], [6], [3, 7], [4, 5]] = [1, 0, 2, 6, 7, 3, 5, 4] := rfl
  have step2 : afterEvent [[1], [0, 2, 6], [3, 7], [4, 5]] = [1, 6, 2, 0, 7, 3, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked223, checked224, checked225, out226, List.append_assoc]

def out228 : List Schedule := [] ++ (out188.map ([[1], [0, 2, 3], [6], [4], [7], [5]] :: ·) ++
  out226.map ([[1], [0], [2], [3, 6], [4, 7], [5]] :: ·) ++
  out227.map ([[1], [0, 2, 3, 6], [4, 7], [5]] :: ·) ++ [])

theorem checked228 : fastSearch 2 12 [1, 0, 2, 3, 6, 4, 7, 5] = out228 := by
  rewrite [fastSearch_step, next228]
  have terminal : [1, 0, 2, 3, 6, 4, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 3], [6], [4], [7], [5]] = [1, 3, 2, 0, 6, 4, 7, 5] := rfl
  have step1 : afterEvent [[1], [0], [2], [3, 6], [4, 7], [5]] = [1, 0, 2, 6, 3, 7, 4, 5] := rfl
  have step2 : afterEvent [[1], [0, 2, 3, 6], [4, 7], [5]] = [1, 6, 3, 2, 0, 7, 4, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked188, checked226, checked227, out228, List.append_assoc]

def out232 : List Schedule := [] ++ (out190.map ([[1], [0, 2, 3], [4], [6], [5], [7]] :: ·) ++
  out203.map ([[1], [0], [2], [3, 4, 6], [5], [7]] :: ·) ++
  out207.map ([[1], [0, 2], [3, 4, 6], [5], [7]] :: ·) ++
  out208.map ([[1], [0, 2, 3, 4, 6], [5], [7]] :: ·) ++
  out214.map ([[1], [0], [2], [3, 4], [6], [5, 7]] :: ·) ++
  out215.map ([[1], [0, 2, 3, 4], [6], [5, 7]] :: ·) ++
  out228.map ([[1], [0], [2], [3], [4, 6], [5, 7]] :: ·) ++
  out229.map ([[1], [0, 2, 3], [4, 6], [5, 7]] :: ·) ++
  out230.map ([[1], [0], [2, 3, 4, 6], [5, 7]] :: ·) ++
  out231.map ([[1], [0, 2, 3, 4, 6], [5, 7]] :: ·) ++ [])

theorem checked232 : fastSearch 2 13 [1, 0, 2, 3, 4, 6, 5, 7] = out232 := by
  rewrite [fastSearch_step, next232]
  have terminal : [1, 0, 2, 3, 4, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 3], [4], [6], [5], [7]] = [1, 3, 2, 0, 4, 6, 5, 7] := rfl
  have step1 : afterEvent [[1], [0], [2], [3, 4, 6], [5], [7]] = [1, 0, 2, 6, 4, 3, 5, 7] := rfl
  have step2 : afterEvent [[1], [0, 2], [3, 4, 6], [5], [7]] = [1, 2, 0, 6, 4, 3, 5, 7] := rfl
  have step3 : afterEvent [[1], [0, 2, 3, 4, 6], [5], [7]] = [1, 6, 4, 3, 2, 0, 5, 7] := rfl
  have step4 : afterEvent [[1], [0], [2], [3, 4], [6], [5, 7]] = [1, 0, 2, 4, 3, 6, 7, 5] := rfl
  have step5 : afterEvent [[1], [0, 2, 3, 4], [6], [5, 7]] = [1, 4, 3, 2, 0, 6, 7, 5] := rfl
  have step6 : afterEvent [[1], [0], [2], [3], [4, 6], [5, 7]] = [1, 0, 2, 3, 6, 4, 7, 5] := rfl
  have step7 : afterEvent [[1], [0, 2, 3], [4, 6], [5, 7]] = [1, 3, 2, 0, 6, 4, 7, 5] := rfl
  have step8 : afterEvent [[1], [0], [2, 3, 4, 6], [5, 7]] = [1, 0, 6, 4, 3, 2, 7, 5] := rfl
  have step9 : afterEvent [[1], [0, 2, 3, 4, 6], [5, 7]] = [1, 6, 4, 3, 2, 0, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked190, checked203, checked207, checked208, checked214, checked215, checked228, checked229, checked230, checked231, out232, List.append_assoc]

def out242 : List Schedule := [] ++ (out239.map ([[0, 4], [2], [1, 6], [3], [7], [5]] :: ·) ++
  out240.map ([[0, 4], [2], [1], [6], [3, 7], [5]] :: ·) ++
  out241.map ([[0], [4], [2], [1, 6], [3, 7], [5]] :: ·) ++ [])

theorem checked242 : fastSearch 2 11 [0, 4, 2, 1, 6, 3, 7, 5] = out242 := by
  rewrite [fastSearch_step, next242]
  have terminal : [0, 4, 2, 1, 6, 3, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 4], [2], [1, 6], [3], [7], [5]] = [4, 0, 2, 6, 1, 3, 7, 5] := rfl
  have step1 : afterEvent [[0, 4], [2], [1], [6], [3, 7], [5]] = [4, 0, 2, 1, 6, 7, 3, 5] := rfl
  have step2 : afterEvent [[0], [4], [2], [1, 6], [3, 7], [5]] = [0, 4, 2, 6, 1, 7, 3, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked239, checked240, checked241, out242, List.append_assoc]

def out244 : List Schedule := [] ++ (out234.map ([[0, 4], [2], [1, 3], [6], [5], [7]] :: ·) ++
  out235.map ([[0, 4], [2], [1], [3, 6], [5], [7]] :: ·) ++
  out236.map ([[0], [4], [2], [1, 3, 6], [5], [7]] :: ·) ++
  out237.map ([[0, 4], [2], [1], [3], [6], [5, 7]] :: ·) ++
  out238.map ([[0], [4], [2], [1, 3], [6], [5, 7]] :: ·) ++
  out242.map ([[0], [4], [2], [1], [3, 6], [5, 7]] :: ·) ++
  out243.map ([[0, 4], [2], [1, 3, 6], [5, 7]] :: ·) ++ [])

theorem checked244 : fastSearch 2 12 [0, 4, 2, 1, 3, 6, 5, 7] = out244 := by
  rewrite [fastSearch_step, next244]
  have terminal : [0, 4, 2, 1, 3, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 4], [2], [1, 3], [6], [5], [7]] = [4, 0, 2, 3, 1, 6, 5, 7] := rfl
  have step1 : afterEvent [[0, 4], [2], [1], [3, 6], [5], [7]] = [4, 0, 2, 1, 6, 3, 5, 7] := rfl
  have step2 : afterEvent [[0], [4], [2], [1, 3, 6], [5], [7]] = [0, 4, 2, 6, 3, 1, 5, 7] := rfl
  have step3 : afterEvent [[0, 4], [2], [1], [3], [6], [5, 7]] = [4, 0, 2, 1, 3, 6, 7, 5] := rfl
  have step4 : afterEvent [[0], [4], [2], [1, 3], [6], [5, 7]] = [0, 4, 2, 3, 1, 6, 7, 5] := rfl
  have step5 : afterEvent [[0], [4], [2], [1], [3, 6], [5, 7]] = [0, 4, 2, 1, 6, 3, 7, 5] := rfl
  have step6 : afterEvent [[0, 4], [2], [1, 3, 6], [5, 7]] = [4, 0, 2, 6, 3, 1, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked234, checked235, checked236, checked237, checked238, checked242, checked243, out244, List.append_assoc]

end MarkedDeterminantCoverage2
