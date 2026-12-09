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

def out252 : List Schedule := [] ++ (out245.map ([[1, 4], [2], [0, 6], [3], [5], [7]] :: ·) ++
  out246.map ([[1, 4], [2], [0], [6], [3, 5], [7]] :: ·) ++
  out247.map ([[1], [4], [2], [0, 6], [3, 5], [7]] :: ·) ++
  out248.map ([[1, 4], [2], [0], [6], [3], [5, 7]] :: ·) ++
  out249.map ([[1], [4], [2], [0, 6], [3], [5, 7]] :: ·) ++
  out250.map ([[1], [4], [2], [0], [6], [3, 5, 7]] :: ·) ++
  out251.map ([[1, 4], [2], [0, 6], [3, 5, 7]] :: ·) ++ [])

theorem checked252 : fastSearch 2 11 [1, 4, 2, 0, 6, 3, 5, 7] = out252 := by
  rewrite [fastSearch_step, next252]
  have terminal : [1, 4, 2, 0, 6, 3, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 4], [2], [0, 6], [3], [5], [7]] = [4, 1, 2, 6, 0, 3, 5, 7] := rfl
  have step1 : afterEvent [[1, 4], [2], [0], [6], [3, 5], [7]] = [4, 1, 2, 0, 6, 5, 3, 7] := rfl
  have step2 : afterEvent [[1], [4], [2], [0, 6], [3, 5], [7]] = [1, 4, 2, 6, 0, 5, 3, 7] := rfl
  have step3 : afterEvent [[1, 4], [2], [0], [6], [3], [5, 7]] = [4, 1, 2, 0, 6, 3, 7, 5] := rfl
  have step4 : afterEvent [[1], [4], [2], [0, 6], [3], [5, 7]] = [1, 4, 2, 6, 0, 3, 7, 5] := rfl
  have step5 : afterEvent [[1], [4], [2], [0], [6], [3, 5, 7]] = [1, 4, 2, 0, 6, 7, 5, 3] := rfl
  have step6 : afterEvent [[1, 4], [2], [0, 6], [3, 5, 7]] = [4, 1, 2, 6, 0, 7, 5, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked245, checked246, checked247, checked248, checked249, checked250, checked251, out252, List.append_assoc]

def out263 : List Schedule := [] ++ (out252.map ([[1], [0, 2, 4], [6], [3], [5], [7]] :: ·) ++
  out253.map ([[1], [0], [2], [4, 6], [3, 5], [7]] :: ·) ++
  out254.map ([[1], [0, 2, 4, 6], [3, 5], [7]] :: ·) ++
  out255.map ([[1], [0], [2], [4, 6], [3], [5, 7]] :: ·) ++
  out256.map ([[1], [0, 2, 4, 6], [3], [5, 7]] :: ·) ++
  out257.map ([[1], [0], [2], [4], [6], [3, 5, 7]] :: ·) ++
  out258.map ([[1], [0, 2], [4], [6], [3, 5, 7]] :: ·) ++
  out259.map ([[1], [0], [2, 4], [6], [3, 5, 7]] :: ·) ++
  out260.map ([[1], [0, 2, 4], [6], [3, 5, 7]] :: ·) ++
  out261.map ([[1], [0], [2, 4, 6], [3, 5, 7]] :: ·) ++
  out262.map ([[1], [0, 2, 4, 6], [3, 5, 7]] :: ·) ++ [])

theorem checked263 : fastSearch 2 12 [1, 0, 2, 4, 6, 3, 5, 7] = out263 := by
  rewrite [fastSearch_step, next263]
  have terminal : [1, 0, 2, 4, 6, 3, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 4], [6], [3], [5], [7]] = [1, 4, 2, 0, 6, 3, 5, 7] := rfl
  have step1 : afterEvent [[1], [0], [2], [4, 6], [3, 5], [7]] = [1, 0, 2, 6, 4, 5, 3, 7] := rfl
  have step2 : afterEvent [[1], [0, 2, 4, 6], [3, 5], [7]] = [1, 6, 4, 2, 0, 5, 3, 7] := rfl
  have step3 : afterEvent [[1], [0], [2], [4, 6], [3], [5, 7]] = [1, 0, 2, 6, 4, 3, 7, 5] := rfl
  have step4 : afterEvent [[1], [0, 2, 4, 6], [3], [5, 7]] = [1, 6, 4, 2, 0, 3, 7, 5] := rfl
  have step5 : afterEvent [[1], [0], [2], [4], [6], [3, 5, 7]] = [1, 0, 2, 4, 6, 7, 5, 3] := rfl
  have step6 : afterEvent [[1], [0, 2], [4], [6], [3, 5, 7]] = [1, 2, 0, 4, 6, 7, 5, 3] := rfl
  have step7 : afterEvent [[1], [0], [2, 4], [6], [3, 5, 7]] = [1, 0, 4, 2, 6, 7, 5, 3] := rfl
  have step8 : afterEvent [[1], [0, 2, 4], [6], [3, 5, 7]] = [1, 4, 2, 0, 6, 7, 5, 3] := rfl
  have step9 : afterEvent [[1], [0], [2, 4, 6], [3, 5, 7]] = [1, 0, 6, 4, 2, 7, 5, 3] := rfl
  have step10 : afterEvent [[1], [0, 2, 4, 6], [3, 5, 7]] = [1, 6, 4, 2, 0, 7, 5, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked252, checked253, checked254, checked255, checked256, checked257, checked258, checked259, checked260, checked261, checked262, out263, List.append_assoc]

def out279 : List Schedule := [] ++ (out269.map ([[0], [1, 2, 6], [4], [7], [3], [5]] :: ·) ++
  out270.map ([[0, 1], [2], [6], [4, 7], [3], [5]] :: ·) ++
  out271.map ([[0, 1, 2, 6], [4, 7], [3], [5]] :: ·) ++
  out272.map ([[0, 1], [2], [6], [4], [7], [3, 5]] :: ·) ++
  out273.map ([[0, 1, 2, 6], [4], [7], [3, 5]] :: ·) ++
  out274.map ([[0], [1], [2], [6], [4, 7], [3, 5]] :: ·) ++
  out275.map ([[0, 1, 2], [6], [4, 7], [3, 5]] :: ·) ++
  out276.map ([[0, 1], [2, 6], [4, 7], [3, 5]] :: ·) ++
  out277.map ([[0], [1, 2, 6], [4, 7], [3, 5]] :: ·) ++
  out278.map ([[0, 1, 2, 6], [4, 7], [3, 5]] :: ·) ++ [])

theorem checked279 : fastSearch 2 11 [0, 1, 2, 6, 4, 7, 3, 5] = out279 := by
  rewrite [fastSearch_step, next279]
  have terminal : [0, 1, 2, 6, 4, 7, 3, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [1, 2, 6], [4], [7], [3], [5]] = [0, 6, 2, 1, 4, 7, 3, 5] := rfl
  have step1 : afterEvent [[0, 1], [2], [6], [4, 7], [3], [5]] = [1, 0, 2, 6, 7, 4, 3, 5] := rfl
  have step2 : afterEvent [[0, 1, 2, 6], [4, 7], [3], [5]] = [6, 2, 1, 0, 7, 4, 3, 5] := rfl
  have step3 : afterEvent [[0, 1], [2], [6], [4], [7], [3, 5]] = [1, 0, 2, 6, 4, 7, 5, 3] := rfl
  have step4 : afterEvent [[0, 1, 2, 6], [4], [7], [3, 5]] = [6, 2, 1, 0, 4, 7, 5, 3] := rfl
  have step5 : afterEvent [[0], [1], [2], [6], [4, 7], [3, 5]] = [0, 1, 2, 6, 7, 4, 5, 3] := rfl
  have step6 : afterEvent [[0, 1, 2], [6], [4, 7], [3, 5]] = [2, 1, 0, 6, 7, 4, 5, 3] := rfl
  have step7 : afterEvent [[0, 1], [2, 6], [4, 7], [3, 5]] = [1, 0, 6, 2, 7, 4, 5, 3] := rfl
  have step8 : afterEvent [[0], [1, 2, 6], [4, 7], [3, 5]] = [0, 6, 2, 1, 7, 4, 5, 3] := rfl
  have step9 : afterEvent [[0, 1, 2, 6], [4, 7], [3, 5]] = [6, 2, 1, 0, 7, 4, 5, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked269, checked270, checked271, checked272, checked273, checked274, checked275, checked276, checked277, checked278, out279, List.append_assoc]

def out284 : List Schedule := [] ++ (out242.map ([[0], [1, 2, 4], [6], [3], [7], [5]] :: ·) ++
  out255.map ([[0, 1], [2], [4, 6], [3], [7], [5]] :: ·) ++
  out266.map ([[0, 1, 2, 4, 6], [3], [7], [5]] :: ·) ++
  out267.map ([[0, 1], [2], [4], [6], [3, 7], [5]] :: ·) ++
  out268.map ([[0, 1, 2, 4], [6], [3, 7], [5]] :: ·) ++
  out279.map ([[0], [1], [2], [4, 6], [3, 7], [5]] :: ·) ++
  out280.map ([[0, 1, 2], [4, 6], [3, 7], [5]] :: ·) ++
  out281.map ([[0, 1], [2, 4, 6], [3, 7], [5]] :: ·) ++
  out282.map ([[0], [1, 2, 4, 6], [3, 7], [5]] :: ·) ++
  out283.map ([[0, 1, 2, 4, 6], [3, 7], [5]] :: ·) ++ [])

theorem checked284 : fastSearch 2 12 [0, 1, 2, 4, 6, 3, 7, 5] = out284 := by
  rewrite [fastSearch_step, next284]
  have terminal : [0, 1, 2, 4, 6, 3, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [1, 2, 4], [6], [3], [7], [5]] = [0, 4, 2, 1, 6, 3, 7, 5] := rfl
  have step1 : afterEvent [[0, 1], [2], [4, 6], [3], [7], [5]] = [1, 0, 2, 6, 4, 3, 7, 5] := rfl
  have step2 : afterEvent [[0, 1, 2, 4, 6], [3], [7], [5]] = [6, 4, 2, 1, 0, 3, 7, 5] := rfl
  have step3 : afterEvent [[0, 1], [2], [4], [6], [3, 7], [5]] = [1, 0, 2, 4, 6, 7, 3, 5] := rfl
  have step4 : afterEvent [[0, 1, 2, 4], [6], [3, 7], [5]] = [4, 2, 1, 0, 6, 7, 3, 5] := rfl
  have step5 : afterEvent [[0], [1], [2], [4, 6], [3, 7], [5]] = [0, 1, 2, 6, 4, 7, 3, 5] := rfl
  have step6 : afterEvent [[0, 1, 2], [4, 6], [3, 7], [5]] = [2, 1, 0, 6, 4, 7, 3, 5] := rfl
  have step7 : afterEvent [[0, 1], [2, 4, 6], [3, 7], [5]] = [1, 0, 6, 4, 2, 7, 3, 5] := rfl
  have step8 : afterEvent [[0], [1, 2, 4, 6], [3, 7], [5]] = [0, 6, 4, 2, 1, 7, 3, 5] := rfl
  have step9 : afterEvent [[0, 1, 2, 4, 6], [3, 7], [5]] = [6, 4, 2, 1, 0, 7, 3, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked242, checked255, checked266, checked267, checked268, checked279, checked280, checked281, checked282, checked283, out284, List.append_assoc]

def out293 : List Schedule := [] ++ (out286.map ([[2], [1, 4], [0, 6], [7], [3], [5]] :: ·) ++
  out287.map ([[2], [1, 4], [0], [6, 7], [3], [5]] :: ·) ++
  out288.map ([[2], [1], [4], [0, 6, 7], [3], [5]] :: ·) ++
  out289.map ([[2], [1, 4], [0], [6], [7], [3, 5]] :: ·) ++
  out290.map ([[2], [1], [4], [0, 6], [7], [3, 5]] :: ·) ++
  out291.map ([[2], [1], [4], [0], [6, 7], [3, 5]] :: ·) ++
  out292.map ([[2], [1, 4], [0, 6, 7], [3, 5]] :: ·) ++ [])

theorem checked293 : fastSearch 2 11 [2, 1, 4, 0, 6, 7, 3, 5] = out293 := by
  rewrite [fastSearch_step, next293]
  have terminal : [2, 1, 4, 0, 6, 7, 3, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 4], [0, 6], [7], [3], [5]] = [2, 4, 1, 6, 0, 7, 3, 5] := rfl
  have step1 : afterEvent [[2], [1, 4], [0], [6, 7], [3], [5]] = [2, 4, 1, 0, 7, 6, 3, 5] := rfl
  have step2 : afterEvent [[2], [1], [4], [0, 6, 7], [3], [5]] = [2, 1, 4, 7, 6, 0, 3, 5] := rfl
  have step3 : afterEvent [[2], [1, 4], [0], [6], [7], [3, 5]] = [2, 4, 1, 0, 6, 7, 5, 3] := rfl
  have step4 : afterEvent [[2], [1], [4], [0, 6], [7], [3, 5]] = [2, 1, 4, 6, 0, 7, 5, 3] := rfl
  have step5 : afterEvent [[2], [1], [4], [0], [6, 7], [3, 5]] = [2, 1, 4, 0, 7, 6, 5, 3] := rfl
  have step6 : afterEvent [[2], [1, 4], [0, 6, 7], [3, 5]] = [2, 4, 1, 7, 6, 0, 5, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked286, checked287, checked288, checked289, checked290, checked291, checked292, out293, List.append_assoc]

def out294 : List Schedule := [] ++ (out285.map ([[2], [1], [0, 4, 6], [3], [7], [5]] :: ·) ++
  out293.map ([[2], [1], [0, 4], [6], [3, 7], [5]] :: ·) ++
  out280.map ([[2], [1], [0], [4, 6], [3, 7], [5]] :: ·) ++ [])

theorem checked294 : fastSearch 2 12 [2, 1, 0, 4, 6, 3, 7, 5] = out294 := by
  rewrite [fastSearch_step, next294]
  have terminal : [2, 1, 0, 4, 6, 3, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0, 4, 6], [3], [7], [5]] = [2, 1, 6, 4, 0, 3, 7, 5] := rfl
  have step1 : afterEvent [[2], [1], [0, 4], [6], [3, 7], [5]] = [2, 1, 4, 0, 6, 7, 3, 5] := rfl
  have step2 : afterEvent [[2], [1], [0], [4, 6], [3, 7], [5]] = [2, 1, 0, 6, 4, 7, 3, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked285, checked293, checked280, out294, List.append_assoc]

def out305 : List Schedule := [] ++ (out295.map ([[1], [4], [0, 2, 6], [7], [3], [5]] :: ·) ++
  out296.map ([[1, 4], [0], [2], [6, 7], [3], [5]] :: ·) ++
  out297.map ([[1, 4], [0, 2, 6, 7], [3], [5]] :: ·) ++
  out298.map ([[1, 4], [0], [2], [6], [7], [3, 5]] :: ·) ++
  out299.map ([[1, 4], [0, 2, 6], [7], [3, 5]] :: ·) ++
  out300.map ([[1], [4], [0], [2], [6, 7], [3, 5]] :: ·) ++
  out301.map ([[1, 4], [0, 2], [6, 7], [3, 5]] :: ·) ++
  out302.map ([[1, 4], [0], [2, 6, 7], [3, 5]] :: ·) ++
  out303.map ([[1], [4], [0, 2, 6, 7], [3, 5]] :: ·) ++
  out304.map ([[1, 4], [0, 2, 6, 7], [3, 5]] :: ·) ++ [])

theorem checked305 : fastSearch 2 11 [1, 4, 0, 2, 6, 7, 3, 5] = out305 := by
  rewrite [fastSearch_step, next305]
  have terminal : [1, 4, 0, 2, 6, 7, 3, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [4], [0, 2, 6], [7], [3], [5]] = [1, 4, 6, 2, 0, 7, 3, 5] := rfl
  have step1 : afterEvent [[1, 4], [0], [2], [6, 7], [3], [5]] = [4, 1, 0, 2, 7, 6, 3, 5] := rfl
  have step2 : afterEvent [[1, 4], [0, 2, 6, 7], [3], [5]] = [4, 1, 7, 6, 2, 0, 3, 5] := rfl
  have step3 : afterEvent [[1, 4], [0], [2], [6], [7], [3, 5]] = [4, 1, 0, 2, 6, 7, 5, 3] := rfl
  have step4 : afterEvent [[1, 4], [0, 2, 6], [7], [3, 5]] = [4, 1, 6, 2, 0, 7, 5, 3] := rfl
  have step5 : afterEvent [[1], [4], [0], [2], [6, 7], [3, 5]] = [1, 4, 0, 2, 7, 6, 5, 3] := rfl
  have step6 : afterEvent [[1, 4], [0, 2], [6, 7], [3, 5]] = [4, 1, 2, 0, 7, 6, 5, 3] := rfl
  have step7 : afterEvent [[1, 4], [0], [2, 6, 7], [3, 5]] = [4, 1, 0, 7, 6, 2, 5, 3] := rfl
  have step8 : afterEvent [[1], [4], [0, 2, 6, 7], [3, 5]] = [1, 4, 7, 6, 2, 0, 5, 3] := rfl
  have step9 : afterEvent [[1, 4], [0, 2, 6, 7], [3, 5]] = [4, 1, 7, 6, 2, 0, 5, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked295, checked296, checked297, checked298, checked299, checked300, checked301, checked302, checked303, checked304, out305, List.append_assoc]

def out306 : List Schedule := [] ++ (out305.map ([[1], [0, 4], [2], [6], [3, 7], [5]] :: ·) ++ [])

theorem checked306 : fastSearch 2 12 [1, 0, 4, 2, 6, 3, 7, 5] = out306 := by
  rewrite [fastSearch_step, next306]
  have terminal : [1, 0, 4, 2, 6, 3, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 4], [2], [6], [3, 7], [5]] = [1, 4, 0, 2, 6, 7, 3, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0]
  simp only [checked305, out306, List.append_assoc]

def out310 : List Schedule := [] ++ (out307.map ([[0, 4], [2], [1, 6], [3], [7], [5]] :: ·) ++
  out308.map ([[0, 4], [2], [1], [6], [3, 7], [5]] :: ·) ++
  out309.map ([[0], [4], [2], [1, 6], [3, 7], [5]] :: ·) ++ [])

theorem checked310 : fastSearch 2 12 [0, 4, 2, 1, 6, 3, 7, 5] = out310 := by
  rewrite [fastSearch_step, next310]
  have terminal : [0, 4, 2, 1, 6, 3, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 4], [2], [1, 6], [3], [7], [5]] = [4, 0, 2, 6, 1, 3, 7, 5] := rfl
  have step1 : afterEvent [[0, 4], [2], [1], [6], [3, 7], [5]] = [4, 0, 2, 1, 6, 7, 3, 5] := rfl
  have step2 : afterEvent [[0], [4], [2], [1, 6], [3, 7], [5]] = [0, 4, 2, 6, 1, 7, 3, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked307, checked308, checked309, out310, List.append_assoc]

def out312 : List Schedule := [] ++ (out244.map ([[0], [1, 2, 4], [3], [6], [5], [7]] :: ·) ++
  out263.map ([[0, 1], [2], [4], [3, 6], [5], [7]] :: ·) ++
  out264.map ([[0, 1, 2, 4], [3, 6], [5], [7]] :: ·) ++
  out214.map ([[0, 1], [2], [4], [3], [6], [5, 7]] :: ·) ++
  out265.map ([[0, 1, 2, 4], [3], [6], [5, 7]] :: ·) ++
  out284.map ([[0], [1], [2], [4], [3, 6], [5, 7]] :: ·) ++
  out294.map ([[0, 1, 2], [4], [3, 6], [5, 7]] :: ·) ++
  out306.map ([[0, 1], [2, 4], [3, 6], [5, 7]] :: ·) ++
  out310.map ([[0], [1, 2, 4], [3, 6], [5, 7]] :: ·) ++
  out311.map ([[0, 1, 2, 4], [3, 6], [5, 7]] :: ·) ++ [])

theorem checked312 : fastSearch 2 13 [0, 1, 2, 4, 3, 6, 5, 7] = out312 := by
  rewrite [fastSearch_step, next312]
  have terminal : [0, 1, 2, 4, 3, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [1, 2, 4], [3], [6], [5], [7]] = [0, 4, 2, 1, 3, 6, 5, 7] := rfl
  have step1 : afterEvent [[0, 1], [2], [4], [3, 6], [5], [7]] = [1, 0, 2, 4, 6, 3, 5, 7] := rfl
  have step2 : afterEvent [[0, 1, 2, 4], [3, 6], [5], [7]] = [4, 2, 1, 0, 6, 3, 5, 7] := rfl
  have step3 : afterEvent [[0, 1], [2], [4], [3], [6], [5, 7]] = [1, 0, 2, 4, 3, 6, 7, 5] := rfl
  have step4 : afterEvent [[0, 1, 2, 4], [3], [6], [5, 7]] = [4, 2, 1, 0, 3, 6, 7, 5] := rfl
  have step5 : afterEvent [[0], [1], [2], [4], [3, 6], [5, 7]] = [0, 1, 2, 4, 6, 3, 7, 5] := rfl
  have step6 : afterEvent [[0, 1, 2], [4], [3, 6], [5, 7]] = [2, 1, 0, 4, 6, 3, 7, 5] := rfl
  have step7 : afterEvent [[0, 1], [2, 4], [3, 6], [5, 7]] = [1, 0, 4, 2, 6, 3, 7, 5] := rfl
  have step8 : afterEvent [[0], [1, 2, 4], [3, 6], [5, 7]] = [0, 4, 2, 1, 6, 3, 7, 5] := rfl
  have step9 : afterEvent [[0, 1, 2, 4], [3, 6], [5, 7]] = [4, 2, 1, 0, 6, 3, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked244, checked263, checked264, checked214, checked265, checked284, checked294, checked306, checked310, checked311, out312, List.append_assoc]

def out324 : List Schedule := [] ++ (out313.map ([[2], [4], [1, 6], [0, 3], [5], [7]] :: ·) ++
  out314.map ([[2], [4], [1, 6], [0], [3, 5], [7]] :: ·) ++
  out315.map ([[2], [4], [1], [6], [0, 3, 5], [7]] :: ·) ++
  out316.map ([[2, 4], [1], [6], [0, 3, 5], [7]] :: ·) ++
  out317.map ([[2], [4], [1, 6], [0], [3], [5, 7]] :: ·) ++
  out318.map ([[2], [4], [1], [6], [0, 3], [5, 7]] :: ·) ++
  out319.map ([[2, 4], [1, 6], [0, 3], [5, 7]] :: ·) ++
  out320.map ([[2], [4], [1], [6], [0], [3, 5, 7]] :: ·) ++
  out321.map ([[2, 4], [1], [6], [0], [3, 5, 7]] :: ·) ++
  out322.map ([[2, 4], [1], [6], [0, 3, 5, 7]] :: ·) ++
  out323.map ([[2, 4], [1, 6], [0, 3, 5, 7]] :: ·) ++ [])

theorem checked324 : fastSearch 2 11 [2, 4, 1, 6, 0, 3, 5, 7] = out324 := by
  rewrite [fastSearch_step, next324]
  have terminal : [2, 4, 1, 6, 0, 3, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [4], [1, 6], [0, 3], [5], [7]] = [2, 4, 6, 1, 3, 0, 5, 7] := rfl
  have step1 : afterEvent [[2], [4], [1, 6], [0], [3, 5], [7]] = [2, 4, 6, 1, 0, 5, 3, 7] := rfl
  have step2 : afterEvent [[2], [4], [1], [6], [0, 3, 5], [7]] = [2, 4, 1, 6, 5, 3, 0, 7] := rfl
  have step3 : afterEvent [[2, 4], [1], [6], [0, 3, 5], [7]] = [4, 2, 1, 6, 5, 3, 0, 7] := rfl
  have step4 : afterEvent [[2], [4], [1, 6], [0], [3], [5, 7]] = [2, 4, 6, 1, 0, 3, 7, 5] := rfl
  have step5 : afterEvent [[2], [4], [1], [6], [0, 3], [5, 7]] = [2, 4, 1, 6, 3, 0, 7, 5] := rfl
  have step6 : afterEvent [[2, 4], [1, 6], [0, 3], [5, 7]] = [4, 2, 6, 1, 3, 0, 7, 5] := rfl
  have step7 : afterEvent [[2], [4], [1], [6], [0], [3, 5, 7]] = [2, 4, 1, 6, 0, 7, 5, 3] := rfl
  have step8 : afterEvent [[2, 4], [1], [6], [0], [3, 5, 7]] = [4, 2, 1, 6, 0, 7, 5, 3] := rfl
  have step9 : afterEvent [[2, 4], [1], [6], [0, 3, 5, 7]] = [4, 2, 1, 6, 7, 5, 3, 0] := rfl
  have step10 : afterEvent [[2, 4], [1, 6], [0, 3, 5, 7]] = [4, 2, 6, 1, 7, 5, 3, 0] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked313, checked314, checked315, checked316, checked317, checked318, checked319, checked320, checked321, checked322, checked323, out324, List.append_assoc]

def out333 : List Schedule := [] ++ (out326.map ([[2], [1, 4, 6], [0], [5], [3], [7]] :: ·) ++
  out327.map ([[2], [1, 4], [6], [0, 5], [3], [7]] :: ·) ++
  out328.map ([[2], [1], [4, 6], [0, 5], [3], [7]] :: ·) ++
  out329.map ([[2], [1, 4], [6], [0], [5], [3, 7]] :: ·) ++
  out330.map ([[2], [1], [4, 6], [0], [5], [3, 7]] :: ·) ++
  out331.map ([[2], [1], [4], [6], [0, 5], [3, 7]] :: ·) ++
  out332.map ([[2], [1, 4, 6], [0, 5], [3, 7]] :: ·) ++ [])

theorem checked333 : fastSearch 2 11 [2, 1, 4, 6, 0, 5, 3, 7] = out333 := by
  rewrite [fastSearch_step, next333]
  have terminal : [2, 1, 4, 6, 0, 5, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 4, 6], [0], [5], [3], [7]] = [2, 6, 4, 1, 0, 5, 3, 7] := rfl
  have step1 : afterEvent [[2], [1, 4], [6], [0, 5], [3], [7]] = [2, 4, 1, 6, 5, 0, 3, 7] := rfl
  have step2 : afterEvent [[2], [1], [4, 6], [0, 5], [3], [7]] = [2, 1, 6, 4, 5, 0, 3, 7] := rfl
  have step3 : afterEvent [[2], [1, 4], [6], [0], [5], [3, 7]] = [2, 4, 1, 6, 0, 5, 7, 3] := rfl
  have step4 : afterEvent [[2], [1], [4, 6], [0], [5], [3, 7]] = [2, 1, 6, 4, 0, 5, 7, 3] := rfl
  have step5 : afterEvent [[2], [1], [4], [6], [0, 5], [3, 7]] = [2, 1, 4, 6, 5, 0, 7, 3] := rfl
  have step6 : afterEvent [[2], [1, 4, 6], [0, 5], [3, 7]] = [2, 6, 4, 1, 5, 0, 7, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked326, checked327, checked328, checked329, checked330, checked331, checked332, out333, List.append_assoc]

def out340 : List Schedule := [] ++ (out335.map ([[2], [1, 4, 6], [0], [3], [7], [5]] :: ·) ++
  out318.map ([[2], [1, 4], [6], [0, 3], [7], [5]] :: ·) ++
  out336.map ([[2], [1], [4, 6], [0, 3], [7], [5]] :: ·) ++
  out286.map ([[2], [1, 4], [6], [0], [3, 7], [5]] :: ·) ++
  out337.map ([[2], [1], [4, 6], [0], [3, 7], [5]] :: ·) ++
  out338.map ([[2], [1], [4], [6], [0, 3, 7], [5]] :: ·) ++
  out339.map ([[2], [1, 4, 6], [0, 3, 7], [5]] :: ·) ++ [])

theorem checked340 : fastSearch 2 11 [2, 1, 4, 6, 0, 3, 7, 5] = out340 := by
  rewrite [fastSearch_step, next340]
  have terminal : [2, 1, 4, 6, 0, 3, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 4, 6], [0], [3], [7], [5]] = [2, 6, 4, 1, 0, 3, 7, 5] := rfl
  have step1 : afterEvent [[2], [1, 4], [6], [0, 3], [7], [5]] = [2, 4, 1, 6, 3, 0, 7, 5] := rfl
  have step2 : afterEvent [[2], [1], [4, 6], [0, 3], [7], [5]] = [2, 1, 6, 4, 3, 0, 7, 5] := rfl
  have step3 : afterEvent [[2], [1, 4], [6], [0], [3, 7], [5]] = [2, 4, 1, 6, 0, 7, 3, 5] := rfl
  have step4 : afterEvent [[2], [1], [4, 6], [0], [3, 7], [5]] = [2, 1, 6, 4, 0, 7, 3, 5] := rfl
  have step5 : afterEvent [[2], [1], [4], [6], [0, 3, 7], [5]] = [2, 1, 4, 6, 7, 3, 0, 5] := rfl
  have step6 : afterEvent [[2], [1, 4, 6], [0, 3, 7], [5]] = [2, 6, 4, 1, 7, 3, 0, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked335, checked318, checked336, checked286, checked337, checked338, checked339, out340, List.append_assoc]

def out343 : List Schedule := [] ++ (out324.map ([[2], [1, 4], [0, 6], [3], [5], [7]] :: ·) ++
  out325.map ([[2], [1, 4], [0], [6], [3, 5], [7]] :: ·) ++
  out333.map ([[2], [1], [4], [0, 6], [3, 5], [7]] :: ·) ++
  out334.map ([[2], [1, 4], [0], [6], [3], [5, 7]] :: ·) ++
  out340.map ([[2], [1], [4], [0, 6], [3], [5, 7]] :: ·) ++
  out341.map ([[2], [1], [4], [0], [6], [3, 5, 7]] :: ·) ++
  out342.map ([[2], [1, 4], [0, 6], [3, 5, 7]] :: ·) ++ [])

theorem checked343 : fastSearch 2 12 [2, 1, 4, 0, 6, 3, 5, 7] = out343 := by
  rewrite [fastSearch_step, next343]
  have terminal : [2, 1, 4, 0, 6, 3, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 4], [0, 6], [3], [5], [7]] = [2, 4, 1, 6, 0, 3, 5, 7] := rfl
  have step1 : afterEvent [[2], [1, 4], [0], [6], [3, 5], [7]] = [2, 4, 1, 0, 6, 5, 3, 7] := rfl
  have step2 : afterEvent [[2], [1], [4], [0, 6], [3, 5], [7]] = [2, 1, 4, 6, 0, 5, 3, 7] := rfl
  have step3 : afterEvent [[2], [1, 4], [0], [6], [3], [5, 7]] = [2, 4, 1, 0, 6, 3, 7, 5] := rfl
  have step4 : afterEvent [[2], [1], [4], [0, 6], [3], [5, 7]] = [2, 1, 4, 6, 0, 3, 7, 5] := rfl
  have step5 : afterEvent [[2], [1], [4], [0], [6], [3, 5, 7]] = [2, 1, 4, 0, 6, 7, 5, 3] := rfl
  have step6 : afterEvent [[2], [1, 4], [0, 6], [3, 5, 7]] = [2, 4, 1, 6, 0, 7, 5, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked324, checked325, checked333, checked334, checked340, checked341, checked342, out343, List.append_assoc]

def out349 : List Schedule := [] ++ (out344.map ([[2], [1, 4], [0, 3], [6], [7], [5]] :: ·) ++
  out334.map ([[2], [1, 4], [0], [3, 6], [7], [5]] :: ·) ++
  out345.map ([[2], [1], [4], [0, 3, 6], [7], [5]] :: ·) ++
  out346.map ([[2], [1, 4], [0], [3], [6, 7], [5]] :: ·) ++
  out347.map ([[2], [1], [4], [0, 3], [6, 7], [5]] :: ·) ++
  out348.map ([[2], [1], [4], [0], [3, 6, 7], [5]] :: ·) ++ [])

theorem checked349 : fastSearch 2 12 [2, 1, 4, 0, 3, 6, 7, 5] = out349 := by
  rewrite [fastSearch_step, next349]
  have terminal : [2, 1, 4, 0, 3, 6, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 4], [0, 3], [6], [7], [5]] = [2, 4, 1, 3, 0, 6, 7, 5] := rfl
  have step1 : afterEvent [[2], [1, 4], [0], [3, 6], [7], [5]] = [2, 4, 1, 0, 6, 3, 7, 5] := rfl
  have step2 : afterEvent [[2], [1], [4], [0, 3, 6], [7], [5]] = [2, 1, 4, 6, 3, 0, 7, 5] := rfl
  have step3 : afterEvent [[2], [1, 4], [0], [3], [6, 7], [5]] = [2, 4, 1, 0, 3, 7, 6, 5] := rfl
  have step4 : afterEvent [[2], [1], [4], [0, 3], [6, 7], [5]] = [2, 1, 4, 3, 0, 7, 6, 5] := rfl
  have step5 : afterEvent [[2], [1], [4], [0], [3, 6, 7], [5]] = [2, 1, 4, 0, 7, 6, 3, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5]
  simp only [checked344, checked334, checked345, checked346, checked347, checked348, out349, List.append_assoc]

def out350 : List Schedule := [] ++ (out343.map ([[2], [1], [0, 4], [3, 6], [5], [7]] :: ·) ++
  out349.map ([[2], [1], [0, 4], [3], [6], [5, 7]] :: ·) ++
  out294.map ([[2], [1], [0], [4], [3, 6], [5, 7]] :: ·) ++ [])

theorem checked350 : fastSearch 2 13 [2, 1, 0, 4, 3, 6, 5, 7] = out350 := by
  rewrite [fastSearch_step, next350]
  have terminal : [2, 1, 0, 4, 3, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0, 4], [3, 6], [5], [7]] = [2, 1, 4, 0, 6, 3, 5, 7] := rfl
  have step1 : afterEvent [[2], [1], [0, 4], [3], [6], [5, 7]] = [2, 1, 4, 0, 3, 6, 7, 5] := rfl
  have step2 : afterEvent [[2], [1], [0], [4], [3, 6], [5, 7]] = [2, 1, 0, 4, 6, 3, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked343, checked349, checked294, out350, List.append_assoc]

def out361 : List Schedule := [] ++ (out354.map ([[1, 6], [2], [0, 3], [5], [4], [7]] :: ·) ++
  out355.map ([[1, 6], [2], [0], [3, 5], [4], [7]] :: ·) ++
  out356.map ([[1], [6], [2], [0, 3, 5], [4], [7]] :: ·) ++
  out357.map ([[1, 6], [2], [0], [3], [5], [4, 7]] :: ·) ++
  out358.map ([[1], [6], [2], [0, 3], [5], [4, 7]] :: ·) ++
  out359.map ([[1], [6], [2], [0], [3, 5], [4, 7]] :: ·) ++
  out360.map ([[1, 6], [2], [0, 3, 5], [4, 7]] :: ·) ++ [])

theorem checked361 : fastSearch 2 11 [1, 6, 2, 0, 3, 5, 4, 7] = out361 := by
  rewrite [fastSearch_step, next361]
  have terminal : [1, 6, 2, 0, 3, 5, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 6], [2], [0, 3], [5], [4], [7]] = [6, 1, 2, 3, 0, 5, 4, 7] := rfl
  have step1 : afterEvent [[1, 6], [2], [0], [3, 5], [4], [7]] = [6, 1, 2, 0, 5, 3, 4, 7] := rfl
  have step2 : afterEvent [[1], [6], [2], [0, 3, 5], [4], [7]] = [1, 6, 2, 5, 3, 0, 4, 7] := rfl
  have step3 : afterEvent [[1, 6], [2], [0], [3], [5], [4, 7]] = [6, 1, 2, 0, 3, 5, 7, 4] := rfl
  have step4 : afterEvent [[1], [6], [2], [0, 3], [5], [4, 7]] = [1, 6, 2, 3, 0, 5, 7, 4] := rfl
  have step5 : afterEvent [[1], [6], [2], [0], [3, 5], [4, 7]] = [1, 6, 2, 0, 5, 3, 7, 4] := rfl
  have step6 : afterEvent [[1, 6], [2], [0, 3, 5], [4, 7]] = [6, 1, 2, 5, 3, 0, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked354, checked355, checked356, checked357, checked358, checked359, checked360, out361, List.append_assoc]

def out364 : List Schedule := [] ++ (out361.map ([[1], [0, 2, 6], [3], [5], [4], [7]] :: ·) ++
  out362.map ([[1], [0], [2], [6], [3, 5], [4, 7]] :: ·) ++
  out363.map ([[1], [0, 2, 6], [3, 5], [4, 7]] :: ·) ++ [])

theorem checked364 : fastSearch 2 12 [1, 0, 2, 6, 3, 5, 4, 7] = out364 := by
  rewrite [fastSearch_step, next364]
  have terminal : [1, 0, 2, 6, 3, 5, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 6], [3], [5], [4], [7]] = [1, 6, 2, 0, 3, 5, 4, 7] := rfl
  have step1 : afterEvent [[1], [0], [2], [6], [3, 5], [4, 7]] = [1, 0, 2, 6, 5, 3, 7, 4] := rfl
  have step2 : afterEvent [[1], [0, 2, 6], [3, 5], [4, 7]] = [1, 6, 2, 0, 5, 3, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked361, checked362, checked363, out364, List.append_assoc]

def out378 : List Schedule := [] ++ (out368.map ([[0], [1, 2, 6], [3], [5], [7], [4]] :: ·) ++
  out362.map ([[0, 1], [2], [6], [3, 5], [7], [4]] :: ·) ++
  out369.map ([[0, 1, 2, 6], [3, 5], [7], [4]] :: ·) ++
  out370.map ([[0, 1], [2], [6], [3], [5, 7], [4]] :: ·) ++
  out371.map ([[0, 1, 2, 6], [3], [5, 7], [4]] :: ·) ++
  out372.map ([[0], [1], [2], [6], [3, 5, 7], [4]] :: ·) ++
  out373.map ([[0], [1, 2], [6], [3, 5, 7], [4]] :: ·) ++
  out374.map ([[0, 1, 2], [6], [3, 5, 7], [4]] :: ·) ++
  out375.map ([[0], [1], [2, 6], [3, 5, 7], [4]] :: ·) ++
  out376.map ([[0], [1, 2, 6], [3, 5, 7], [4]] :: ·) ++
  out377.map ([[0, 1, 2, 6], [3, 5, 7], [4]] :: ·) ++ [])

theorem checked378 : fastSearch 2 12 [0, 1, 2, 6, 3, 5, 7, 4] = out378 := by
  rewrite [fastSearch_step, next378]
  have terminal : [0, 1, 2, 6, 3, 5, 7, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [1, 2, 6], [3], [5], [7], [4]] = [0, 6, 2, 1, 3, 5, 7, 4] := rfl
  have step1 : afterEvent [[0, 1], [2], [6], [3, 5], [7], [4]] = [1, 0, 2, 6, 5, 3, 7, 4] := rfl
  have step2 : afterEvent [[0, 1, 2, 6], [3, 5], [7], [4]] = [6, 2, 1, 0, 5, 3, 7, 4] := rfl
  have step3 : afterEvent [[0, 1], [2], [6], [3], [5, 7], [4]] = [1, 0, 2, 6, 3, 7, 5, 4] := rfl
  have step4 : afterEvent [[0, 1, 2, 6], [3], [5, 7], [4]] = [6, 2, 1, 0, 3, 7, 5, 4] := rfl
  have step5 : afterEvent [[0], [1], [2], [6], [3, 5, 7], [4]] = [0, 1, 2, 6, 7, 5, 3, 4] := rfl
  have step6 : afterEvent [[0], [1, 2], [6], [3, 5, 7], [4]] = [0, 2, 1, 6, 7, 5, 3, 4] := rfl
  have step7 : afterEvent [[0, 1, 2], [6], [3, 5, 7], [4]] = [2, 1, 0, 6, 7, 5, 3, 4] := rfl
  have step8 : afterEvent [[0], [1], [2, 6], [3, 5, 7], [4]] = [0, 1, 6, 2, 7, 5, 3, 4] := rfl
  have step9 : afterEvent [[0], [1, 2, 6], [3, 5, 7], [4]] = [0, 6, 2, 1, 7, 5, 3, 4] := rfl
  have step10 : afterEvent [[0, 1, 2, 6], [3, 5, 7], [4]] = [6, 2, 1, 0, 7, 5, 3, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked368, checked362, checked369, checked370, checked371, checked372, checked373, checked374, checked375, checked376, checked377, out378, List.append_assoc]

def out381 : List Schedule := [] ++ (out379.map ([[2], [1], [0, 6], [3, 5], [7], [4]] :: ·) ++
  out380.map ([[2], [1], [0, 6], [3], [5, 7], [4]] :: ·) ++
  out374.map ([[2], [1], [0], [6], [3, 5, 7], [4]] :: ·) ++ [])

theorem checked381 : fastSearch 2 12 [2, 1, 0, 6, 3, 5, 7, 4] = out381 := by
  rewrite [fastSearch_step, next381]
  have terminal : [2, 1, 0, 6, 3, 5, 7, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0, 6], [3, 5], [7], [4]] = [2, 1, 6, 0, 5, 3, 7, 4] := rfl
  have step1 : afterEvent [[2], [1], [0, 6], [3], [5, 7], [4]] = [2, 1, 6, 0, 3, 7, 5, 4] := rfl
  have step2 : afterEvent [[2], [1], [0], [6], [3, 5, 7], [4]] = [2, 1, 0, 6, 7, 5, 3, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked379, checked380, checked374, out381, List.append_assoc]

def out385 : List Schedule := [] ++ (out30.map ([[0], [1, 2, 3], [6], [5], [4], [7]] :: ·) ++
  out364.map ([[0, 1], [2], [3, 6], [5], [4], [7]] :: ·) ++
  out365.map ([[0, 1, 2, 3, 6], [5], [4], [7]] :: ·) ++
  out366.map ([[0, 1], [2], [3], [6], [5], [4, 7]] :: ·) ++
  out367.map ([[0, 1, 2, 3], [6], [5], [4, 7]] :: ·) ++
  out378.map ([[0], [1], [2], [3, 6], [5], [4, 7]] :: ·) ++
  out381.map ([[0, 1, 2], [3, 6], [5], [4, 7]] :: ·) ++
  out382.map ([[0, 1], [2, 3, 6], [5], [4, 7]] :: ·) ++
  out383.map ([[0], [1, 2, 3, 6], [5], [4, 7]] :: ·) ++
  out384.map ([[0, 1, 2, 3, 6], [5], [4, 7]] :: ·) ++ [])

theorem checked385 : fastSearch 2 13 [0, 1, 2, 3, 6, 5, 4, 7] = out385 := by
  rewrite [fastSearch_step, next385]
  have terminal : [0, 1, 2, 3, 6, 5, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [1, 2, 3], [6], [5], [4], [7]] = [0, 3, 2, 1, 6, 5, 4, 7] := rfl
  have step1 : afterEvent [[0, 1], [2], [3, 6], [5], [4], [7]] = [1, 0, 2, 6, 3, 5, 4, 7] := rfl
  have step2 : afterEvent [[0, 1, 2, 3, 6], [5], [4], [7]] = [6, 3, 2, 1, 0, 5, 4, 7] := rfl
  have step3 : afterEvent [[0, 1], [2], [3], [6], [5], [4, 7]] = [1, 0, 2, 3, 6, 5, 7, 4] := rfl
  have step4 : afterEvent [[0, 1, 2, 3], [6], [5], [4, 7]] = [3, 2, 1, 0, 6, 5, 7, 4] := rfl
  have step5 : afterEvent [[0], [1], [2], [3, 6], [5], [4, 7]] = [0, 1, 2, 6, 3, 5, 7, 4] := rfl
  have step6 : afterEvent [[0, 1, 2], [3, 6], [5], [4, 7]] = [2, 1, 0, 6, 3, 5, 7, 4] := rfl
  have step7 : afterEvent [[0, 1], [2, 3, 6], [5], [4, 7]] = [1, 0, 6, 3, 2, 5, 7, 4] := rfl
  have step8 : afterEvent [[0], [1, 2, 3, 6], [5], [4, 7]] = [0, 6, 3, 2, 1, 5, 7, 4] := rfl
  have step9 : afterEvent [[0, 1, 2, 3, 6], [5], [4, 7]] = [6, 3, 2, 1, 0, 5, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked30, checked364, checked365, checked366, checked367, checked378, checked381, checked382, checked383, checked384, out385, List.append_assoc]

def out390 : List Schedule := [] ++ (out387.map ([[2], [0, 6], [3], [1, 5], [4], [7]] :: ·) ++
  out388.map ([[2], [0, 6], [3], [1], [5], [4, 7]] :: ·) ++
  out389.map ([[2], [0], [6], [3], [1, 5], [4, 7]] :: ·) ++ [])

theorem checked390 : fastSearch 2 12 [2, 0, 6, 3, 1, 5, 4, 7] = out390 := by
  rewrite [fastSearch_step, next390]
  have terminal : [2, 0, 6, 3, 1, 5, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 6], [3], [1, 5], [4], [7]] = [2, 6, 0, 3, 5, 1, 4, 7] := rfl
  have step1 : afterEvent [[2], [0, 6], [3], [1], [5], [4, 7]] = [2, 6, 0, 3, 1, 5, 7, 4] := rfl
  have step2 : afterEvent [[2], [0], [6], [3], [1, 5], [4, 7]] = [2, 0, 6, 3, 5, 1, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked387, checked388, checked389, out390, List.append_assoc]

def out395 : List Schedule := [] ++ (out392.map ([[0], [2], [1, 6], [3, 5], [7], [4]] :: ·) ++
  out393.map ([[0], [2], [1, 6], [3], [5, 7], [4]] :: ·) ++
  out373.map ([[0], [2], [1], [6], [3, 5, 7], [4]] :: ·) ++
  out394.map ([[0, 2], [1], [6], [3, 5, 7], [4]] :: ·) ++ [])

theorem checked395 : fastSearch 2 12 [0, 2, 1, 6, 3, 5, 7, 4] = out395 := by
  rewrite [fastSearch_step, next395]
  have terminal : [0, 2, 1, 6, 3, 5, 7, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [2], [1, 6], [3, 5], [7], [4]] = [0, 2, 6, 1, 5, 3, 7, 4] := rfl
  have step1 : afterEvent [[0], [2], [1, 6], [3], [5, 7], [4]] = [0, 2, 6, 1, 3, 7, 5, 4] := rfl
  have step2 : afterEvent [[0], [2], [1], [6], [3, 5, 7], [4]] = [0, 2, 1, 6, 7, 5, 3, 4] := rfl
  have step3 : afterEvent [[0, 2], [1], [6], [3, 5, 7], [4]] = [2, 0, 1, 6, 7, 5, 3, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked392, checked393, checked373, checked394, out395, List.append_assoc]

def out396 : List Schedule := [] ++ (out386.map ([[0], [2], [1, 3, 6], [5], [4], [7]] :: ·) ++
  out390.map ([[0, 2], [1, 3, 6], [5], [4], [7]] :: ·) ++
  out391.map ([[0], [2], [1, 3], [6], [5], [4, 7]] :: ·) ++
  out395.map ([[0], [2], [1], [3, 6], [5], [4, 7]] :: ·) ++ [])

theorem checked396 : fastSearch 2 13 [0, 2, 1, 3, 6, 5, 4, 7] = out396 := by
  rewrite [fastSearch_step, next396]
  have terminal : [0, 2, 1, 3, 6, 5, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [2], [1, 3, 6], [5], [4], [7]] = [0, 2, 6, 3, 1, 5, 4, 7] := rfl
  have step1 : afterEvent [[0, 2], [1, 3, 6], [5], [4], [7]] = [2, 0, 6, 3, 1, 5, 4, 7] := rfl
  have step2 : afterEvent [[0], [2], [1, 3], [6], [5], [4, 7]] = [0, 2, 3, 1, 6, 5, 7, 4] := rfl
  have step3 : afterEvent [[0], [2], [1], [3, 6], [5], [4, 7]] = [0, 2, 1, 6, 3, 5, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked386, checked390, checked391, checked395, out396, List.append_assoc]

def out399 : List Schedule := [] ++ (out397.map ([[2], [1], [0, 3, 6], [5], [4], [7]] :: ·) ++
  out398.map ([[2], [1], [0, 3], [6], [5], [4, 7]] :: ·) ++
  out381.map ([[2], [1], [0], [3, 6], [5], [4, 7]] :: ·) ++ [])

theorem checked399 : fastSearch 2 13 [2, 1, 0, 3, 6, 5, 4, 7] = out399 := by
  rewrite [fastSearch_step, next399]
  have terminal : [2, 1, 0, 3, 6, 5, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0, 3, 6], [5], [4], [7]] = [2, 1, 6, 3, 0, 5, 4, 7] := rfl
  have step1 : afterEvent [[2], [1], [0, 3], [6], [5], [4, 7]] = [2, 1, 3, 0, 6, 5, 7, 4] := rfl
  have step2 : afterEvent [[2], [1], [0], [3, 6], [5], [4, 7]] = [2, 1, 0, 6, 3, 5, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked397, checked398, checked381, out399, List.append_assoc]

def out406 : List Schedule := [] ++ (out403.map ([[0], [3], [1, 2, 6], [5], [7], [4]] :: ·) ++
  out404.map ([[0, 3], [1], [2], [6], [5, 7], [4]] :: ·) ++
  out405.map ([[0, 3], [1, 2, 6], [5, 7], [4]] :: ·) ++ [])

theorem checked406 : fastSearch 2 12 [0, 3, 1, 2, 6, 5, 7, 4] = out406 := by
  rewrite [fastSearch_step, next406]
  have terminal : [0, 3, 1, 2, 6, 5, 7, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [3], [1, 2, 6], [5], [7], [4]] = [0, 3, 6, 2, 1, 5, 7, 4] := rfl
  have step1 : afterEvent [[0, 3], [1], [2], [6], [5, 7], [4]] = [3, 0, 1, 2, 6, 7, 5, 4] := rfl
  have step2 : afterEvent [[0, 3], [1, 2, 6], [5, 7], [4]] = [3, 0, 6, 2, 1, 7, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked403, checked404, checked405, out406, List.append_assoc]

def out407 : List Schedule := [] ++ (out400.map ([[0, 1, 3], [2], [6], [5], [4], [7]] :: ·) ++
  out401.map ([[0, 1, 3], [2, 6], [5], [4], [7]] :: ·) ++
  out402.map ([[0, 1], [3], [2], [6], [5], [4, 7]] :: ·) ++
  out406.map ([[0], [1, 3], [2], [6], [5], [4, 7]] :: ·) ++ [])

theorem checked407 : fastSearch 2 13 [0, 1, 3, 2, 6, 5, 4, 7] = out407 := by
  rewrite [fastSearch_step, next407]
  have terminal : [0, 1, 3, 2, 6, 5, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 3], [2], [6], [5], [4], [7]] = [3, 1, 0, 2, 6, 5, 4, 7] := rfl
  have step1 : afterEvent [[0, 1, 3], [2, 6], [5], [4], [7]] = [3, 1, 0, 6, 2, 5, 4, 7] := rfl
  have step2 : afterEvent [[0, 1], [3], [2], [6], [5], [4, 7]] = [1, 0, 3, 2, 6, 5, 7, 4] := rfl
  have step3 : afterEvent [[0], [1, 3], [2], [6], [5], [4, 7]] = [0, 3, 1, 2, 6, 5, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked400, checked401, checked402, checked406, out407, List.append_assoc]

def out421 : List Schedule := [] ++ (out416.map ([[1, 3], [2], [0, 4], [5], [7], [6]] :: ·) ++
  out91.map ([[1, 3], [2], [0], [4, 5], [7], [6]] :: ·) ++
  out417.map ([[1], [3], [2], [0, 4, 5], [7], [6]] :: ·) ++
  out418.map ([[1, 3], [2], [0], [4], [5, 7], [6]] :: ·) ++
  out419.map ([[1], [3], [2], [0, 4], [5, 7], [6]] :: ·) ++
  out420.map ([[1], [3], [2], [0], [4, 5, 7], [6]] :: ·) ++ [])

theorem checked421 : fastSearch 2 12 [1, 3, 2, 0, 4, 5, 7, 6] = out421 := by
  rewrite [fastSearch_step, next421]
  have terminal : [1, 3, 2, 0, 4, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [2], [0, 4], [5], [7], [6]] = [3, 1, 2, 4, 0, 5, 7, 6] := rfl
  have step1 : afterEvent [[1, 3], [2], [0], [4, 5], [7], [6]] = [3, 1, 2, 0, 5, 4, 7, 6] := rfl
  have step2 : afterEvent [[1], [3], [2], [0, 4, 5], [7], [6]] = [1, 3, 2, 5, 4, 0, 7, 6] := rfl
  have step3 : afterEvent [[1, 3], [2], [0], [4], [5, 7], [6]] = [3, 1, 2, 0, 4, 7, 5, 6] := rfl
  have step4 : afterEvent [[1], [3], [2], [0, 4], [5, 7], [6]] = [1, 3, 2, 4, 0, 7, 5, 6] := rfl
  have step5 : afterEvent [[1], [3], [2], [0], [4, 5, 7], [6]] = [1, 3, 2, 0, 7, 5, 4, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5]
  simp only [checked416, checked91, checked417, checked418, checked419, checked420, out421, List.append_assoc]

def out431 : List Schedule := [] ++ (out424.map ([[1, 4], [2], [0, 3], [7], [5], [6]] :: ·) ++
  out425.map ([[1, 4], [2], [0], [3, 7], [5], [6]] :: ·) ++
  out426.map ([[1], [4], [2], [0, 3, 7], [5], [6]] :: ·) ++
  out427.map ([[1, 4], [2], [0], [3], [7], [5, 6]] :: ·) ++
  out428.map ([[1], [4], [2], [0, 3], [7], [5, 6]] :: ·) ++
  out429.map ([[1], [4], [2], [0], [3, 7], [5, 6]] :: ·) ++
  out430.map ([[1, 4], [2], [0, 3, 7], [5, 6]] :: ·) ++ [])

theorem checked431 : fastSearch 2 11 [1, 4, 2, 0, 3, 7, 5, 6] = out431 := by
  rewrite [fastSearch_step, next431]
  have terminal : [1, 4, 2, 0, 3, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 4], [2], [0, 3], [7], [5], [6]] = [4, 1, 2, 3, 0, 7, 5, 6] := rfl
  have step1 : afterEvent [[1, 4], [2], [0], [3, 7], [5], [6]] = [4, 1, 2, 0, 7, 3, 5, 6] := rfl
  have step2 : afterEvent [[1], [4], [2], [0, 3, 7], [5], [6]] = [1, 4, 2, 7, 3, 0, 5, 6] := rfl
  have step3 : afterEvent [[1, 4], [2], [0], [3], [7], [5, 6]] = [4, 1, 2, 0, 3, 7, 6, 5] := rfl
  have step4 : afterEvent [[1], [4], [2], [0, 3], [7], [5, 6]] = [1, 4, 2, 3, 0, 7, 6, 5] := rfl
  have step5 : afterEvent [[1], [4], [2], [0], [3, 7], [5, 6]] = [1, 4, 2, 0, 7, 3, 6, 5] := rfl
  have step6 : afterEvent [[1, 4], [2], [0, 3, 7], [5, 6]] = [4, 1, 2, 7, 3, 0, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked424, checked425, checked426, checked427, checked428, checked429, checked430, out431, List.append_assoc]

def out434 : List Schedule := [] ++ (out431.map ([[1], [0, 2, 4], [3], [7], [5], [6]] :: ·) ++
  out432.map ([[1], [0], [2], [4], [3, 7], [5, 6]] :: ·) ++
  out433.map ([[1], [0, 2, 4], [3, 7], [5, 6]] :: ·) ++ [])

theorem checked434 : fastSearch 2 12 [1, 0, 2, 4, 3, 7, 5, 6] = out434 := by
  rewrite [fastSearch_step, next434]
  have terminal : [1, 0, 2, 4, 3, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 4], [3], [7], [5], [6]] = [1, 4, 2, 0, 3, 7, 5, 6] := rfl
  have step1 : afterEvent [[1], [0], [2], [4], [3, 7], [5, 6]] = [1, 0, 2, 4, 7, 3, 6, 5] := rfl
  have step2 : afterEvent [[1], [0, 2, 4], [3, 7], [5, 6]] = [1, 4, 2, 0, 7, 3, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked431, checked432, checked433, out434, List.append_assoc]

def out441 : List Schedule := [] ++ (out437.map ([[1], [2], [0, 3, 7], [5], [4], [6]] :: ·) ++
  out438.map ([[1, 2], [0, 3, 7], [5], [4], [6]] :: ·) ++
  out439.map ([[1], [2], [0, 3], [7], [5], [4, 6]] :: ·) ++
  out440.map ([[1], [2], [0], [3, 7], [5], [4, 6]] :: ·) ++ [])

theorem checked441 : fastSearch 2 12 [1, 2, 0, 3, 7, 5, 4, 6] = out441 := by
  rewrite [fastSearch_step, next441]
  have terminal : [1, 2, 0, 3, 7, 5, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [2], [0, 3, 7], [5], [4], [6]] = [1, 2, 7, 3, 0, 5, 4, 6] := rfl
  have step1 : afterEvent [[1, 2], [0, 3, 7], [5], [4], [6]] = [2, 1, 7, 3, 0, 5, 4, 6] := rfl
  have step2 : afterEvent [[1], [2], [0, 3], [7], [5], [4, 6]] = [1, 2, 3, 0, 7, 5, 6, 4] := rfl
  have step3 : afterEvent [[1], [2], [0], [3, 7], [5], [4, 6]] = [1, 2, 0, 7, 3, 5, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked437, checked438, checked439, checked440, out441, List.append_assoc]

def out447 : List Schedule := [] ++ (out421.map ([[1], [0, 2, 3], [4], [5], [7], [6]] :: ·) ++
  out144.map ([[1], [0], [2], [3, 4, 5], [7], [6]] :: ·) ++
  out422.map ([[1], [0, 2], [3, 4, 5], [7], [6]] :: ·) ++
  out423.map ([[1], [0, 2, 3, 4, 5], [7], [6]] :: ·) ++
  out434.map ([[1], [0], [2], [3, 4], [5, 7], [6]] :: ·) ++
  out435.map ([[1], [0, 2, 3, 4], [5, 7], [6]] :: ·) ++
  out436.map ([[1], [0], [2], [3], [4, 5, 7], [6]] :: ·) ++
  out441.map ([[1], [0, 2], [3], [4, 5, 7], [6]] :: ·) ++
  out442.map ([[1], [0], [2, 3], [4, 5, 7], [6]] :: ·) ++
  out443.map ([[1], [0, 2, 3], [4, 5, 7], [6]] :: ·) ++
  out444.map ([[1], [0, 2], [3, 4, 5, 7], [6]] :: ·) ++
  out445.map ([[1], [0], [2, 3, 4, 5, 7], [6]] :: ·) ++
  out446.map ([[1], [0, 2, 3, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked447 : fastSearch 2 13 [1, 0, 2, 3, 4, 5, 7, 6] = out447 := by
  rewrite [fastSearch_step, next447]
  have terminal : [1, 0, 2, 3, 4, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 3], [4], [5], [7], [6]] = [1, 3, 2, 0, 4, 5, 7, 6] := rfl
  have step1 : afterEvent [[1], [0], [2], [3, 4, 5], [7], [6]] = [1, 0, 2, 5, 4, 3, 7, 6] := rfl
  have step2 : afterEvent [[1], [0, 2], [3, 4, 5], [7], [6]] = [1, 2, 0, 5, 4, 3, 7, 6] := rfl
  have step3 : afterEvent [[1], [0, 2, 3, 4, 5], [7], [6]] = [1, 5, 4, 3, 2, 0, 7, 6] := rfl
  have step4 : afterEvent [[1], [0], [2], [3, 4], [5, 7], [6]] = [1, 0, 2, 4, 3, 7, 5, 6] := rfl
  have step5 : afterEvent [[1], [0, 2, 3, 4], [5, 7], [6]] = [1, 4, 3, 2, 0, 7, 5, 6] := rfl
  have step6 : afterEvent [[1], [0], [2], [3], [4, 5, 7], [6]] = [1, 0, 2, 3, 7, 5, 4, 6] := rfl
  have step7 : afterEvent [[1], [0, 2], [3], [4, 5, 7], [6]] = [1, 2, 0, 3, 7, 5, 4, 6] := rfl
  have step8 : afterEvent [[1], [0], [2, 3], [4, 5, 7], [6]] = [1, 0, 3, 2, 7, 5, 4, 6] := rfl
  have step9 : afterEvent [[1], [0, 2, 3], [4, 5, 7], [6]] = [1, 3, 2, 0, 7, 5, 4, 6] := rfl
  have step10 : afterEvent [[1], [0, 2], [3, 4, 5, 7], [6]] = [1, 2, 0, 7, 5, 4, 3, 6] := rfl
  have step11 : afterEvent [[1], [0], [2, 3, 4, 5, 7], [6]] = [1, 0, 7, 5, 4, 3, 2, 6] := rfl
  have step12 : afterEvent [[1], [0, 2, 3, 4, 5, 7], [6]] = [1, 7, 5, 4, 3, 2, 0, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12]
  simp only [checked421, checked144, checked422, checked423, checked434, checked435, checked436, checked441, checked442, checked443, checked444, checked445, checked446, out447, List.append_assoc]

def out455 : List Schedule := [] ++ (out449.map ([[0, 4], [2], [1, 3], [5], [7], [6]] :: ·) ++
  out450.map ([[0, 4], [2], [1], [3, 5], [7], [6]] :: ·) ++
  out451.map ([[0], [4], [2], [1, 3, 5], [7], [6]] :: ·) ++
  out452.map ([[0, 4], [2], [1], [3], [5, 7], [6]] :: ·) ++
  out453.map ([[0], [4], [2], [1, 3], [5, 7], [6]] :: ·) ++
  out454.map ([[0], [4], [2], [1], [3, 5, 7], [6]] :: ·) ++ [])

theorem checked455 : fastSearch 2 12 [0, 4, 2, 1, 3, 5, 7, 6] = out455 := by
  rewrite [fastSearch_step, next455]
  have terminal : [0, 4, 2, 1, 3, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 4], [2], [1, 3], [5], [7], [6]] = [4, 0, 2, 3, 1, 5, 7, 6] := rfl
  have step1 : afterEvent [[0, 4], [2], [1], [3, 5], [7], [6]] = [4, 0, 2, 1, 5, 3, 7, 6] := rfl
  have step2 : afterEvent [[0], [4], [2], [1, 3, 5], [7], [6]] = [0, 4, 2, 5, 3, 1, 7, 6] := rfl
  have step3 : afterEvent [[0, 4], [2], [1], [3], [5, 7], [6]] = [4, 0, 2, 1, 3, 7, 5, 6] := rfl
  have step4 : afterEvent [[0], [4], [2], [1, 3], [5, 7], [6]] = [0, 4, 2, 3, 1, 7, 5, 6] := rfl
  have step5 : afterEvent [[0], [4], [2], [1], [3, 5, 7], [6]] = [0, 4, 2, 1, 7, 5, 3, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5]
  simp only [checked449, checked450, checked451, checked452, checked453, checked454, out455, List.append_assoc]

def out467 : List Schedule := [] ++ (out454.map ([[0], [1, 2, 4], [7], [5], [3], [6]] :: ·) ++
  out458.map ([[0, 1], [2], [4, 7], [5], [3], [6]] :: ·) ++
  out459.map ([[0, 1, 2, 4, 7], [5], [3], [6]] :: ·) ++
  out460.map ([[0, 1], [2], [4], [7], [5], [3, 6]] :: ·) ++
  out461.map ([[0, 1, 2, 4], [7], [5], [3, 6]] :: ·) ++
  out462.map ([[0], [1], [2], [4, 7], [5], [3, 6]] :: ·) ++
  out463.map ([[0, 1, 2], [4, 7], [5], [3, 6]] :: ·) ++
  out464.map ([[0, 1], [2, 4, 7], [5], [3, 6]] :: ·) ++
  out465.map ([[0], [1, 2, 4, 7], [5], [3, 6]] :: ·) ++
  out466.map ([[0, 1, 2, 4, 7], [5], [3, 6]] :: ·) ++ [])

theorem checked467 : fastSearch 2 12 [0, 1, 2, 4, 7, 5, 3, 6] = out467 := by
  rewrite [fastSearch_step, next467]
  have terminal : [0, 1, 2, 4, 7, 5, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [1, 2, 4], [7], [5], [3], [6]] = [0, 4, 2, 1, 7, 5, 3, 6] := rfl
  have step1 : afterEvent [[0, 1], [2], [4, 7], [5], [3], [6]] = [1, 0, 2, 7, 4, 5, 3, 6] := rfl
  have step2 : afterEvent [[0, 1, 2, 4, 7], [5], [3], [6]] = [7, 4, 2, 1, 0, 5, 3, 6] := rfl
  have step3 : afterEvent [[0, 1], [2], [4], [7], [5], [3, 6]] = [1, 0, 2, 4, 7, 5, 6, 3] := rfl
  have step4 : afterEvent [[0, 1, 2, 4], [7], [5], [3, 6]] = [4, 2, 1, 0, 7, 5, 6, 3] := rfl
  have step5 : afterEvent [[0], [1], [2], [4, 7], [5], [3, 6]] = [0, 1, 2, 7, 4, 5, 6, 3] := rfl
  have step6 : afterEvent [[0, 1, 2], [4, 7], [5], [3, 6]] = [2, 1, 0, 7, 4, 5, 6, 3] := rfl
  have step7 : afterEvent [[0, 1], [2, 4, 7], [5], [3, 6]] = [1, 0, 7, 4, 2, 5, 6, 3] := rfl
  have step8 : afterEvent [[0], [1, 2, 4, 7], [5], [3, 6]] = [0, 7, 4, 2, 1, 5, 6, 3] := rfl
  have step9 : afterEvent [[0, 1, 2, 4, 7], [5], [3, 6]] = [7, 4, 2, 1, 0, 5, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked454, checked458, checked459, checked460, checked461, checked462, checked463, checked464, checked465, checked466, out467, List.append_assoc]

def out472 : List Schedule := [] ++ (out468.map ([[0], [2], [1, 4, 7], [5], [3], [6]] :: ·) ++
  out469.map ([[0, 2], [1, 4, 7], [5], [3], [6]] :: ·) ++
  out470.map ([[0], [2], [1, 4], [7], [5], [3, 6]] :: ·) ++
  out471.map ([[0], [2], [1], [4, 7], [5], [3, 6]] :: ·) ++ [])

theorem checked472 : fastSearch 2 12 [0, 2, 1, 4, 7, 5, 3, 6] = out472 := by
  rewrite [fastSearch_step, next472]
  have terminal : [0, 2, 1, 4, 7, 5, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [2], [1, 4, 7], [5], [3], [6]] = [0, 2, 7, 4, 1, 5, 3, 6] := rfl
  have step1 : afterEvent [[0, 2], [1, 4, 7], [5], [3], [6]] = [2, 0, 7, 4, 1, 5, 3, 6] := rfl
  have step2 : afterEvent [[0], [2], [1, 4], [7], [5], [3, 6]] = [0, 2, 4, 1, 7, 5, 6, 3] := rfl
  have step3 : afterEvent [[0], [2], [1], [4, 7], [5], [3, 6]] = [0, 2, 1, 7, 4, 5, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked468, checked469, checked470, checked471, out472, List.append_assoc]

def out478 : List Schedule := [] ++ (out474.map ([[0, 1, 4], [2], [7], [5], [3], [6]] :: ·) ++
  out475.map ([[0, 1, 4], [2, 7], [5], [3], [6]] :: ·) ++
  out476.map ([[0, 1], [4], [2], [7], [5], [3, 6]] :: ·) ++
  out477.map ([[0], [1, 4], [2], [7], [5], [3, 6]] :: ·) ++ [])

theorem checked478 : fastSearch 2 12 [0, 1, 4, 2, 7, 5, 3, 6] = out478 := by
  rewrite [fastSearch_step, next478]
  have terminal : [0, 1, 4, 2, 7, 5, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 4], [2], [7], [5], [3], [6]] = [4, 1, 0, 2, 7, 5, 3, 6] := rfl
  have step1 : afterEvent [[0, 1, 4], [2, 7], [5], [3], [6]] = [4, 1, 0, 7, 2, 5, 3, 6] := rfl
  have step2 : afterEvent [[0, 1], [4], [2], [7], [5], [3, 6]] = [1, 0, 4, 2, 7, 5, 6, 3] := rfl
  have step3 : afterEvent [[0], [1, 4], [2], [7], [5], [3, 6]] = [0, 4, 1, 2, 7, 5, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked474, checked475, checked476, checked477, out478, List.append_assoc]

def out481 : List Schedule := [] ++ (out455.map ([[0], [1, 2, 4], [3], [5], [7], [6]] :: ·) ++
  out74.map ([[0, 1], [2], [4], [3, 5], [7], [6]] :: ·) ++
  out456.map ([[0, 1, 2, 4], [3, 5], [7], [6]] :: ·) ++
  out434.map ([[0, 1], [2], [4], [3], [5, 7], [6]] :: ·) ++
  out457.map ([[0, 1, 2, 4], [3], [5, 7], [6]] :: ·) ++
  out467.map ([[0], [1], [2], [4], [3, 5, 7], [6]] :: ·) ++
  out472.map ([[0], [1, 2], [4], [3, 5, 7], [6]] :: ·) ++
  out473.map ([[0, 1, 2], [4], [3, 5, 7], [6]] :: ·) ++
  out478.map ([[0], [1], [2, 4], [3, 5, 7], [6]] :: ·) ++
  out479.map ([[0], [1, 2, 4], [3, 5, 7], [6]] :: ·) ++
  out480.map ([[0, 1, 2, 4], [3, 5, 7], [6]] :: ·) ++ [])

theorem checked481 : fastSearch 2 13 [0, 1, 2, 4, 3, 5, 7, 6] = out481 := by
  rewrite [fastSearch_step, next481]
  have terminal : [0, 1, 2, 4, 3, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [1, 2, 4], [3], [5], [7], [6]] = [0, 4, 2, 1, 3, 5, 7, 6] := rfl
  have step1 : afterEvent [[0, 1], [2], [4], [3, 5], [7], [6]] = [1, 0, 2, 4, 5, 3, 7, 6] := rfl
  have step2 : afterEvent [[0, 1, 2, 4], [3, 5], [7], [6]] = [4, 2, 1, 0, 5, 3, 7, 6] := rfl
  have step3 : afterEvent [[0, 1], [2], [4], [3], [5, 7], [6]] = [1, 0, 2, 4, 3, 7, 5, 6] := rfl
  have step4 : afterEvent [[0, 1, 2, 4], [3], [5, 7], [6]] = [4, 2, 1, 0, 3, 7, 5, 6] := rfl
  have step5 : afterEvent [[0], [1], [2], [4], [3, 5, 7], [6]] = [0, 1, 2, 4, 7, 5, 3, 6] := rfl
  have step6 : afterEvent [[0], [1, 2], [4], [3, 5, 7], [6]] = [0, 2, 1, 4, 7, 5, 3, 6] := rfl
  have step7 : afterEvent [[0, 1, 2], [4], [3, 5, 7], [6]] = [2, 1, 0, 4, 7, 5, 3, 6] := rfl
  have step8 : afterEvent [[0], [1], [2, 4], [3, 5, 7], [6]] = [0, 1, 4, 2, 7, 5, 3, 6] := rfl
  have step9 : afterEvent [[0], [1, 2, 4], [3, 5, 7], [6]] = [0, 4, 2, 1, 7, 5, 3, 6] := rfl
  have step10 : afterEvent [[0, 1, 2, 4], [3, 5, 7], [6]] = [4, 2, 1, 0, 7, 5, 3, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked455, checked74, checked456, checked434, checked457, checked467, checked472, checked473, checked478, checked479, checked480, out481, List.append_assoc]

def out491 : List Schedule := [] ++ (out484.map ([[2], [1, 4, 5], [0], [7], [3], [6]] :: ·) ++
  out485.map ([[2], [1, 4], [5], [0, 7], [3], [6]] :: ·) ++
  out486.map ([[2], [1], [4, 5], [0, 7], [3], [6]] :: ·) ++
  out487.map ([[2], [1, 4], [5], [0], [7], [3, 6]] :: ·) ++
  out488.map ([[2], [1], [4, 5], [0], [7], [3, 6]] :: ·) ++
  out489.map ([[2], [1], [4], [5], [0, 7], [3, 6]] :: ·) ++
  out490.map ([[2], [1, 4, 5], [0, 7], [3, 6]] :: ·) ++ [])

theorem checked491 : fastSearch 2 11 [2, 1, 4, 5, 0, 7, 3, 6] = out491 := by
  rewrite [fastSearch_step, next491]
  have terminal : [2, 1, 4, 5, 0, 7, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 4, 5], [0], [7], [3], [6]] = [2, 5, 4, 1, 0, 7, 3, 6] := rfl
  have step1 : afterEvent [[2], [1, 4], [5], [0, 7], [3], [6]] = [2, 4, 1, 5, 7, 0, 3, 6] := rfl
  have step2 : afterEvent [[2], [1], [4, 5], [0, 7], [3], [6]] = [2, 1, 5, 4, 7, 0, 3, 6] := rfl
  have step3 : afterEvent [[2], [1, 4], [5], [0], [7], [3, 6]] = [2, 4, 1, 5, 0, 7, 6, 3] := rfl
  have step4 : afterEvent [[2], [1], [4, 5], [0], [7], [3, 6]] = [2, 1, 5, 4, 0, 7, 6, 3] := rfl
  have step5 : afterEvent [[2], [1], [4], [5], [0, 7], [3, 6]] = [2, 1, 4, 5, 7, 0, 6, 3] := rfl
  have step6 : afterEvent [[2], [1, 4, 5], [0, 7], [3, 6]] = [2, 5, 4, 1, 7, 0, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked484, checked485, checked486, checked487, checked488, checked489, checked490, out491, List.append_assoc]

def out492 : List Schedule := [] ++ (out482.map ([[2], [1, 4], [0, 5], [3], [7], [6]] :: ·) ++
  out483.map ([[2], [1, 4], [0], [5], [3, 7], [6]] :: ·) ++
  out491.map ([[2], [1], [4], [0, 5], [3, 7], [6]] :: ·) ++ [])

theorem checked492 : fastSearch 2 12 [2, 1, 4, 0, 5, 3, 7, 6] = out492 := by
  rewrite [fastSearch_step, next492]
  have terminal : [2, 1, 4, 0, 5, 3, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 4], [0, 5], [3], [7], [6]] = [2, 4, 1, 5, 0, 3, 7, 6] := rfl
  have step1 : afterEvent [[2], [1, 4], [0], [5], [3, 7], [6]] = [2, 4, 1, 0, 5, 7, 3, 6] := rfl
  have step2 : afterEvent [[2], [1], [4], [0, 5], [3, 7], [6]] = [2, 1, 4, 5, 0, 7, 3, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked482, checked483, checked491, out492, List.append_assoc]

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

def paths : List Schedule := out684

theorem paths_eq : markedEightSchedulesWithoutFourAt 2 = paths := by
  exact (searchWithoutFour_eq 2).symm.trans ((fastSearch_eq 2 14 (List.range 8)).symm.trans checked684)

end MarkedDeterminantCoverage2
