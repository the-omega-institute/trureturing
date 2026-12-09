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

def out258 : List Schedule := [] ++ (out257.map ([[2], [0, 4], [1], [5], [3, 7], [6]] :: ·) ++ [])

theorem checked258 : fastSearch 5 12 [2, 0, 4, 1, 5, 3, 7, 6] = out258 := by
  rewrite [fastSearch_step, next258]
  have terminal : [2, 0, 4, 1, 5, 3, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 4], [1], [5], [3, 7], [6]] = [2, 4, 0, 1, 5, 7, 3, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0]
  simp only [checked257, out258, List.append_assoc]

def out266 : List Schedule := [] ++ (out259.map ([[2, 4], [0, 1], [7], [3], [6], [5]] :: ·) ++
  out260.map ([[2, 4], [0], [1, 7], [3], [6], [5]] :: ·) ++
  out261.map ([[2], [4], [0, 1, 7], [3], [6], [5]] :: ·) ++
  out262.map ([[2, 4], [0], [1], [7], [3, 6], [5]] :: ·) ++
  out263.map ([[2], [4], [0, 1], [7], [3, 6], [5]] :: ·) ++
  out264.map ([[2], [4], [0], [1, 7], [3, 6], [5]] :: ·) ++
  out265.map ([[2, 4], [0, 1, 7], [3, 6], [5]] :: ·) ++ [])

theorem checked266 : fastSearch 5 11 [2, 4, 0, 1, 7, 3, 6, 5] = out266 := by
  rewrite [fastSearch_step, next266]
  have terminal : [2, 4, 0, 1, 7, 3, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2, 4], [0, 1], [7], [3], [6], [5]] = [4, 2, 1, 0, 7, 3, 6, 5] := rfl
  have step1 : afterEvent [[2, 4], [0], [1, 7], [3], [6], [5]] = [4, 2, 0, 7, 1, 3, 6, 5] := rfl
  have step2 : afterEvent [[2], [4], [0, 1, 7], [3], [6], [5]] = [2, 4, 7, 1, 0, 3, 6, 5] := rfl
  have step3 : afterEvent [[2, 4], [0], [1], [7], [3, 6], [5]] = [4, 2, 0, 1, 7, 6, 3, 5] := rfl
  have step4 : afterEvent [[2], [4], [0, 1], [7], [3, 6], [5]] = [2, 4, 1, 0, 7, 6, 3, 5] := rfl
  have step5 : afterEvent [[2], [4], [0], [1, 7], [3, 6], [5]] = [2, 4, 0, 7, 1, 6, 3, 5] := rfl
  have step6 : afterEvent [[2, 4], [0, 1, 7], [3, 6], [5]] = [4, 2, 7, 1, 0, 6, 3, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked259, checked260, checked261, checked262, checked263, checked264, checked265, out266, List.append_assoc]

def out268 : List Schedule := [] ++ (out207.map ([[2], [0, 4], [1, 3], [7], [6], [5]] :: ·) ++
  out266.map ([[2], [0, 4], [1], [3, 7], [6], [5]] :: ·) ++
  out267.map ([[2], [0], [4], [1, 3, 7], [6], [5]] :: ·) ++ [])

theorem checked268 : fastSearch 5 12 [2, 0, 4, 1, 3, 7, 6, 5] = out268 := by
  rewrite [fastSearch_step, next268]
  have terminal : [2, 0, 4, 1, 3, 7, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 4], [1, 3], [7], [6], [5]] = [2, 4, 0, 3, 1, 7, 6, 5] := rfl
  have step1 : afterEvent [[2], [0, 4], [1], [3, 7], [6], [5]] = [2, 4, 0, 1, 7, 3, 6, 5] := rfl
  have step2 : afterEvent [[2], [0], [4], [1, 3, 7], [6], [5]] = [2, 0, 4, 7, 3, 1, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked207, checked266, checked267, out268, List.append_assoc]

def out272 : List Schedule := [] ++ (out211.map ([[0, 2], [1, 4], [3], [5], [6], [7]] :: ·) ++
  out218.map ([[0], [2], [1], [4], [3, 5, 6], [7]] :: ·) ++
  out222.map ([[0, 2], [1, 4], [3, 5, 6], [7]] :: ·) ++
  out228.map ([[0, 2], [1], [4], [3], [5], [6, 7]] :: ·) ++
  out246.map ([[0], [2], [1, 4], [3], [5], [6, 7]] :: ·) ++
  out258.map ([[0, 2], [1, 4], [3, 5], [6, 7]] :: ·) ++
  out268.map ([[0, 2], [1, 4], [3], [5, 6, 7]] :: ·) ++
  out269.map ([[0, 2], [1], [4], [3, 5, 6, 7]] :: ·) ++
  out270.map ([[0], [2], [1, 4], [3, 5, 6, 7]] :: ·) ++
  out271.map ([[0, 2], [1, 4], [3, 5, 6, 7]] :: ·) ++ [])

theorem checked272 : fastSearch 5 13 [0, 2, 1, 4, 3, 5, 6, 7] = out272 := by
  rewrite [fastSearch_step, next272]
  have terminal : [0, 2, 1, 4, 3, 5, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2], [1, 4], [3], [5], [6], [7]] = [2, 0, 4, 1, 3, 5, 6, 7] := rfl
  have step1 : afterEvent [[0], [2], [1], [4], [3, 5, 6], [7]] = [0, 2, 1, 4, 6, 5, 3, 7] := rfl
  have step2 : afterEvent [[0, 2], [1, 4], [3, 5, 6], [7]] = [2, 0, 4, 1, 6, 5, 3, 7] := rfl
  have step3 : afterEvent [[0, 2], [1], [4], [3], [5], [6, 7]] = [2, 0, 1, 4, 3, 5, 7, 6] := rfl
  have step4 : afterEvent [[0], [2], [1, 4], [3], [5], [6, 7]] = [0, 2, 4, 1, 3, 5, 7, 6] := rfl
  have step5 : afterEvent [[0, 2], [1, 4], [3, 5], [6, 7]] = [2, 0, 4, 1, 5, 3, 7, 6] := rfl
  have step6 : afterEvent [[0, 2], [1, 4], [3], [5, 6, 7]] = [2, 0, 4, 1, 3, 7, 6, 5] := rfl
  have step7 : afterEvent [[0, 2], [1], [4], [3, 5, 6, 7]] = [2, 0, 1, 4, 7, 6, 5, 3] := rfl
  have step8 : afterEvent [[0], [2], [1, 4], [3, 5, 6, 7]] = [0, 2, 4, 1, 7, 6, 5, 3] := rfl
  have step9 : afterEvent [[0, 2], [1, 4], [3, 5, 6, 7]] = [2, 0, 4, 1, 7, 6, 5, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked211, checked218, checked222, checked228, checked246, checked258, checked268, checked269, checked270, checked271, out272, List.append_assoc]

def out283 : List Schedule := [] ++ (out276.map ([[0, 1, 4], [3], [6], [5], [2], [7]] :: ·) ++
  out277.map ([[0, 1], [4], [3, 6], [5], [2], [7]] :: ·) ++
  out278.map ([[0], [1, 4], [3, 6], [5], [2], [7]] :: ·) ++
  out279.map ([[0, 1], [4], [3], [6], [5], [2, 7]] :: ·) ++
  out280.map ([[0], [1, 4], [3], [6], [5], [2, 7]] :: ·) ++
  out281.map ([[0], [1], [4], [3, 6], [5], [2, 7]] :: ·) ++
  out282.map ([[0, 1, 4], [3, 6], [5], [2, 7]] :: ·) ++ [])

theorem checked283 : fastSearch 5 12 [0, 1, 4, 3, 6, 5, 2, 7] = out283 := by
  rewrite [fastSearch_step, next283]
  have terminal : [0, 1, 4, 3, 6, 5, 2, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 4], [3], [6], [5], [2], [7]] = [4, 1, 0, 3, 6, 5, 2, 7] := rfl
  have step1 : afterEvent [[0, 1], [4], [3, 6], [5], [2], [7]] = [1, 0, 4, 6, 3, 5, 2, 7] := rfl
  have step2 : afterEvent [[0], [1, 4], [3, 6], [5], [2], [7]] = [0, 4, 1, 6, 3, 5, 2, 7] := rfl
  have step3 : afterEvent [[0, 1], [4], [3], [6], [5], [2, 7]] = [1, 0, 4, 3, 6, 5, 7, 2] := rfl
  have step4 : afterEvent [[0], [1, 4], [3], [6], [5], [2, 7]] = [0, 4, 1, 3, 6, 5, 7, 2] := rfl
  have step5 : afterEvent [[0], [1], [4], [3, 6], [5], [2, 7]] = [0, 1, 4, 6, 3, 5, 7, 2] := rfl
  have step6 : afterEvent [[0, 1, 4], [3, 6], [5], [2, 7]] = [4, 1, 0, 6, 3, 5, 7, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked276, checked277, checked278, checked279, checked280, checked281, checked282, out283, List.append_assoc]

def out289 : List Schedule := [] ++ (out286.map ([[0, 4], [1, 3], [2], [5], [7], [6]] :: ·) ++
  out287.map ([[0], [4], [1], [3], [2, 5, 7], [6]] :: ·) ++
  out288.map ([[0, 4], [1, 3], [2, 5, 7], [6]] :: ·) ++ [])

theorem checked289 : fastSearch 5 12 [0, 4, 1, 3, 2, 5, 7, 6] = out289 := by
  rewrite [fastSearch_step, next289]
  have terminal : [0, 4, 1, 3, 2, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 4], [1, 3], [2], [5], [7], [6]] = [4, 0, 3, 1, 2, 5, 7, 6] := rfl
  have step1 : afterEvent [[0], [4], [1], [3], [2, 5, 7], [6]] = [0, 4, 1, 3, 7, 5, 2, 6] := rfl
  have step2 : afterEvent [[0, 4], [1, 3], [2, 5, 7], [6]] = [4, 0, 3, 1, 7, 5, 2, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked286, checked287, checked288, out289, List.append_assoc]

def out294 : List Schedule := [] ++ (out273.map ([[0, 1, 4], [3], [2], [5], [6], [7]] :: ·) ++
  out274.map ([[0, 1, 4], [3], [2, 5], [6], [7]] :: ·) ++
  out275.map ([[0, 1, 4], [3], [2], [5, 6], [7]] :: ·) ++
  out283.map ([[0], [1], [4], [3], [2, 5, 6], [7]] :: ·) ++
  out284.map ([[0, 1, 4], [3], [2, 5, 6], [7]] :: ·) ++
  out285.map ([[0, 1], [4], [3], [2], [5], [6, 7]] :: ·) ++
  out289.map ([[0], [1, 4], [3], [2], [5], [6, 7]] :: ·) ++
  out290.map ([[0, 1, 4], [3], [2], [5, 6, 7]] :: ·) ++
  out291.map ([[0, 1], [4], [3], [2, 5, 6, 7]] :: ·) ++
  out292.map ([[0], [1, 4], [3], [2, 5, 6, 7]] :: ·) ++
  out293.map ([[0, 1, 4], [3], [2, 5, 6, 7]] :: ·) ++ [])

theorem checked294 : fastSearch 5 13 [0, 1, 4, 3, 2, 5, 6, 7] = out294 := by
  rewrite [fastSearch_step, next294]
  have terminal : [0, 1, 4, 3, 2, 5, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 4], [3], [2], [5], [6], [7]] = [4, 1, 0, 3, 2, 5, 6, 7] := rfl
  have step1 : afterEvent [[0, 1, 4], [3], [2, 5], [6], [7]] = [4, 1, 0, 3, 5, 2, 6, 7] := rfl
  have step2 : afterEvent [[0, 1, 4], [3], [2], [5, 6], [7]] = [4, 1, 0, 3, 2, 6, 5, 7] := rfl
  have step3 : afterEvent [[0], [1], [4], [3], [2, 5, 6], [7]] = [0, 1, 4, 3, 6, 5, 2, 7] := rfl
  have step4 : afterEvent [[0, 1, 4], [3], [2, 5, 6], [7]] = [4, 1, 0, 3, 6, 5, 2, 7] := rfl
  have step5 : afterEvent [[0, 1], [4], [3], [2], [5], [6, 7]] = [1, 0, 4, 3, 2, 5, 7, 6] := rfl
  have step6 : afterEvent [[0], [1, 4], [3], [2], [5], [6, 7]] = [0, 4, 1, 3, 2, 5, 7, 6] := rfl
  have step7 : afterEvent [[0, 1, 4], [3], [2], [5, 6, 7]] = [4, 1, 0, 3, 2, 7, 6, 5] := rfl
  have step8 : afterEvent [[0, 1], [4], [3], [2, 5, 6, 7]] = [1, 0, 4, 3, 7, 6, 5, 2] := rfl
  have step9 : afterEvent [[0], [1, 4], [3], [2, 5, 6, 7]] = [0, 4, 1, 3, 7, 6, 5, 2] := rfl
  have step10 : afterEvent [[0, 1, 4], [3], [2, 5, 6, 7]] = [4, 1, 0, 3, 7, 6, 5, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked273, checked274, checked275, checked283, checked284, checked285, checked289, checked290, checked291, checked292, checked293, out294, List.append_assoc]

def out299 : List Schedule := [] ++ (out296.map ([[2], [1], [3], [0, 5, 6], [4], [7]] :: ·) ++
  out297.map ([[2], [1, 3], [0], [5], [6], [4, 7]] :: ·) ++
  out298.map ([[2], [1, 3], [0, 5, 6], [4, 7]] :: ·) ++ [])

theorem checked299 : fastSearch 5 12 [2, 1, 3, 0, 5, 6, 4, 7] = out299 := by
  rewrite [fastSearch_step, next299]
  have terminal : [2, 1, 3, 0, 5, 6, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [3], [0, 5, 6], [4], [7]] = [2, 1, 3, 6, 5, 0, 4, 7] := rfl
  have step1 : afterEvent [[2], [1, 3], [0], [5], [6], [4, 7]] = [2, 3, 1, 0, 5, 6, 7, 4] := rfl
  have step2 : afterEvent [[2], [1, 3], [0, 5, 6], [4, 7]] = [2, 3, 1, 6, 5, 0, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked296, checked297, checked298, out299, List.append_assoc]

def out304 : List Schedule := [] ++ (out299.map ([[2], [1], [0, 3], [5], [4, 6], [7]] :: ·) ++
  out300.map ([[2], [1], [0, 3], [5], [4], [6, 7]] :: ·) ++
  out301.map ([[2], [1], [0], [3], [5], [4, 6, 7]] :: ·) ++
  out302.map ([[2], [1], [0], [3, 5], [4, 6, 7]] :: ·) ++
  out303.map ([[2], [1], [0, 3, 5], [4, 6, 7]] :: ·) ++ [])

theorem checked304 : fastSearch 5 13 [2, 1, 0, 3, 5, 4, 6, 7] = out304 := by
  rewrite [fastSearch_step, next304]
  have terminal : [2, 1, 0, 3, 5, 4, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0, 3], [5], [4, 6], [7]] = [2, 1, 3, 0, 5, 6, 4, 7] := rfl
  have step1 : afterEvent [[2], [1], [0, 3], [5], [4], [6, 7]] = [2, 1, 3, 0, 5, 4, 7, 6] := rfl
  have step2 : afterEvent [[2], [1], [0], [3], [5], [4, 6, 7]] = [2, 1, 0, 3, 5, 7, 6, 4] := rfl
  have step3 : afterEvent [[2], [1], [0], [3, 5], [4, 6, 7]] = [2, 1, 0, 5, 3, 7, 6, 4] := rfl
  have step4 : afterEvent [[2], [1], [0, 3, 5], [4, 6, 7]] = [2, 1, 5, 3, 0, 7, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4]
  simp only [checked299, checked300, checked301, checked302, checked303, out304, List.append_assoc]

def out308 : List Schedule := [] ++ (out305.map ([[3], [0], [2], [1, 5, 6], [4], [7]] :: ·) ++
  out306.map ([[3], [0, 2], [1], [5], [6], [4, 7]] :: ·) ++
  out307.map ([[3], [0, 2], [1, 5, 6], [4, 7]] :: ·) ++ [])

theorem checked308 : fastSearch 5 12 [3, 0, 2, 1, 5, 6, 4, 7] = out308 := by
  rewrite [fastSearch_step, next308]
  have terminal : [3, 0, 2, 1, 5, 6, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [0], [2], [1, 5, 6], [4], [7]] = [3, 0, 2, 6, 5, 1, 4, 7] := rfl
  have step1 : afterEvent [[3], [0, 2], [1], [5], [6], [4, 7]] = [3, 2, 0, 1, 5, 6, 7, 4] := rfl
  have step2 : afterEvent [[3], [0, 2], [1, 5, 6], [4, 7]] = [3, 2, 0, 6, 5, 1, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked305, checked306, checked307, out308, List.append_assoc]

def out312 : List Schedule := [] ++ (out308.map ([[0, 3], [2], [1], [5], [4, 6], [7]] :: ·) ++
  out309.map ([[0, 3], [2], [1], [5], [4], [6, 7]] :: ·) ++
  out310.map ([[0], [3], [2], [1], [5], [4, 6, 7]] :: ·) ++
  out311.map ([[0], [3], [2], [1, 5], [4, 6, 7]] :: ·) ++ [])

theorem checked312 : fastSearch 5 13 [0, 3, 2, 1, 5, 4, 6, 7] = out312 := by
  rewrite [fastSearch_step, next312]
  have terminal : [0, 3, 2, 1, 5, 4, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [2], [1], [5], [4, 6], [7]] = [3, 0, 2, 1, 5, 6, 4, 7] := rfl
  have step1 : afterEvent [[0, 3], [2], [1], [5], [4], [6, 7]] = [3, 0, 2, 1, 5, 4, 7, 6] := rfl
  have step2 : afterEvent [[0], [3], [2], [1], [5], [4, 6, 7]] = [0, 3, 2, 1, 5, 7, 6, 4] := rfl
  have step3 : afterEvent [[0], [3], [2], [1, 5], [4, 6, 7]] = [0, 3, 2, 5, 1, 7, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked308, checked309, checked310, checked311, out312, List.append_assoc]

def out323 : List Schedule := [] ++ (out320.map ([[2], [1, 4], [3], [0, 6], [7], [5]] :: ·) ++
  out321.map ([[2], [1, 4], [3], [0], [6, 7], [5]] :: ·) ++
  out322.map ([[2], [1], [4], [3], [0, 6, 7], [5]] :: ·) ++ [])

theorem checked323 : fastSearch 5 12 [2, 1, 4, 3, 0, 6, 7, 5] = out323 := by
  rewrite [fastSearch_step, next323]
  have terminal : [2, 1, 4, 3, 0, 6, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 4], [3], [0, 6], [7], [5]] = [2, 4, 1, 3, 6, 0, 7, 5] := rfl
  have step1 : afterEvent [[2], [1, 4], [3], [0], [6, 7], [5]] = [2, 4, 1, 3, 0, 7, 6, 5] := rfl
  have step2 : afterEvent [[2], [1], [4], [3], [0, 6, 7], [5]] = [2, 1, 4, 3, 7, 6, 0, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked320, checked321, checked322, out323, List.append_assoc]

def out326 : List Schedule := [] ++ (out1.map ([[2], [1], [0, 3, 4], [6], [5], [7]] :: ·) ++
  out318.map ([[2], [1], [0, 3], [4, 6], [5], [7]] :: ·) ++
  out319.map ([[2], [1], [0], [3, 4, 6], [5], [7]] :: ·) ++
  out323.map ([[2], [1], [0, 3, 4], [6], [5, 7]] :: ·) ++
  out324.map ([[2], [1], [0], [3, 4, 6], [5, 7]] :: ·) ++
  out325.map ([[2], [1], [0, 3, 4, 6], [5, 7]] :: ·) ++ [])

theorem checked326 : fastSearch 5 13 [2, 1, 0, 3, 4, 6, 5, 7] = out326 := by
  rewrite [fastSearch_step, next326]
  have terminal : [2, 1, 0, 3, 4, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0, 3, 4], [6], [5], [7]] = [2, 1, 4, 3, 0, 6, 5, 7] := rfl
  have step1 : afterEvent [[2], [1], [0, 3], [4, 6], [5], [7]] = [2, 1, 3, 0, 6, 4, 5, 7] := rfl
  have step2 : afterEvent [[2], [1], [0], [3, 4, 6], [5], [7]] = [2, 1, 0, 6, 4, 3, 5, 7] := rfl
  have step3 : afterEvent [[2], [1], [0, 3, 4], [6], [5, 7]] = [2, 1, 4, 3, 0, 6, 7, 5] := rfl
  have step4 : afterEvent [[2], [1], [0], [3, 4, 6], [5, 7]] = [2, 1, 0, 6, 4, 3, 7, 5] := rfl
  have step5 : afterEvent [[2], [1], [0, 3, 4, 6], [5, 7]] = [2, 1, 6, 4, 3, 0, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5]
  simp only [checked1, checked318, checked319, checked323, checked324, checked325, out326, List.append_assoc]

def out330 : List Schedule := [] ++ (out103.map ([[3], [0, 2, 4], [1], [6], [5], [7]] :: ·) ++
  out327.map ([[3], [0, 2], [4], [1, 6], [5], [7]] :: ·) ++
  out328.map ([[3], [0], [2, 4], [1, 6], [5], [7]] :: ·) ++
  out329.map ([[3], [0, 2, 4], [1], [6], [5, 7]] :: ·) ++ [])

theorem checked330 : fastSearch 5 12 [3, 0, 2, 4, 1, 6, 5, 7] = out330 := by
  rewrite [fastSearch_step, next330]
  have terminal : [3, 0, 2, 4, 1, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [0, 2, 4], [1], [6], [5], [7]] = [3, 4, 2, 0, 1, 6, 5, 7] := rfl
  have step1 : afterEvent [[3], [0, 2], [4], [1, 6], [5], [7]] = [3, 2, 0, 4, 6, 1, 5, 7] := rfl
  have step2 : afterEvent [[3], [0], [2, 4], [1, 6], [5], [7]] = [3, 0, 4, 2, 6, 1, 5, 7] := rfl
  have step3 : afterEvent [[3], [0, 2, 4], [1], [6], [5, 7]] = [3, 4, 2, 0, 1, 6, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked103, checked327, checked328, checked329, out330, List.append_assoc]

def out336 : List Schedule := [] ++ (out333.map ([[0, 3], [2, 6], [4], [1], [7], [5]] :: ·) ++
  out334.map ([[0, 3], [2], [6], [4], [1, 7], [5]] :: ·) ++
  out335.map ([[0], [3], [2, 6], [4], [1, 7], [5]] :: ·) ++ [])

theorem checked336 : fastSearch 5 12 [0, 3, 2, 6, 4, 1, 7, 5] = out336 := by
  rewrite [fastSearch_step, next336]
  have terminal : [0, 3, 2, 6, 4, 1, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [2, 6], [4], [1], [7], [5]] = [3, 0, 6, 2, 4, 1, 7, 5] := rfl
  have step1 : afterEvent [[0, 3], [2], [6], [4], [1, 7], [5]] = [3, 0, 2, 6, 4, 7, 1, 5] := rfl
  have step2 : afterEvent [[0], [3], [2, 6], [4], [1, 7], [5]] = [0, 3, 6, 2, 4, 7, 1, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked333, checked334, checked335, out336, List.append_assoc]

def out337 : List Schedule := [] ++ (out330.map ([[0, 3], [2], [1, 4], [6], [5], [7]] :: ·) ++
  out331.map ([[0, 3], [2], [1], [4, 6], [5], [7]] :: ·) ++
  out332.map ([[0], [3], [2], [1, 4, 6], [5], [7]] :: ·) ++
  out336.map ([[0], [3], [2], [1, 4, 6], [5, 7]] :: ·) ++ [])

theorem checked337 : fastSearch 5 13 [0, 3, 2, 1, 4, 6, 5, 7] = out337 := by
  rewrite [fastSearch_step, next337]
  have terminal : [0, 3, 2, 1, 4, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [2], [1, 4], [6], [5], [7]] = [3, 0, 2, 4, 1, 6, 5, 7] := rfl
  have step1 : afterEvent [[0, 3], [2], [1], [4, 6], [5], [7]] = [3, 0, 2, 1, 6, 4, 5, 7] := rfl
  have step2 : afterEvent [[0], [3], [2], [1, 4, 6], [5], [7]] = [0, 3, 2, 6, 4, 1, 5, 7] := rfl
  have step3 : afterEvent [[0], [3], [2], [1, 4, 6], [5, 7]] = [0, 3, 2, 6, 4, 1, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked330, checked331, checked332, checked336, out337, List.append_assoc]

def out350 : List Schedule := [] ++ (out340.map ([[0, 4], [1, 3], [6], [2], [5], [7]] :: ·) ++
  out341.map ([[0, 4], [1], [3, 6], [2], [5], [7]] :: ·) ++
  out342.map ([[0], [4], [1, 3, 6], [2], [5], [7]] :: ·) ++
  out343.map ([[0], [4], [1, 3, 6], [2, 5], [7]] :: ·) ++
  out344.map ([[0], [4], [1, 3, 6], [2], [5, 7]] :: ·) ++
  out345.map ([[0], [4], [1], [3], [6], [2, 5, 7]] :: ·) ++
  out346.map ([[0, 4], [1, 3], [6], [2, 5, 7]] :: ·) ++
  out347.map ([[0, 4], [1], [3, 6], [2, 5, 7]] :: ·) ++
  out348.map ([[0], [4], [1, 3, 6], [2, 5, 7]] :: ·) ++
  out349.map ([[0, 4], [1, 3, 6], [2, 5, 7]] :: ·) ++ [])

theorem checked350 : fastSearch 5 12 [0, 4, 1, 3, 6, 2, 5, 7] = out350 := by
  rewrite [fastSearch_step, next350]
  have terminal : [0, 4, 1, 3, 6, 2, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 4], [1, 3], [6], [2], [5], [7]] = [4, 0, 3, 1, 6, 2, 5, 7] := rfl
  have step1 : afterEvent [[0, 4], [1], [3, 6], [2], [5], [7]] = [4, 0, 1, 6, 3, 2, 5, 7] := rfl
  have step2 : afterEvent [[0], [4], [1, 3, 6], [2], [5], [7]] = [0, 4, 6, 3, 1, 2, 5, 7] := rfl
  have step3 : afterEvent [[0], [4], [1, 3, 6], [2, 5], [7]] = [0, 4, 6, 3, 1, 5, 2, 7] := rfl
  have step4 : afterEvent [[0], [4], [1, 3, 6], [2], [5, 7]] = [0, 4, 6, 3, 1, 2, 7, 5] := rfl
  have step5 : afterEvent [[0], [4], [1], [3], [6], [2, 5, 7]] = [0, 4, 1, 3, 6, 7, 5, 2] := rfl
  have step6 : afterEvent [[0, 4], [1, 3], [6], [2, 5, 7]] = [4, 0, 3, 1, 6, 7, 5, 2] := rfl
  have step7 : afterEvent [[0, 4], [1], [3, 6], [2, 5, 7]] = [4, 0, 1, 6, 3, 7, 5, 2] := rfl
  have step8 : afterEvent [[0], [4], [1, 3, 6], [2, 5, 7]] = [0, 4, 6, 3, 1, 7, 5, 2] := rfl
  have step9 : afterEvent [[0, 4], [1, 3, 6], [2, 5, 7]] = [4, 0, 6, 3, 1, 7, 5, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked340, checked341, checked342, checked343, checked344, checked345, checked346, checked347, checked348, checked349, out350, List.append_assoc]

def out352 : List Schedule := [] ++ (out275.map ([[0, 1, 4], [3], [2], [6], [5], [7]] :: ·) ++
  out339.map ([[0, 1], [4], [3], [2, 6], [5], [7]] :: ·) ++
  out350.map ([[0], [1, 4], [3], [2, 6], [5], [7]] :: ·) ++
  out351.map ([[0, 1, 4], [3], [2], [6], [5, 7]] :: ·) ++ [])

theorem checked352 : fastSearch 5 13 [0, 1, 4, 3, 2, 6, 5, 7] = out352 := by
  rewrite [fastSearch_step, next352]
  have terminal : [0, 1, 4, 3, 2, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 4], [3], [2], [6], [5], [7]] = [4, 1, 0, 3, 2, 6, 5, 7] := rfl
  have step1 : afterEvent [[0, 1], [4], [3], [2, 6], [5], [7]] = [1, 0, 4, 3, 6, 2, 5, 7] := rfl
  have step2 : afterEvent [[0], [1, 4], [3], [2, 6], [5], [7]] = [0, 4, 1, 3, 6, 2, 5, 7] := rfl
  have step3 : afterEvent [[0, 1, 4], [3], [2], [6], [5, 7]] = [4, 1, 0, 3, 2, 6, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked275, checked339, checked350, checked351, out352, List.append_assoc]

def out359 : List Schedule := [] ++ (out355.map ([[1], [0, 2, 6], [3], [5], [4], [7]] :: ·) ++
  out356.map ([[1], [0, 2, 6], [3, 5], [4], [7]] :: ·) ++
  out357.map ([[1], [0, 2], [6], [3], [5], [4, 7]] :: ·) ++
  out358.map ([[1], [0], [2, 6], [3], [5], [4, 7]] :: ·) ++ [])

theorem checked359 : fastSearch 5 12 [1, 0, 2, 6, 3, 5, 4, 7] = out359 := by
  rewrite [fastSearch_step, next359]
  have terminal : [1, 0, 2, 6, 3, 5, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 6], [3], [5], [4], [7]] = [1, 6, 2, 0, 3, 5, 4, 7] := rfl
  have step1 : afterEvent [[1], [0, 2, 6], [3, 5], [4], [7]] = [1, 6, 2, 0, 5, 3, 4, 7] := rfl
  have step2 : afterEvent [[1], [0, 2], [6], [3], [5], [4, 7]] = [1, 2, 0, 6, 3, 5, 7, 4] := rfl
  have step3 : afterEvent [[1], [0], [2, 6], [3], [5], [4, 7]] = [1, 0, 6, 2, 3, 5, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked355, checked356, checked357, checked358, out359, List.append_assoc]

def out364 : List Schedule := [] ++ (out360.map ([[0, 2], [1, 6], [3], [5], [4], [7]] :: ·) ++
  out361.map ([[0, 2], [1], [6], [3], [5], [4, 7]] :: ·) ++
  out362.map ([[0], [2], [1, 6], [3], [5], [4, 7]] :: ·) ++
  out363.map ([[0, 2], [1, 6], [3, 5], [4, 7]] :: ·) ++ [])

theorem checked364 : fastSearch 5 12 [0, 2, 1, 6, 3, 5, 4, 7] = out364 := by
  rewrite [fastSearch_step, next364]
  have terminal : [0, 2, 1, 6, 3, 5, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2], [1, 6], [3], [5], [4], [7]] = [2, 0, 6, 1, 3, 5, 4, 7] := rfl
  have step1 : afterEvent [[0, 2], [1], [6], [3], [5], [4, 7]] = [2, 0, 1, 6, 3, 5, 7, 4] := rfl
  have step2 : afterEvent [[0], [2], [1, 6], [3], [5], [4, 7]] = [0, 2, 6, 1, 3, 5, 7, 4] := rfl
  have step3 : afterEvent [[0, 2], [1, 6], [3, 5], [4, 7]] = [2, 0, 6, 1, 5, 3, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked360, checked361, checked362, checked363, out364, List.append_assoc]

def out371 : List Schedule := [] ++ (out368.map ([[0, 2], [1, 3], [6], [5], [7], [4]] :: ·) ++
  out361.map ([[0, 2], [1], [3, 6], [5], [7], [4]] :: ·) ++
  out369.map ([[0], [2], [1, 3, 6], [5], [7], [4]] :: ·) ++
  out370.map ([[0], [2], [1, 3, 6], [5, 7], [4]] :: ·) ++ [])

theorem checked371 : fastSearch 5 12 [0, 2, 1, 3, 6, 5, 7, 4] = out371 := by
  rewrite [fastSearch_step, next371]
  have terminal : [0, 2, 1, 3, 6, 5, 7, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2], [1, 3], [6], [5], [7], [4]] = [2, 0, 3, 1, 6, 5, 7, 4] := rfl
  have step1 : afterEvent [[0, 2], [1], [3, 6], [5], [7], [4]] = [2, 0, 1, 6, 3, 5, 7, 4] := rfl
  have step2 : afterEvent [[0], [2], [1, 3, 6], [5], [7], [4]] = [0, 2, 6, 3, 1, 5, 7, 4] := rfl
  have step3 : afterEvent [[0], [2], [1, 3, 6], [5, 7], [4]] = [0, 2, 6, 3, 1, 7, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked368, checked361, checked369, checked370, out371, List.append_assoc]

def out375 : List Schedule := [] ++ (out372.map ([[0, 1, 3], [2], [6], [5], [7], [4]] :: ·) ++
  out61.map ([[0, 1], [3], [2, 6], [5], [7], [4]] :: ·) ++
  out373.map ([[0], [1, 3], [2, 6], [5], [7], [4]] :: ·) ++
  out374.map ([[0, 1, 3], [2], [6], [5, 7], [4]] :: ·) ++ [])

theorem checked375 : fastSearch 5 12 [0, 1, 3, 2, 6, 5, 7, 4] = out375 := by
  rewrite [fastSearch_step, next375]
  have terminal : [0, 1, 3, 2, 6, 5, 7, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 3], [2], [6], [5], [7], [4]] = [3, 1, 0, 2, 6, 5, 7, 4] := rfl
  have step1 : afterEvent [[0, 1], [3], [2, 6], [5], [7], [4]] = [1, 0, 3, 6, 2, 5, 7, 4] := rfl
  have step2 : afterEvent [[0], [1, 3], [2, 6], [5], [7], [4]] = [0, 3, 1, 6, 2, 5, 7, 4] := rfl
  have step3 : afterEvent [[0, 1, 3], [2], [6], [5, 7], [4]] = [3, 1, 0, 2, 6, 7, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked372, checked61, checked373, checked374, out375, List.append_assoc]

def out389 : List Schedule := [] ++ (out376.map ([[0, 1, 2], [6], [3], [5], [7], [4]] :: ·) ++
  out358.map ([[0, 1], [2, 6], [3], [5], [7], [4]] :: ·) ++
  out377.map ([[0], [1, 2, 6], [3], [5], [7], [4]] :: ·) ++
  out378.map ([[0, 1, 2], [6], [3, 5], [7], [4]] :: ·) ++
  out379.map ([[0], [1, 2, 6], [3, 5], [7], [4]] :: ·) ++
  out380.map ([[0, 1, 2, 6], [3, 5], [7], [4]] :: ·) ++
  out381.map ([[0, 1, 2], [6], [3], [5, 7], [4]] :: ·) ++
  out382.map ([[0], [1, 2, 6], [3], [5, 7], [4]] :: ·) ++
  out383.map ([[0, 1, 2, 6], [3], [5, 7], [4]] :: ·) ++
  out384.map ([[0], [1], [2], [6], [3, 5, 7], [4]] :: ·) ++
  out385.map ([[0, 1, 2], [6], [3, 5, 7], [4]] :: ·) ++
  out386.map ([[0, 1], [2, 6], [3, 5, 7], [4]] :: ·) ++
  out387.map ([[0], [1, 2, 6], [3, 5, 7], [4]] :: ·) ++
  out388.map ([[0, 1, 2, 6], [3, 5, 7], [4]] :: ·) ++ [])

theorem checked389 : fastSearch 5 12 [0, 1, 2, 6, 3, 5, 7, 4] = out389 := by
  rewrite [fastSearch_step, next389]
  have terminal : [0, 1, 2, 6, 3, 5, 7, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 2], [6], [3], [5], [7], [4]] = [2, 1, 0, 6, 3, 5, 7, 4] := rfl
  have step1 : afterEvent [[0, 1], [2, 6], [3], [5], [7], [4]] = [1, 0, 6, 2, 3, 5, 7, 4] := rfl
  have step2 : afterEvent [[0], [1, 2, 6], [3], [5], [7], [4]] = [0, 6, 2, 1, 3, 5, 7, 4] := rfl
  have step3 : afterEvent [[0, 1, 2], [6], [3, 5], [7], [4]] = [2, 1, 0, 6, 5, 3, 7, 4] := rfl
  have step4 : afterEvent [[0], [1, 2, 6], [3, 5], [7], [4]] = [0, 6, 2, 1, 5, 3, 7, 4] := rfl
  have step5 : afterEvent [[0, 1, 2, 6], [3, 5], [7], [4]] = [6, 2, 1, 0, 5, 3, 7, 4] := rfl
  have step6 : afterEvent [[0, 1, 2], [6], [3], [5, 7], [4]] = [2, 1, 0, 6, 3, 7, 5, 4] := rfl
  have step7 : afterEvent [[0], [1, 2, 6], [3], [5, 7], [4]] = [0, 6, 2, 1, 3, 7, 5, 4] := rfl
  have step8 : afterEvent [[0, 1, 2, 6], [3], [5, 7], [4]] = [6, 2, 1, 0, 3, 7, 5, 4] := rfl
  have step9 : afterEvent [[0], [1], [2], [6], [3, 5, 7], [4]] = [0, 1, 2, 6, 7, 5, 3, 4] := rfl
  have step10 : afterEvent [[0, 1, 2], [6], [3, 5, 7], [4]] = [2, 1, 0, 6, 7, 5, 3, 4] := rfl
  have step11 : afterEvent [[0, 1], [2, 6], [3, 5, 7], [4]] = [1, 0, 6, 2, 7, 5, 3, 4] := rfl
  have step12 : afterEvent [[0], [1, 2, 6], [3, 5, 7], [4]] = [0, 6, 2, 1, 7, 5, 3, 4] := rfl
  have step13 : afterEvent [[0, 1, 2, 6], [3, 5, 7], [4]] = [6, 2, 1, 0, 7, 5, 3, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]
  simp only [checked376, checked358, checked377, checked378, checked379, checked380, checked381, checked382, checked383, checked384, checked385, checked386, checked387, checked388, out389, List.append_assoc]

def out392 : List Schedule := [] ++ (out2.map ([[0, 1, 2], [3], [6], [5], [4], [7]] :: ·) ++
  out62.map ([[0, 1], [2, 3], [6], [5], [4], [7]] :: ·) ++
  out113.map ([[0], [1, 2, 3], [6], [5], [4], [7]] :: ·) ++
  out359.map ([[0, 1], [2], [3, 6], [5], [4], [7]] :: ·) ++
  out364.map ([[0], [1, 2], [3, 6], [5], [4], [7]] :: ·) ++
  out365.map ([[0], [1], [2, 3, 6], [5], [4], [7]] :: ·) ++
  out366.map ([[0, 1, 2, 3, 6], [5], [4], [7]] :: ·) ++
  out367.map ([[0, 1], [2], [3], [6], [5], [4, 7]] :: ·) ++
  out371.map ([[0], [1, 2], [3], [6], [5], [4, 7]] :: ·) ++
  out375.map ([[0], [1], [2, 3], [6], [5], [4, 7]] :: ·) ++
  out389.map ([[0], [1], [2], [3, 6], [5], [4, 7]] :: ·) ++
  out390.map ([[0, 1, 2], [3, 6], [5], [4, 7]] :: ·) ++
  out391.map ([[0, 1], [2, 3, 6], [5], [4, 7]] :: ·) ++ [])

theorem checked392 : fastSearch 5 13 [0, 1, 2, 3, 6, 5, 4, 7] = out392 := by
  rewrite [fastSearch_step, next392]
  have terminal : [0, 1, 2, 3, 6, 5, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 2], [3], [6], [5], [4], [7]] = [2, 1, 0, 3, 6, 5, 4, 7] := rfl
  have step1 : afterEvent [[0, 1], [2, 3], [6], [5], [4], [7]] = [1, 0, 3, 2, 6, 5, 4, 7] := rfl
  have step2 : afterEvent [[0], [1, 2, 3], [6], [5], [4], [7]] = [0, 3, 2, 1, 6, 5, 4, 7] := rfl
  have step3 : afterEvent [[0, 1], [2], [3, 6], [5], [4], [7]] = [1, 0, 2, 6, 3, 5, 4, 7] := rfl
  have step4 : afterEvent [[0], [1, 2], [3, 6], [5], [4], [7]] = [0, 2, 1, 6, 3, 5, 4, 7] := rfl
  have step5 : afterEvent [[0], [1], [2, 3, 6], [5], [4], [7]] = [0, 1, 6, 3, 2, 5, 4, 7] := rfl
  have step6 : afterEvent [[0, 1, 2, 3, 6], [5], [4], [7]] = [6, 3, 2, 1, 0, 5, 4, 7] := rfl
  have step7 : afterEvent [[0, 1], [2], [3], [6], [5], [4, 7]] = [1, 0, 2, 3, 6, 5, 7, 4] := rfl
  have step8 : afterEvent [[0], [1, 2], [3], [6], [5], [4, 7]] = [0, 2, 1, 3, 6, 5, 7, 4] := rfl
  have step9 : afterEvent [[0], [1], [2, 3], [6], [5], [4, 7]] = [0, 1, 3, 2, 6, 5, 7, 4] := rfl
  have step10 : afterEvent [[0], [1], [2], [3, 6], [5], [4, 7]] = [0, 1, 2, 6, 3, 5, 7, 4] := rfl
  have step11 : afterEvent [[0, 1, 2], [3, 6], [5], [4, 7]] = [2, 1, 0, 6, 3, 5, 7, 4] := rfl
  have step12 : afterEvent [[0, 1], [2, 3, 6], [5], [4, 7]] = [1, 0, 6, 3, 2, 5, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12]
  simp only [checked2, checked62, checked113, checked359, checked364, checked365, checked366, checked367, checked371, checked375, checked389, checked390, checked391, out392, List.append_assoc]

def out397 : List Schedule := [] ++ (out394.map ([[1], [0, 3], [2, 6], [5], [4], [7]] :: ·) ++
  out395.map ([[1], [0, 3], [2], [6], [5], [4, 7]] :: ·) ++
  out396.map ([[1], [0], [3], [2, 6], [5], [4, 7]] :: ·) ++ [])

theorem checked397 : fastSearch 5 13 [1, 0, 3, 2, 6, 5, 4, 7] = out397 := by
  rewrite [fastSearch_step, next397]
  have terminal : [1, 0, 3, 2, 6, 5, 4, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 3], [2, 6], [5], [4], [7]] = [1, 3, 0, 6, 2, 5, 4, 7] := rfl
  have step1 : afterEvent [[1], [0, 3], [2], [6], [5], [4, 7]] = [1, 3, 0, 2, 6, 5, 7, 4] := rfl
  have step2 : afterEvent [[1], [0], [3], [2, 6], [5], [4, 7]] = [1, 0, 3, 6, 2, 5, 7, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked394, checked395, checked396, out397, List.append_assoc]

def out414 : List Schedule := [] ++ (out410.map ([[1, 3], [2], [0, 4], [7], [5], [6]] :: ·) ++
  out411.map ([[1, 3], [2], [0], [4, 7], [5], [6]] :: ·) ++
  out412.map ([[1], [3], [2], [0, 4, 7], [5], [6]] :: ·) ++
  out413.map ([[1], [3], [2], [0, 4, 7], [5, 6]] :: ·) ++ [])

theorem checked414 : fastSearch 5 12 [1, 3, 2, 0, 4, 7, 5, 6] = out414 := by
  rewrite [fastSearch_step, next414]
  have terminal : [1, 3, 2, 0, 4, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [2], [0, 4], [7], [5], [6]] = [3, 1, 2, 4, 0, 7, 5, 6] := rfl
  have step1 : afterEvent [[1, 3], [2], [0], [4, 7], [5], [6]] = [3, 1, 2, 0, 7, 4, 5, 6] := rfl
  have step2 : afterEvent [[1], [3], [2], [0, 4, 7], [5], [6]] = [1, 3, 2, 7, 4, 0, 5, 6] := rfl
  have step3 : afterEvent [[1], [3], [2], [0, 4, 7], [5, 6]] = [1, 3, 2, 7, 4, 0, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked410, checked411, checked412, checked413, out414, List.append_assoc]

def out423 : List Schedule := [] ++ (out417.map ([[1], [0, 2, 3], [7], [5], [4], [6]] :: ·) ++
  out418.map ([[1], [0, 2], [3, 7], [5], [4], [6]] :: ·) ++
  out419.map ([[1], [0], [2, 3, 7], [5], [4], [6]] :: ·) ++
  out420.map ([[1], [0, 2], [3], [7], [5], [4, 6]] :: ·) ++
  out421.map ([[1], [0], [2, 3], [7], [5], [4, 6]] :: ·) ++
  out422.map ([[1], [0], [2], [3, 7], [5], [4, 6]] :: ·) ++ [])

theorem checked423 : fastSearch 5 12 [1, 0, 2, 3, 7, 5, 4, 6] = out423 := by
  rewrite [fastSearch_step, next423]
  have terminal : [1, 0, 2, 3, 7, 5, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 3], [7], [5], [4], [6]] = [1, 3, 2, 0, 7, 5, 4, 6] := rfl
  have step1 : afterEvent [[1], [0, 2], [3, 7], [5], [4], [6]] = [1, 2, 0, 7, 3, 5, 4, 6] := rfl
  have step2 : afterEvent [[1], [0], [2, 3, 7], [5], [4], [6]] = [1, 0, 7, 3, 2, 5, 4, 6] := rfl
  have step3 : afterEvent [[1], [0, 2], [3], [7], [5], [4, 6]] = [1, 2, 0, 3, 7, 5, 6, 4] := rfl
  have step4 : afterEvent [[1], [0], [2, 3], [7], [5], [4, 6]] = [1, 0, 3, 2, 7, 5, 6, 4] := rfl
  have step5 : afterEvent [[1], [0], [2], [3, 7], [5], [4, 6]] = [1, 0, 2, 7, 3, 5, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5]
  simp only [checked417, checked418, checked419, checked420, checked421, checked422, out423, List.append_assoc]

def out428 : List Schedule := [] ++ (out407.map ([[1], [0, 2, 3], [4], [5], [7], [6]] :: ·) ++
  out172.map ([[1], [0, 2], [3, 4], [5], [7], [6]] :: ·) ++
  out285.map ([[1], [0], [2, 3, 4], [5], [7], [6]] :: ·) ++
  out408.map ([[1], [0, 2, 3], [4, 5], [7], [6]] :: ·) ++
  out409.map ([[1], [0, 2, 3, 4, 5], [7], [6]] :: ·) ++
  out414.map ([[1], [0, 2, 3], [4], [5, 7], [6]] :: ·) ++
  out415.map ([[1], [0], [2, 3, 4], [5, 7], [6]] :: ·) ++
  out416.map ([[1], [0, 2, 3, 4], [5, 7], [6]] :: ·) ++
  out423.map ([[1], [0], [2], [3], [4, 5, 7], [6]] :: ·) ++
  out424.map ([[1], [0, 2, 3], [4, 5, 7], [6]] :: ·) ++
  out425.map ([[1], [0, 2], [3, 4, 5, 7], [6]] :: ·) ++
  out426.map ([[1], [0], [2, 3, 4, 5, 7], [6]] :: ·) ++
  out427.map ([[1], [0, 2, 3, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked428 : fastSearch 5 13 [1, 0, 2, 3, 4, 5, 7, 6] = out428 := by
  rewrite [fastSearch_step, next428]
  have terminal : [1, 0, 2, 3, 4, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 3], [4], [5], [7], [6]] = [1, 3, 2, 0, 4, 5, 7, 6] := rfl
  have step1 : afterEvent [[1], [0, 2], [3, 4], [5], [7], [6]] = [1, 2, 0, 4, 3, 5, 7, 6] := rfl
  have step2 : afterEvent [[1], [0], [2, 3, 4], [5], [7], [6]] = [1, 0, 4, 3, 2, 5, 7, 6] := rfl
  have step3 : afterEvent [[1], [0, 2, 3], [4, 5], [7], [6]] = [1, 3, 2, 0, 5, 4, 7, 6] := rfl
  have step4 : afterEvent [[1], [0, 2, 3, 4, 5], [7], [6]] = [1, 5, 4, 3, 2, 0, 7, 6] := rfl
  have step5 : afterEvent [[1], [0, 2, 3], [4], [5, 7], [6]] = [1, 3, 2, 0, 4, 7, 5, 6] := rfl
  have step6 : afterEvent [[1], [0], [2, 3, 4], [5, 7], [6]] = [1, 0, 4, 3, 2, 7, 5, 6] := rfl
  have step7 : afterEvent [[1], [0, 2, 3, 4], [5, 7], [6]] = [1, 4, 3, 2, 0, 7, 5, 6] := rfl
  have step8 : afterEvent [[1], [0], [2], [3], [4, 5, 7], [6]] = [1, 0, 2, 3, 7, 5, 4, 6] := rfl
  have step9 : afterEvent [[1], [0, 2, 3], [4, 5, 7], [6]] = [1, 3, 2, 0, 7, 5, 4, 6] := rfl
  have step10 : afterEvent [[1], [0, 2], [3, 4, 5, 7], [6]] = [1, 2, 0, 7, 5, 4, 3, 6] := rfl
  have step11 : afterEvent [[1], [0], [2, 3, 4, 5, 7], [6]] = [1, 0, 7, 5, 4, 3, 2, 6] := rfl
  have step12 : afterEvent [[1], [0, 2, 3, 4, 5, 7], [6]] = [1, 7, 5, 4, 3, 2, 0, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12]
  simp only [checked407, checked172, checked285, checked408, checked409, checked414, checked415, checked416, checked423, checked424, checked425, checked426, checked427, out428, List.append_assoc]

def out437 : List Schedule := [] ++ (out430.map ([[2, 3], [0, 4], [7], [5], [1], [6]] :: ·) ++
  out431.map ([[2, 3], [0], [4, 7], [5], [1], [6]] :: ·) ++
  out432.map ([[2], [3], [0, 4, 7], [5], [1], [6]] :: ·) ++
  out433.map ([[2, 3], [0], [4], [7], [5], [1, 6]] :: ·) ++
  out434.map ([[2], [3], [0, 4], [7], [5], [1, 6]] :: ·) ++
  out435.map ([[2], [3], [0], [4, 7], [5], [1, 6]] :: ·) ++
  out436.map ([[2, 3], [0, 4, 7], [5], [1, 6]] :: ·) ++ [])

theorem checked437 : fastSearch 5 10 [2, 3, 0, 4, 7, 5, 1, 6] = out437 := by
  rewrite [fastSearch_step, next437]
  have terminal : [2, 3, 0, 4, 7, 5, 1, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2, 3], [0, 4], [7], [5], [1], [6]] = [3, 2, 4, 0, 7, 5, 1, 6] := rfl
  have step1 : afterEvent [[2, 3], [0], [4, 7], [5], [1], [6]] = [3, 2, 0, 7, 4, 5, 1, 6] := rfl
  have step2 : afterEvent [[2], [3], [0, 4, 7], [5], [1], [6]] = [2, 3, 7, 4, 0, 5, 1, 6] := rfl
  have step3 : afterEvent [[2, 3], [0], [4], [7], [5], [1, 6]] = [3, 2, 0, 4, 7, 5, 6, 1] := rfl
  have step4 : afterEvent [[2], [3], [0, 4], [7], [5], [1, 6]] = [2, 3, 4, 0, 7, 5, 6, 1] := rfl
  have step5 : afterEvent [[2], [3], [0], [4, 7], [5], [1, 6]] = [2, 3, 0, 7, 4, 5, 6, 1] := rfl
  have step6 : afterEvent [[2, 3], [0, 4, 7], [5], [1, 6]] = [3, 2, 7, 4, 0, 5, 6, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked430, checked431, checked432, checked433, checked434, checked435, checked436, out437, List.append_assoc]

def out439 : List Schedule := [] ++ (out429.map ([[2, 3], [0, 4], [1], [5], [7], [6]] :: ·) ++
  out437.map ([[2], [3], [0], [4], [1, 5, 7], [6]] :: ·) ++
  out438.map ([[2, 3], [0, 4], [1, 5, 7], [6]] :: ·) ++ [])

theorem checked439 : fastSearch 5 11 [2, 3, 0, 4, 1, 5, 7, 6] = out439 := by
  rewrite [fastSearch_step, next439]
  have terminal : [2, 3, 0, 4, 1, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2, 3], [0, 4], [1], [5], [7], [6]] = [3, 2, 4, 0, 1, 5, 7, 6] := rfl
  have step1 : afterEvent [[2], [3], [0], [4], [1, 5, 7], [6]] = [2, 3, 0, 4, 7, 5, 1, 6] := rfl
  have step2 : afterEvent [[2, 3], [0, 4], [1, 5, 7], [6]] = [3, 2, 4, 0, 7, 5, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked429, checked437, checked438, out439, List.append_assoc]

def out442 : List Schedule := [] ++ (out439.map ([[2], [0, 3], [1, 4], [5], [7], [6]] :: ·) ++
  out440.map ([[2], [0], [3], [1], [4, 5, 7], [6]] :: ·) ++
  out441.map ([[2], [0, 3], [1, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked442 : fastSearch 5 12 [2, 0, 3, 1, 4, 5, 7, 6] = out442 := by
  rewrite [fastSearch_step, next442]
  have terminal : [2, 0, 3, 1, 4, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 3], [1, 4], [5], [7], [6]] = [2, 3, 0, 4, 1, 5, 7, 6] := rfl
  have step1 : afterEvent [[2], [0], [3], [1], [4, 5, 7], [6]] = [2, 0, 3, 1, 7, 5, 4, 6] := rfl
  have step2 : afterEvent [[2], [0, 3], [1, 4, 5, 7], [6]] = [2, 3, 0, 7, 5, 4, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked439, checked440, checked441, out442, List.append_assoc]

def out453 : List Schedule := [] ++ (out446.map ([[0, 2, 4], [3], [7], [5], [1], [6]] :: ·) ++
  out447.map ([[0, 2], [4], [3, 7], [5], [1], [6]] :: ·) ++
  out448.map ([[0], [2, 4], [3, 7], [5], [1], [6]] :: ·) ++
  out449.map ([[0, 2], [4], [3], [7], [5], [1, 6]] :: ·) ++
  out450.map ([[0], [2, 4], [3], [7], [5], [1, 6]] :: ·) ++
  out451.map ([[0], [2], [4], [3, 7], [5], [1, 6]] :: ·) ++
  out452.map ([[0, 2, 4], [3, 7], [5], [1, 6]] :: ·) ++ [])

theorem checked453 : fastSearch 5 11 [0, 2, 4, 3, 7, 5, 1, 6] = out453 := by
  rewrite [fastSearch_step, next453]
  have terminal : [0, 2, 4, 3, 7, 5, 1, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 4], [3], [7], [5], [1], [6]] = [4, 2, 0, 3, 7, 5, 1, 6] := rfl
  have step1 : afterEvent [[0, 2], [4], [3, 7], [5], [1], [6]] = [2, 0, 4, 7, 3, 5, 1, 6] := rfl
  have step2 : afterEvent [[0], [2, 4], [3, 7], [5], [1], [6]] = [0, 4, 2, 7, 3, 5, 1, 6] := rfl
  have step3 : afterEvent [[0, 2], [4], [3], [7], [5], [1, 6]] = [2, 0, 4, 3, 7, 5, 6, 1] := rfl
  have step4 : afterEvent [[0], [2, 4], [3], [7], [5], [1, 6]] = [0, 4, 2, 3, 7, 5, 6, 1] := rfl
  have step5 : afterEvent [[0], [2], [4], [3, 7], [5], [1, 6]] = [0, 2, 4, 7, 3, 5, 6, 1] := rfl
  have step6 : afterEvent [[0, 2, 4], [3, 7], [5], [1, 6]] = [4, 2, 0, 7, 3, 5, 6, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked446, checked447, checked448, checked449, checked450, checked451, checked452, out453, List.append_assoc]

def out455 : List Schedule := [] ++ (out443.map ([[0, 2, 4], [3], [1], [5], [7], [6]] :: ·) ++
  out444.map ([[0, 2, 4], [3], [1, 5], [7], [6]] :: ·) ++
  out445.map ([[0, 2, 4], [3], [1], [5, 7], [6]] :: ·) ++
  out453.map ([[0], [2], [4], [3], [1, 5, 7], [6]] :: ·) ++
  out454.map ([[0, 2, 4], [3], [1, 5, 7], [6]] :: ·) ++ [])

theorem checked455 : fastSearch 5 12 [0, 2, 4, 3, 1, 5, 7, 6] = out455 := by
  rewrite [fastSearch_step, next455]
  have terminal : [0, 2, 4, 3, 1, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 4], [3], [1], [5], [7], [6]] = [4, 2, 0, 3, 1, 5, 7, 6] := rfl
  have step1 : afterEvent [[0, 2, 4], [3], [1, 5], [7], [6]] = [4, 2, 0, 3, 5, 1, 7, 6] := rfl
  have step2 : afterEvent [[0, 2, 4], [3], [1], [5, 7], [6]] = [4, 2, 0, 3, 1, 7, 5, 6] := rfl
  have step3 : afterEvent [[0], [2], [4], [3], [1, 5, 7], [6]] = [0, 2, 4, 3, 7, 5, 1, 6] := rfl
  have step4 : afterEvent [[0, 2, 4], [3], [1, 5, 7], [6]] = [4, 2, 0, 3, 7, 5, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4]
  simp only [checked443, checked444, checked445, checked453, checked454, out455, List.append_assoc]

def out460 : List Schedule := [] ++ (out445.map ([[0, 2, 4], [3], [1], [7], [5], [6]] :: ·) ++
  out457.map ([[0, 2], [4], [3], [1, 7], [5], [6]] :: ·) ++
  out458.map ([[0], [2, 4], [3], [1, 7], [5], [6]] :: ·) ++
  out459.map ([[0, 2, 4], [3], [1], [7], [5, 6]] :: ·) ++ [])

theorem checked460 : fastSearch 5 12 [0, 2, 4, 3, 1, 7, 5, 6] = out460 := by
  rewrite [fastSearch_step, next460]
  have terminal : [0, 2, 4, 3, 1, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 4], [3], [1], [7], [5], [6]] = [4, 2, 0, 3, 1, 7, 5, 6] := rfl
  have step1 : afterEvent [[0, 2], [4], [3], [1, 7], [5], [6]] = [2, 0, 4, 3, 7, 1, 5, 6] := rfl
  have step2 : afterEvent [[0], [2, 4], [3], [1, 7], [5], [6]] = [0, 4, 2, 3, 7, 1, 5, 6] := rfl
  have step3 : afterEvent [[0, 2, 4], [3], [1], [7], [5, 6]] = [4, 2, 0, 3, 1, 7, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked445, checked457, checked458, checked459, out460, List.append_assoc]

def out467 : List Schedule := [] ++ (out440.map ([[0, 2], [1, 3], [7], [5], [4], [6]] :: ·) ++
  out461.map ([[0, 2], [1], [3, 7], [5], [4], [6]] :: ·) ++
  out462.map ([[0], [2], [1, 3, 7], [5], [4], [6]] :: ·) ++
  out463.map ([[0, 2], [1], [3], [7], [5], [4, 6]] :: ·) ++
  out464.map ([[0], [2], [1, 3], [7], [5], [4, 6]] :: ·) ++
  out465.map ([[0], [2], [1], [3, 7], [5], [4, 6]] :: ·) ++
  out466.map ([[0, 2], [1, 3, 7], [5], [4, 6]] :: ·) ++ [])

theorem checked467 : fastSearch 5 12 [0, 2, 1, 3, 7, 5, 4, 6] = out467 := by
  rewrite [fastSearch_step, next467]
  have terminal : [0, 2, 1, 3, 7, 5, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2], [1, 3], [7], [5], [4], [6]] = [2, 0, 3, 1, 7, 5, 4, 6] := rfl
  have step1 : afterEvent [[0, 2], [1], [3, 7], [5], [4], [6]] = [2, 0, 1, 7, 3, 5, 4, 6] := rfl
  have step2 : afterEvent [[0], [2], [1, 3, 7], [5], [4], [6]] = [0, 2, 7, 3, 1, 5, 4, 6] := rfl
  have step3 : afterEvent [[0, 2], [1], [3], [7], [5], [4, 6]] = [2, 0, 1, 3, 7, 5, 6, 4] := rfl
  have step4 : afterEvent [[0], [2], [1, 3], [7], [5], [4, 6]] = [0, 2, 3, 1, 7, 5, 6, 4] := rfl
  have step5 : afterEvent [[0], [2], [1], [3, 7], [5], [4, 6]] = [0, 2, 1, 7, 3, 5, 6, 4] := rfl
  have step6 : afterEvent [[0, 2], [1, 3, 7], [5], [4, 6]] = [2, 0, 7, 3, 1, 5, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked440, checked461, checked462, checked463, checked464, checked465, checked466, out467, List.append_assoc]

def out472 : List Schedule := [] ++ (out442.map ([[0, 2], [1, 3], [4], [5], [7], [6]] :: ·) ++
  out228.map ([[0, 2], [1], [3, 4], [5], [7], [6]] :: ·) ++
  out455.map ([[0], [2], [1, 3, 4], [5], [7], [6]] :: ·) ++
  out456.map ([[0, 2], [1, 3, 4, 5], [7], [6]] :: ·) ++
  out460.map ([[0], [2], [1, 3, 4], [5, 7], [6]] :: ·) ++
  out467.map ([[0], [2], [1], [3], [4, 5, 7], [6]] :: ·) ++
  out468.map ([[0, 2], [1, 3], [4, 5, 7], [6]] :: ·) ++
  out469.map ([[0, 2], [1], [3, 4, 5, 7], [6]] :: ·) ++
  out470.map ([[0], [2], [1, 3, 4, 5, 7], [6]] :: ·) ++
  out471.map ([[0, 2], [1, 3, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked472 : fastSearch 5 13 [0, 2, 1, 3, 4, 5, 7, 6] = out472 := by
  rewrite [fastSearch_step, next472]
  have terminal : [0, 2, 1, 3, 4, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2], [1, 3], [4], [5], [7], [6]] = [2, 0, 3, 1, 4, 5, 7, 6] := rfl
  have step1 : afterEvent [[0, 2], [1], [3, 4], [5], [7], [6]] = [2, 0, 1, 4, 3, 5, 7, 6] := rfl
  have step2 : afterEvent [[0], [2], [1, 3, 4], [5], [7], [6]] = [0, 2, 4, 3, 1, 5, 7, 6] := rfl
  have step3 : afterEvent [[0, 2], [1, 3, 4, 5], [7], [6]] = [2, 0, 5, 4, 3, 1, 7, 6] := rfl
  have step4 : afterEvent [[0], [2], [1, 3, 4], [5, 7], [6]] = [0, 2, 4, 3, 1, 7, 5, 6] := rfl
  have step5 : afterEvent [[0], [2], [1], [3], [4, 5, 7], [6]] = [0, 2, 1, 3, 7, 5, 4, 6] := rfl
  have step6 : afterEvent [[0, 2], [1, 3], [4, 5, 7], [6]] = [2, 0, 3, 1, 7, 5, 4, 6] := rfl
  have step7 : afterEvent [[0, 2], [1], [3, 4, 5, 7], [6]] = [2, 0, 1, 7, 5, 4, 3, 6] := rfl
  have step8 : afterEvent [[0], [2], [1, 3, 4, 5, 7], [6]] = [0, 2, 7, 5, 4, 3, 1, 6] := rfl
  have step9 : afterEvent [[0, 2], [1, 3, 4, 5, 7], [6]] = [2, 0, 7, 5, 4, 3, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked442, checked228, checked455, checked456, checked460, checked467, checked468, checked469, checked470, checked471, out472, List.append_assoc]

def out477 : List Schedule := [] ++ (out474.map ([[3], [0, 4], [1, 2], [5], [7], [6]] :: ·) ++
  out475.map ([[3], [0], [4], [1], [2, 5, 7], [6]] :: ·) ++
  out476.map ([[3], [0, 4], [1, 2, 5, 7], [6]] :: ·) ++ [])

theorem checked477 : fastSearch 5 11 [3, 0, 4, 1, 2, 5, 7, 6] = out477 := by
  rewrite [fastSearch_step, next477]
  have terminal : [3, 0, 4, 1, 2, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [0, 4], [1, 2], [5], [7], [6]] = [3, 4, 0, 2, 1, 5, 7, 6] := rfl
  have step1 : afterEvent [[3], [0], [4], [1], [2, 5, 7], [6]] = [3, 0, 4, 1, 7, 5, 2, 6] := rfl
  have step2 : afterEvent [[3], [0, 4], [1, 2, 5, 7], [6]] = [3, 4, 0, 7, 5, 2, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked474, checked475, checked476, out477, List.append_assoc]

def out484 : List Schedule := [] ++ (out475.map ([[0, 3], [1, 4], [7], [5], [2], [6]] :: ·) ++
  out478.map ([[0, 3], [1], [4, 7], [5], [2], [6]] :: ·) ++
  out479.map ([[0], [3], [1, 4, 7], [5], [2], [6]] :: ·) ++
  out480.map ([[0, 3], [1], [4], [7], [5], [2, 6]] :: ·) ++
  out481.map ([[0], [3], [1, 4], [7], [5], [2, 6]] :: ·) ++
  out482.map ([[0], [3], [1], [4, 7], [5], [2, 6]] :: ·) ++
  out483.map ([[0, 3], [1, 4, 7], [5], [2, 6]] :: ·) ++ [])

theorem checked484 : fastSearch 5 11 [0, 3, 1, 4, 7, 5, 2, 6] = out484 := by
  rewrite [fastSearch_step, next484]
  have terminal : [0, 3, 1, 4, 7, 5, 2, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [1, 4], [7], [5], [2], [6]] = [3, 0, 4, 1, 7, 5, 2, 6] := rfl
  have step1 : afterEvent [[0, 3], [1], [4, 7], [5], [2], [6]] = [3, 0, 1, 7, 4, 5, 2, 6] := rfl
  have step2 : afterEvent [[0], [3], [1, 4, 7], [5], [2], [6]] = [0, 3, 7, 4, 1, 5, 2, 6] := rfl
  have step3 : afterEvent [[0, 3], [1], [4], [7], [5], [2, 6]] = [3, 0, 1, 4, 7, 5, 6, 2] := rfl
  have step4 : afterEvent [[0], [3], [1, 4], [7], [5], [2, 6]] = [0, 3, 4, 1, 7, 5, 6, 2] := rfl
  have step5 : afterEvent [[0], [3], [1], [4, 7], [5], [2, 6]] = [0, 3, 1, 7, 4, 5, 6, 2] := rfl
  have step6 : afterEvent [[0, 3], [1, 4, 7], [5], [2, 6]] = [3, 0, 7, 4, 1, 5, 6, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked475, checked478, checked479, checked480, checked481, checked482, checked483, out484, List.append_assoc]

def out486 : List Schedule := [] ++ (out477.map ([[0, 3], [1, 4], [2], [5], [7], [6]] :: ·) ++
  out484.map ([[0], [3], [1], [4], [2, 5, 7], [6]] :: ·) ++
  out485.map ([[0, 3], [1, 4], [2, 5, 7], [6]] :: ·) ++ [])

theorem checked486 : fastSearch 5 12 [0, 3, 1, 4, 2, 5, 7, 6] = out486 := by
  rewrite [fastSearch_step, next486]
  have terminal : [0, 3, 1, 4, 2, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [1, 4], [2], [5], [7], [6]] = [3, 0, 4, 1, 2, 5, 7, 6] := rfl
  have step1 : afterEvent [[0], [3], [1], [4], [2, 5, 7], [6]] = [0, 3, 1, 4, 7, 5, 2, 6] := rfl
  have step2 : afterEvent [[0, 3], [1, 4], [2, 5, 7], [6]] = [3, 0, 4, 1, 7, 5, 2, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked477, checked484, checked485, out486, List.append_assoc]

def out496 : List Schedule := [] ++ (out490.map ([[0, 1, 3], [2], [7], [5], [4], [6]] :: ·) ++
  out491.map ([[0, 1], [3], [2, 7], [5], [4], [6]] :: ·) ++
  out492.map ([[0], [1, 3], [2, 7], [5], [4], [6]] :: ·) ++
  out421.map ([[0, 1], [3], [2], [7], [5], [4, 6]] :: ·) ++
  out493.map ([[0], [1, 3], [2], [7], [5], [4, 6]] :: ·) ++
  out494.map ([[0], [1], [3], [2, 7], [5], [4, 6]] :: ·) ++
  out495.map ([[0, 1, 3], [2, 7], [5], [4, 6]] :: ·) ++ [])

theorem checked496 : fastSearch 5 12 [0, 1, 3, 2, 7, 5, 4, 6] = out496 := by
  rewrite [fastSearch_step, next496]
  have terminal : [0, 1, 3, 2, 7, 5, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 3], [2], [7], [5], [4], [6]] = [3, 1, 0, 2, 7, 5, 4, 6] := rfl
  have step1 : afterEvent [[0, 1], [3], [2, 7], [5], [4], [6]] = [1, 0, 3, 7, 2, 5, 4, 6] := rfl
  have step2 : afterEvent [[0], [1, 3], [2, 7], [5], [4], [6]] = [0, 3, 1, 7, 2, 5, 4, 6] := rfl
  have step3 : afterEvent [[0, 1], [3], [2], [7], [5], [4, 6]] = [1, 0, 3, 2, 7, 5, 6, 4] := rfl
  have step4 : afterEvent [[0], [1, 3], [2], [7], [5], [4, 6]] = [0, 3, 1, 2, 7, 5, 6, 4] := rfl
  have step5 : afterEvent [[0], [1], [3], [2, 7], [5], [4, 6]] = [0, 1, 3, 7, 2, 5, 6, 4] := rfl
  have step6 : afterEvent [[0, 1, 3], [2, 7], [5], [4, 6]] = [3, 1, 0, 7, 2, 5, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked490, checked491, checked492, checked421, checked493, checked494, checked495, out496, List.append_assoc]

def out501 : List Schedule := [] ++ (out473.map ([[0, 1, 3], [2], [4], [5], [7], [6]] :: ·) ++
  out85.map ([[0, 1], [3], [2, 4], [5], [7], [6]] :: ·) ++
  out486.map ([[0], [1, 3], [2, 4], [5], [7], [6]] :: ·) ++
  out487.map ([[0, 1, 3], [2], [4, 5], [7], [6]] :: ·) ++
  out488.map ([[0, 1, 3], [2, 4, 5], [7], [6]] :: ·) ++
  out489.map ([[0, 1, 3], [2], [4], [5, 7], [6]] :: ·) ++
  out496.map ([[0], [1], [3], [2], [4, 5, 7], [6]] :: ·) ++
  out497.map ([[0, 1, 3], [2], [4, 5, 7], [6]] :: ·) ++
  out498.map ([[0, 1], [3], [2, 4, 5, 7], [6]] :: ·) ++
  out499.map ([[0], [1, 3], [2, 4, 5, 7], [6]] :: ·) ++
  out500.map ([[0, 1, 3], [2, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked501 : fastSearch 5 13 [0, 1, 3, 2, 4, 5, 7, 6] = out501 := by
  rewrite [fastSearch_step, next501]
  have terminal : [0, 1, 3, 2, 4, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 3], [2], [4], [5], [7], [6]] = [3, 1, 0, 2, 4, 5, 7, 6] := rfl
  have step1 : afterEvent [[0, 1], [3], [2, 4], [5], [7], [6]] = [1, 0, 3, 4, 2, 5, 7, 6] := rfl
  have step2 : afterEvent [[0], [1, 3], [2, 4], [5], [7], [6]] = [0, 3, 1, 4, 2, 5, 7, 6] := rfl
  have step3 : afterEvent [[0, 1, 3], [2], [4, 5], [7], [6]] = [3, 1, 0, 2, 5, 4, 7, 6] := rfl
  have step4 : afterEvent [[0, 1, 3], [2, 4, 5], [7], [6]] = [3, 1, 0, 5, 4, 2, 7, 6] := rfl
  have step5 : afterEvent [[0, 1, 3], [2], [4], [5, 7], [6]] = [3, 1, 0, 2, 4, 7, 5, 6] := rfl
  have step6 : afterEvent [[0], [1], [3], [2], [4, 5, 7], [6]] = [0, 1, 3, 2, 7, 5, 4, 6] := rfl
  have step7 : afterEvent [[0, 1, 3], [2], [4, 5, 7], [6]] = [3, 1, 0, 2, 7, 5, 4, 6] := rfl
  have step8 : afterEvent [[0, 1], [3], [2, 4, 5, 7], [6]] = [1, 0, 3, 7, 5, 4, 2, 6] := rfl
  have step9 : afterEvent [[0], [1, 3], [2, 4, 5, 7], [6]] = [0, 3, 1, 7, 5, 4, 2, 6] := rfl
  have step10 : afterEvent [[0, 1, 3], [2, 4, 5, 7], [6]] = [3, 1, 0, 7, 5, 4, 2, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked473, checked85, checked486, checked487, checked488, checked489, checked496, checked497, checked498, checked499, checked500, out501, List.append_assoc]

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

def paths : List Schedule := out684

theorem paths_eq : markedEightSchedulesWithoutFourAt 5 = paths := by
  exact (searchWithoutFour_eq 5).symm.trans ((fastSearch_eq 5 14 (List.range 8)).symm.trans checked684)

end MarkedDeterminantCoverage5
