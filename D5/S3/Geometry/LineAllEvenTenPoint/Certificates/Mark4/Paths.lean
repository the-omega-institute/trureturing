import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction0
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction1
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction2
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction3
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction4
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction5
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction6
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction7
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction8
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction9
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction10
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction11
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction12
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction13
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction14
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction15
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction16
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction17
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction18
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction19
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction20
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction21
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction22
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction23
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction24
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction25
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction26
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction27
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction28
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction29
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction30
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction31
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction32
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction33
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction34
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction35
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction36
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction37
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction38
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction39
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction40
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction41
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction42
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction43
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction44
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction45
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction46
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction47
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction48
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction49
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction50
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction51
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction52
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction53
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction54
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction55
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction56
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.FastReduction57

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0

attribute [local irreducible] fastSearch

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def out3 : List Schedule := [] ++ (out0.map ([[2], [1], [5], [0, 4, 6], [3], [7]] :: ·) ++
  out1.map ([[2], [1, 5], [0], [4], [6], [3, 7]] :: ·) ++
  out2.map ([[2], [1, 5], [0, 4, 6], [3, 7]] :: ·) ++ [])

theorem checked3 : fastSearch 4 11 [2, 1, 5, 0, 4, 6, 3, 7] = out3 := by
  rewrite [fastSearch_step, next3]
  have terminal : [2, 1, 5, 0, 4, 6, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [5], [0, 4, 6], [3], [7]] = [2, 1, 5, 6, 4, 0, 3, 7] := rfl
  have step1 : afterEvent [[2], [1, 5], [0], [4], [6], [3, 7]] = [2, 5, 1, 0, 4, 6, 7, 3] := rfl
  have step2 : afterEvent [[2], [1, 5], [0, 4, 6], [3, 7]] = [2, 5, 1, 6, 4, 0, 7, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked0, checked1, checked2, out3, List.append_assoc]

def out6 : List Schedule := [] ++ (out3.map ([[2], [1], [0, 5], [4], [3, 6], [7]] :: ·) ++
  out4.map ([[2], [1], [0, 5], [4], [3], [6, 7]] :: ·) ++
  out5.map ([[2], [1], [0], [5], [4], [3, 6, 7]] :: ·) ++ [])

theorem checked6 : fastSearch 4 12 [2, 1, 0, 5, 4, 3, 6, 7] = out6 := by
  rewrite [fastSearch_step, next6]
  have terminal : [2, 1, 0, 5, 4, 3, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0, 5], [4], [3, 6], [7]] = [2, 1, 5, 0, 4, 6, 3, 7] := rfl
  have step1 : afterEvent [[2], [1], [0, 5], [4], [3], [6, 7]] = [2, 1, 5, 0, 4, 3, 7, 6] := rfl
  have step2 : afterEvent [[2], [1], [0], [5], [4], [3, 6, 7]] = [2, 1, 0, 5, 4, 7, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked3, checked4, checked5, out6, List.append_assoc]

def out14 : List Schedule := [] ++ (out7.map ([[2], [1, 3, 6], [4], [0], [5], [7]] :: ·) ++
  out8.map ([[2], [1, 3], [6], [4], [0, 5], [7]] :: ·) ++
  out9.map ([[2], [1], [3, 6], [4], [0, 5], [7]] :: ·) ++
  out10.map ([[2], [1, 3], [6], [4], [0], [5, 7]] :: ·) ++
  out11.map ([[2], [1], [3, 6], [4], [0], [5, 7]] :: ·) ++
  out12.map ([[2], [1], [3], [6], [4], [0, 5, 7]] :: ·) ++
  out13.map ([[2], [1, 3, 6], [4], [0, 5, 7]] :: ·) ++ [])

theorem checked14 : fastSearch 4 11 [2, 1, 3, 6, 4, 0, 5, 7] = out14 := by
  rewrite [fastSearch_step, next14]
  have terminal : [2, 1, 3, 6, 4, 0, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1, 3, 6], [4], [0], [5], [7]] = [2, 6, 3, 1, 4, 0, 5, 7] := rfl
  have step1 : afterEvent [[2], [1, 3], [6], [4], [0, 5], [7]] = [2, 3, 1, 6, 4, 5, 0, 7] := rfl
  have step2 : afterEvent [[2], [1], [3, 6], [4], [0, 5], [7]] = [2, 1, 6, 3, 4, 5, 0, 7] := rfl
  have step3 : afterEvent [[2], [1, 3], [6], [4], [0], [5, 7]] = [2, 3, 1, 6, 4, 0, 7, 5] := rfl
  have step4 : afterEvent [[2], [1], [3, 6], [4], [0], [5, 7]] = [2, 1, 6, 3, 4, 0, 7, 5] := rfl
  have step5 : afterEvent [[2], [1], [3], [6], [4], [0, 5, 7]] = [2, 1, 3, 6, 4, 7, 5, 0] := rfl
  have step6 : afterEvent [[2], [1, 3, 6], [4], [0, 5, 7]] = [2, 6, 3, 1, 4, 7, 5, 0] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked7, checked8, checked9, checked10, checked11, checked12, checked13, out14, List.append_assoc]

def out17 : List Schedule := [] ++ (out14.map ([[2], [1], [3], [0, 4, 6], [5], [7]] :: ·) ++
  out15.map ([[2], [1, 3], [0], [4], [6], [5, 7]] :: ·) ++
  out16.map ([[2], [1, 3], [0, 4, 6], [5, 7]] :: ·) ++ [])

theorem checked17 : fastSearch 4 12 [2, 1, 3, 0, 4, 6, 5, 7] = out17 := by
  rewrite [fastSearch_step, next17]
  have terminal : [2, 1, 3, 0, 4, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [3], [0, 4, 6], [5], [7]] = [2, 1, 3, 6, 4, 0, 5, 7] := rfl
  have step1 : afterEvent [[2], [1, 3], [0], [4], [6], [5, 7]] = [2, 3, 1, 0, 4, 6, 7, 5] := rfl
  have step2 : afterEvent [[2], [1, 3], [0, 4, 6], [5, 7]] = [2, 3, 1, 6, 4, 0, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked14, checked15, checked16, out17, List.append_assoc]

def out22 : List Schedule := [] ++ (out19.map ([[2], [1], [3], [0, 4, 5], [7], [6]] :: ·) ++
  out20.map ([[2], [1, 3], [0], [4], [5, 7], [6]] :: ·) ++
  out21.map ([[2], [1, 3], [0, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked22 : fastSearch 4 12 [2, 1, 3, 0, 4, 5, 7, 6] = out22 := by
  rewrite [fastSearch_step, next22]
  have terminal : [2, 1, 3, 0, 4, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [3], [0, 4, 5], [7], [6]] = [2, 1, 3, 5, 4, 0, 7, 6] := rfl
  have step1 : afterEvent [[2], [1, 3], [0], [4], [5, 7], [6]] = [2, 3, 1, 0, 4, 7, 5, 6] := rfl
  have step2 : afterEvent [[2], [1, 3], [0, 4, 5, 7], [6]] = [2, 3, 1, 7, 5, 4, 0, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked19, checked20, checked21, out22, List.append_assoc]

def out30 : List Schedule := [] ++ (out6.map ([[2], [1], [0], [3, 4, 5], [6], [7]] :: ·) ++
  out17.map ([[2], [1], [0, 3], [4], [5, 6], [7]] :: ·) ++
  out18.map ([[2], [1], [0, 3, 4, 5, 6], [7]] :: ·) ++
  out22.map ([[2], [1], [0, 3], [4], [5], [6, 7]] :: ·) ++
  out23.map ([[2], [1], [0, 3, 4, 5], [6, 7]] :: ·) ++
  out24.map ([[2], [1], [0], [3], [4], [5, 6, 7]] :: ·) ++
  out25.map ([[2], [1], [0], [3, 4], [5, 6, 7]] :: ·) ++
  out26.map ([[2], [1], [0, 3, 4], [5, 6, 7]] :: ·) ++
  out27.map ([[2], [1], [0, 3], [4, 5, 6, 7]] :: ·) ++
  out28.map ([[2], [1], [0], [3, 4, 5, 6, 7]] :: ·) ++
  out29.map ([[2], [1], [0, 3, 4, 5, 6, 7]] :: ·) ++ [])

theorem checked30 : fastSearch 4 13 [2, 1, 0, 3, 4, 5, 6, 7] = out30 := by
  rewrite [fastSearch_step, next30]
  have terminal : [2, 1, 0, 3, 4, 5, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0], [3, 4, 5], [6], [7]] = [2, 1, 0, 5, 4, 3, 6, 7] := rfl
  have step1 : afterEvent [[2], [1], [0, 3], [4], [5, 6], [7]] = [2, 1, 3, 0, 4, 6, 5, 7] := rfl
  have step2 : afterEvent [[2], [1], [0, 3, 4, 5, 6], [7]] = [2, 1, 6, 5, 4, 3, 0, 7] := rfl
  have step3 : afterEvent [[2], [1], [0, 3], [4], [5], [6, 7]] = [2, 1, 3, 0, 4, 5, 7, 6] := rfl
  have step4 : afterEvent [[2], [1], [0, 3, 4, 5], [6, 7]] = [2, 1, 5, 4, 3, 0, 7, 6] := rfl
  have step5 : afterEvent [[2], [1], [0], [3], [4], [5, 6, 7]] = [2, 1, 0, 3, 4, 7, 6, 5] := rfl
  have step6 : afterEvent [[2], [1], [0], [3, 4], [5, 6, 7]] = [2, 1, 0, 4, 3, 7, 6, 5] := rfl
  have step7 : afterEvent [[2], [1], [0, 3, 4], [5, 6, 7]] = [2, 1, 4, 3, 0, 7, 6, 5] := rfl
  have step8 : afterEvent [[2], [1], [0, 3], [4, 5, 6, 7]] = [2, 1, 3, 0, 7, 6, 5, 4] := rfl
  have step9 : afterEvent [[2], [1], [0], [3, 4, 5, 6, 7]] = [2, 1, 0, 7, 6, 5, 4, 3] := rfl
  have step10 : afterEvent [[2], [1], [0, 3, 4, 5, 6, 7]] = [2, 1, 7, 6, 5, 4, 3, 0] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked6, checked17, checked18, checked22, checked23, checked24, checked25, checked26, checked27, checked28, checked29, out30, List.append_assoc]

def out35 : List Schedule := [] ++ (out32.map ([[3], [1], [5], [0, 4, 6], [2], [7]] :: ·) ++
  out33.map ([[3], [1, 5], [0], [4], [6], [2, 7]] :: ·) ++
  out34.map ([[3], [1, 5], [0, 4, 6], [2, 7]] :: ·) ++ [])

theorem checked35 : fastSearch 4 10 [3, 1, 5, 0, 4, 6, 2, 7] = out35 := by
  rewrite [fastSearch_step, next35]
  have terminal : [3, 1, 5, 0, 4, 6, 2, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [1], [5], [0, 4, 6], [2], [7]] = [3, 1, 5, 6, 4, 0, 2, 7] := rfl
  have step1 : afterEvent [[3], [1, 5], [0], [4], [6], [2, 7]] = [3, 5, 1, 0, 4, 6, 7, 2] := rfl
  have step2 : afterEvent [[3], [1, 5], [0, 4, 6], [2, 7]] = [3, 5, 1, 6, 4, 0, 7, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked32, checked33, checked34, out35, List.append_assoc]

def out48 : List Schedule := [] ++ (out37.map ([[1, 3, 5], [0], [4], [6], [7], [2]] :: ·) ++
  out38.map ([[1, 3, 5], [0, 4], [6], [7], [2]] :: ·) ++
  out39.map ([[1, 3, 5], [0], [4, 6], [7], [2]] :: ·) ++
  out40.map ([[1], [3], [5], [0, 4, 6], [7], [2]] :: ·) ++
  out41.map ([[1, 3, 5], [0, 4, 6], [7], [2]] :: ·) ++
  out42.map ([[1, 3], [5], [0], [4], [6, 7], [2]] :: ·) ++
  out43.map ([[1], [3, 5], [0], [4], [6, 7], [2]] :: ·) ++
  out44.map ([[1, 3, 5], [0], [4, 6, 7], [2]] :: ·) ++
  out45.map ([[1, 3], [5], [0, 4, 6, 7], [2]] :: ·) ++
  out46.map ([[1], [3, 5], [0, 4, 6, 7], [2]] :: ·) ++
  out47.map ([[1, 3, 5], [0, 4, 6, 7], [2]] :: ·) ++ [])

theorem checked48 : fastSearch 4 10 [1, 3, 5, 0, 4, 6, 7, 2] = out48 := by
  rewrite [fastSearch_step, next48]
  have terminal : [1, 3, 5, 0, 4, 6, 7, 2] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3, 5], [0], [4], [6], [7], [2]] = [5, 3, 1, 0, 4, 6, 7, 2] := rfl
  have step1 : afterEvent [[1, 3, 5], [0, 4], [6], [7], [2]] = [5, 3, 1, 4, 0, 6, 7, 2] := rfl
  have step2 : afterEvent [[1, 3, 5], [0], [4, 6], [7], [2]] = [5, 3, 1, 0, 6, 4, 7, 2] := rfl
  have step3 : afterEvent [[1], [3], [5], [0, 4, 6], [7], [2]] = [1, 3, 5, 6, 4, 0, 7, 2] := rfl
  have step4 : afterEvent [[1, 3, 5], [0, 4, 6], [7], [2]] = [5, 3, 1, 6, 4, 0, 7, 2] := rfl
  have step5 : afterEvent [[1, 3], [5], [0], [4], [6, 7], [2]] = [3, 1, 5, 0, 4, 7, 6, 2] := rfl
  have step6 : afterEvent [[1], [3, 5], [0], [4], [6, 7], [2]] = [1, 5, 3, 0, 4, 7, 6, 2] := rfl
  have step7 : afterEvent [[1, 3, 5], [0], [4, 6, 7], [2]] = [5, 3, 1, 0, 7, 6, 4, 2] := rfl
  have step8 : afterEvent [[1, 3], [5], [0, 4, 6, 7], [2]] = [3, 1, 5, 7, 6, 4, 0, 2] := rfl
  have step9 : afterEvent [[1], [3, 5], [0, 4, 6, 7], [2]] = [1, 5, 3, 7, 6, 4, 0, 2] := rfl
  have step10 : afterEvent [[1, 3, 5], [0, 4, 6, 7], [2]] = [5, 3, 1, 7, 6, 4, 0, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked37, checked38, checked39, checked40, checked41, checked42, checked43, checked44, checked45, checked46, checked47, out48, List.append_assoc]

def out50 : List Schedule := [] ++ (out35.map ([[1, 3], [0, 5], [4], [6], [2], [7]] :: ·) ++
  out36.map ([[1, 3], [0], [5], [4], [6], [2, 7]] :: ·) ++
  out48.map ([[1], [3], [0, 5], [4], [6], [2, 7]] :: ·) ++
  out49.map ([[1, 3], [0, 5], [4, 6], [2, 7]] :: ·) ++ [])

theorem checked50 : fastSearch 4 11 [1, 3, 0, 5, 4, 6, 2, 7] = out50 := by
  rewrite [fastSearch_step, next50]
  have terminal : [1, 3, 0, 5, 4, 6, 2, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [0, 5], [4], [6], [2], [7]] = [3, 1, 5, 0, 4, 6, 2, 7] := rfl
  have step1 : afterEvent [[1, 3], [0], [5], [4], [6], [2, 7]] = [3, 1, 0, 5, 4, 6, 7, 2] := rfl
  have step2 : afterEvent [[1], [3], [0, 5], [4], [6], [2, 7]] = [1, 3, 5, 0, 4, 6, 7, 2] := rfl
  have step3 : afterEvent [[1, 3], [0, 5], [4, 6], [2, 7]] = [3, 1, 5, 0, 6, 4, 7, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked35, checked36, checked48, checked49, out50, List.append_assoc]

def out54 : List Schedule := [] ++ (out51.map ([[1], [0], [5], [3, 4, 6], [2], [7]] :: ·) ++
  out52.map ([[1], [0, 5], [3], [4], [6], [2, 7]] :: ·) ++
  out53.map ([[1], [0, 5], [3, 4, 6], [2, 7]] :: ·) ++ [])

theorem checked54 : fastSearch 4 11 [1, 0, 5, 3, 4, 6, 2, 7] = out54 := by
  rewrite [fastSearch_step, next54]
  have terminal : [1, 0, 5, 3, 4, 6, 2, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0], [5], [3, 4, 6], [2], [7]] = [1, 0, 5, 6, 4, 3, 2, 7] := rfl
  have step1 : afterEvent [[1], [0, 5], [3], [4], [6], [2, 7]] = [1, 5, 0, 3, 4, 6, 7, 2] := rfl
  have step2 : afterEvent [[1], [0, 5], [3, 4, 6], [2, 7]] = [1, 5, 0, 6, 4, 3, 7, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked51, checked52, checked53, out54, List.append_assoc]

def out74 : List Schedule := [] ++ (out60.map ([[1, 3, 5], [7], [4], [0], [2], [6]] :: ·) ++
  out61.map ([[1, 3], [5, 7], [4], [0], [2], [6]] :: ·) ++
  out62.map ([[1], [3, 5, 7], [4], [0], [2], [6]] :: ·) ++
  out63.map ([[1, 3], [5], [7], [4], [0, 2], [6]] :: ·) ++
  out64.map ([[1], [3, 5], [7], [4], [0, 2], [6]] :: ·) ++
  out65.map ([[1], [3], [5, 7], [4], [0, 2], [6]] :: ·) ++
  out66.map ([[1, 3], [5], [7], [4], [0], [2, 6]] :: ·) ++
  out67.map ([[1], [3, 5], [7], [4], [0], [2, 6]] :: ·) ++
  out68.map ([[1], [3], [5, 7], [4], [0], [2, 6]] :: ·) ++
  out69.map ([[1], [3], [5], [7], [4], [0, 2, 6]] :: ·) ++
  out70.map ([[1, 3, 5], [7], [4], [0, 2, 6]] :: ·) ++
  out71.map ([[1, 3], [5, 7], [4], [0, 2, 6]] :: ·) ++
  out72.map ([[1], [3, 5, 7], [4], [0, 2, 6]] :: ·) ++
  out73.map ([[1, 3, 5, 7], [4], [0, 2, 6]] :: ·) ++ [])

theorem checked74 : fastSearch 4 9 [1, 3, 5, 7, 4, 0, 2, 6] = out74 := by
  rewrite [fastSearch_step, next74]
  have terminal : [1, 3, 5, 7, 4, 0, 2, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3, 5], [7], [4], [0], [2], [6]] = [5, 3, 1, 7, 4, 0, 2, 6] := rfl
  have step1 : afterEvent [[1, 3], [5, 7], [4], [0], [2], [6]] = [3, 1, 7, 5, 4, 0, 2, 6] := rfl
  have step2 : afterEvent [[1], [3, 5, 7], [4], [0], [2], [6]] = [1, 7, 5, 3, 4, 0, 2, 6] := rfl
  have step3 : afterEvent [[1, 3], [5], [7], [4], [0, 2], [6]] = [3, 1, 5, 7, 4, 2, 0, 6] := rfl
  have step4 : afterEvent [[1], [3, 5], [7], [4], [0, 2], [6]] = [1, 5, 3, 7, 4, 2, 0, 6] := rfl
  have step5 : afterEvent [[1], [3], [5, 7], [4], [0, 2], [6]] = [1, 3, 7, 5, 4, 2, 0, 6] := rfl
  have step6 : afterEvent [[1, 3], [5], [7], [4], [0], [2, 6]] = [3, 1, 5, 7, 4, 0, 6, 2] := rfl
  have step7 : afterEvent [[1], [3, 5], [7], [4], [0], [2, 6]] = [1, 5, 3, 7, 4, 0, 6, 2] := rfl
  have step8 : afterEvent [[1], [3], [5, 7], [4], [0], [2, 6]] = [1, 3, 7, 5, 4, 0, 6, 2] := rfl
  have step9 : afterEvent [[1], [3], [5], [7], [4], [0, 2, 6]] = [1, 3, 5, 7, 4, 6, 2, 0] := rfl
  have step10 : afterEvent [[1, 3, 5], [7], [4], [0, 2, 6]] = [5, 3, 1, 7, 4, 6, 2, 0] := rfl
  have step11 : afterEvent [[1, 3], [5, 7], [4], [0, 2, 6]] = [3, 1, 7, 5, 4, 6, 2, 0] := rfl
  have step12 : afterEvent [[1], [3, 5, 7], [4], [0, 2, 6]] = [1, 7, 5, 3, 4, 6, 2, 0] := rfl
  have step13 : afterEvent [[1, 3, 5, 7], [4], [0, 2, 6]] = [7, 5, 3, 1, 4, 6, 2, 0] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]
  simp only [checked60, checked61, checked62, checked63, checked64, checked65, checked66, checked67, checked68, checked69, checked70, checked71, checked72, checked73, out74, List.append_assoc]

def out79 : List Schedule := [] ++ (out57.map ([[1, 3, 5], [0], [4], [7], [2], [6]] :: ·) ++
  out58.map ([[1, 3, 5], [0, 4], [7], [2], [6]] :: ·) ++
  out59.map ([[1, 3, 5], [0], [4, 7], [2], [6]] :: ·) ++
  out74.map ([[1], [3], [5], [0, 4, 7], [2], [6]] :: ·) ++
  out75.map ([[1, 3, 5], [0, 4, 7], [2], [6]] :: ·) ++
  out42.map ([[1, 3], [5], [0], [4], [7], [2, 6]] :: ·) ++
  out43.map ([[1], [3, 5], [0], [4], [7], [2, 6]] :: ·) ++
  out76.map ([[1, 3], [5], [0, 4, 7], [2, 6]] :: ·) ++
  out77.map ([[1], [3, 5], [0, 4, 7], [2, 6]] :: ·) ++
  out78.map ([[1, 3, 5], [0, 4, 7], [2, 6]] :: ·) ++ [])

theorem checked79 : fastSearch 4 10 [1, 3, 5, 0, 4, 7, 2, 6] = out79 := by
  rewrite [fastSearch_step, next79]
  have terminal : [1, 3, 5, 0, 4, 7, 2, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3, 5], [0], [4], [7], [2], [6]] = [5, 3, 1, 0, 4, 7, 2, 6] := rfl
  have step1 : afterEvent [[1, 3, 5], [0, 4], [7], [2], [6]] = [5, 3, 1, 4, 0, 7, 2, 6] := rfl
  have step2 : afterEvent [[1, 3, 5], [0], [4, 7], [2], [6]] = [5, 3, 1, 0, 7, 4, 2, 6] := rfl
  have step3 : afterEvent [[1], [3], [5], [0, 4, 7], [2], [6]] = [1, 3, 5, 7, 4, 0, 2, 6] := rfl
  have step4 : afterEvent [[1, 3, 5], [0, 4, 7], [2], [6]] = [5, 3, 1, 7, 4, 0, 2, 6] := rfl
  have step5 : afterEvent [[1, 3], [5], [0], [4], [7], [2, 6]] = [3, 1, 5, 0, 4, 7, 6, 2] := rfl
  have step6 : afterEvent [[1], [3, 5], [0], [4], [7], [2, 6]] = [1, 5, 3, 0, 4, 7, 6, 2] := rfl
  have step7 : afterEvent [[1, 3], [5], [0, 4, 7], [2, 6]] = [3, 1, 5, 7, 4, 0, 6, 2] := rfl
  have step8 : afterEvent [[1], [3, 5], [0, 4, 7], [2, 6]] = [1, 5, 3, 7, 4, 0, 6, 2] := rfl
  have step9 : afterEvent [[1, 3, 5], [0, 4, 7], [2, 6]] = [5, 3, 1, 7, 4, 0, 6, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked57, checked58, checked59, checked74, checked75, checked42, checked43, checked76, checked77, checked78, out79, List.append_assoc]

def out80 : List Schedule := [] ++ (out55.map ([[1, 3], [0, 5], [4], [2], [7], [6]] :: ·) ++
  out56.map ([[1, 3], [0], [5], [4], [2, 7], [6]] :: ·) ++
  out79.map ([[1], [3], [0, 5], [4], [2, 7], [6]] :: ·) ++ [])

theorem checked80 : fastSearch 4 11 [1, 3, 0, 5, 4, 2, 7, 6] = out80 := by
  rewrite [fastSearch_step, next80]
  have terminal : [1, 3, 0, 5, 4, 2, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [0, 5], [4], [2], [7], [6]] = [3, 1, 5, 0, 4, 2, 7, 6] := rfl
  have step1 : afterEvent [[1, 3], [0], [5], [4], [2, 7], [6]] = [3, 1, 0, 5, 4, 7, 2, 6] := rfl
  have step2 : afterEvent [[1], [3], [0, 5], [4], [2, 7], [6]] = [1, 3, 5, 0, 4, 7, 2, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked55, checked56, checked79, out80, List.append_assoc]

def out84 : List Schedule := [] ++ (out31.map ([[1], [0, 3, 5], [4], [2], [6], [7]] :: ·) ++
  out50.map ([[1], [0, 3], [5], [4], [2, 6], [7]] :: ·) ++
  out54.map ([[1], [0], [3, 5], [4], [2, 6], [7]] :: ·) ++
  out80.map ([[1], [0, 3], [5], [4], [2], [6, 7]] :: ·) ++
  out81.map ([[1], [0], [3, 5], [4], [2], [6, 7]] :: ·) ++
  out82.map ([[1], [0], [3], [5], [4], [2, 6, 7]] :: ·) ++
  out83.map ([[1], [0, 3, 5], [4], [2, 6, 7]] :: ·) ++ [])

theorem checked84 : fastSearch 4 12 [1, 0, 3, 5, 4, 2, 6, 7] = out84 := by
  rewrite [fastSearch_step, next84]
  have terminal : [1, 0, 3, 5, 4, 2, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 3, 5], [4], [2], [6], [7]] = [1, 5, 3, 0, 4, 2, 6, 7] := rfl
  have step1 : afterEvent [[1], [0, 3], [5], [4], [2, 6], [7]] = [1, 3, 0, 5, 4, 6, 2, 7] := rfl
  have step2 : afterEvent [[1], [0], [3, 5], [4], [2, 6], [7]] = [1, 0, 5, 3, 4, 6, 2, 7] := rfl
  have step3 : afterEvent [[1], [0, 3], [5], [4], [2], [6, 7]] = [1, 3, 0, 5, 4, 2, 7, 6] := rfl
  have step4 : afterEvent [[1], [0], [3, 5], [4], [2], [6, 7]] = [1, 0, 5, 3, 4, 2, 7, 6] := rfl
  have step5 : afterEvent [[1], [0], [3], [5], [4], [2, 6, 7]] = [1, 0, 3, 5, 4, 7, 6, 2] := rfl
  have step6 : afterEvent [[1], [0, 3, 5], [4], [2, 6, 7]] = [1, 5, 3, 0, 4, 7, 6, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked31, checked50, checked54, checked80, checked81, checked82, checked83, out84, List.append_assoc]

def out88 : List Schedule := [] ++ (out85.map ([[3], [1], [2], [0, 4, 6], [5], [7]] :: ·) ++
  out86.map ([[3], [1, 2], [0], [4], [6], [5, 7]] :: ·) ++
  out87.map ([[3], [1, 2], [0, 4, 6], [5, 7]] :: ·) ++ [])

theorem checked88 : fastSearch 4 11 [3, 1, 2, 0, 4, 6, 5, 7] = out88 := by
  rewrite [fastSearch_step, next88]
  have terminal : [3, 1, 2, 0, 4, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [1], [2], [0, 4, 6], [5], [7]] = [3, 1, 2, 6, 4, 0, 5, 7] := rfl
  have step1 : afterEvent [[3], [1, 2], [0], [4], [6], [5, 7]] = [3, 2, 1, 0, 4, 6, 7, 5] := rfl
  have step2 : afterEvent [[3], [1, 2], [0, 4, 6], [5, 7]] = [3, 2, 1, 6, 4, 0, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked85, checked86, checked87, out88, List.append_assoc]

def out101 : List Schedule := [] ++ (out91.map ([[1, 3, 6], [0], [4], [5], [2], [7]] :: ·) ++
  out92.map ([[1, 3, 6], [0, 4], [5], [2], [7]] :: ·) ++
  out93.map ([[1, 3, 6], [0], [4, 5], [2], [7]] :: ·) ++
  out94.map ([[1], [3], [6], [0, 4, 5], [2], [7]] :: ·) ++
  out95.map ([[1, 3, 6], [0, 4, 5], [2], [7]] :: ·) ++
  out96.map ([[1, 3], [6], [0], [4], [5], [2, 7]] :: ·) ++
  out97.map ([[1], [3, 6], [0], [4], [5], [2, 7]] :: ·) ++
  out98.map ([[1, 3], [6], [0, 4, 5], [2, 7]] :: ·) ++
  out99.map ([[1], [3, 6], [0, 4, 5], [2, 7]] :: ·) ++
  out100.map ([[1, 3, 6], [0, 4, 5], [2, 7]] :: ·) ++ [])

theorem checked101 : fastSearch 4 10 [1, 3, 6, 0, 4, 5, 2, 7] = out101 := by
  rewrite [fastSearch_step, next101]
  have terminal : [1, 3, 6, 0, 4, 5, 2, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3, 6], [0], [4], [5], [2], [7]] = [6, 3, 1, 0, 4, 5, 2, 7] := rfl
  have step1 : afterEvent [[1, 3, 6], [0, 4], [5], [2], [7]] = [6, 3, 1, 4, 0, 5, 2, 7] := rfl
  have step2 : afterEvent [[1, 3, 6], [0], [4, 5], [2], [7]] = [6, 3, 1, 0, 5, 4, 2, 7] := rfl
  have step3 : afterEvent [[1], [3], [6], [0, 4, 5], [2], [7]] = [1, 3, 6, 5, 4, 0, 2, 7] := rfl
  have step4 : afterEvent [[1, 3, 6], [0, 4, 5], [2], [7]] = [6, 3, 1, 5, 4, 0, 2, 7] := rfl
  have step5 : afterEvent [[1, 3], [6], [0], [4], [5], [2, 7]] = [3, 1, 6, 0, 4, 5, 7, 2] := rfl
  have step6 : afterEvent [[1], [3, 6], [0], [4], [5], [2, 7]] = [1, 6, 3, 0, 4, 5, 7, 2] := rfl
  have step7 : afterEvent [[1, 3], [6], [0, 4, 5], [2, 7]] = [3, 1, 6, 5, 4, 0, 7, 2] := rfl
  have step8 : afterEvent [[1], [3, 6], [0, 4, 5], [2, 7]] = [1, 6, 3, 5, 4, 0, 7, 2] := rfl
  have step9 : afterEvent [[1, 3, 6], [0, 4, 5], [2, 7]] = [6, 3, 1, 5, 4, 0, 7, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked91, checked92, checked93, checked94, checked95, checked96, checked97, checked98, checked99, checked100, out101, List.append_assoc]

def out107 : List Schedule := [] ++ (out103.map ([[1, 3, 6], [0], [4], [2], [7], [5]] :: ·) ++
  out104.map ([[1, 3, 6], [0, 4], [2], [7], [5]] :: ·) ++
  out105.map ([[1, 3], [6], [0], [4], [2, 7], [5]] :: ·) ++
  out106.map ([[1], [3, 6], [0], [4], [2, 7], [5]] :: ·) ++ [])

theorem checked107 : fastSearch 4 10 [1, 3, 6, 0, 4, 2, 7, 5] = out107 := by
  rewrite [fastSearch_step, next107]
  have terminal : [1, 3, 6, 0, 4, 2, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3, 6], [0], [4], [2], [7], [5]] = [6, 3, 1, 0, 4, 2, 7, 5] := rfl
  have step1 : afterEvent [[1, 3, 6], [0, 4], [2], [7], [5]] = [6, 3, 1, 4, 0, 2, 7, 5] := rfl
  have step2 : afterEvent [[1, 3], [6], [0], [4], [2, 7], [5]] = [3, 1, 6, 0, 4, 7, 2, 5] := rfl
  have step3 : afterEvent [[1], [3, 6], [0], [4], [2, 7], [5]] = [1, 6, 3, 0, 4, 7, 2, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked103, checked104, checked105, checked106, out107, List.append_assoc]

def out110 : List Schedule := [] ++ (out89.map ([[1, 3], [0, 6], [4], [2], [5], [7]] :: ·) ++
  out90.map ([[1, 3], [0], [6], [4], [2, 5], [7]] :: ·) ++
  out101.map ([[1], [3], [0, 6], [4], [2, 5], [7]] :: ·) ++
  out102.map ([[1, 3], [0], [6], [4], [2], [5, 7]] :: ·) ++
  out107.map ([[1], [3], [0, 6], [4], [2], [5, 7]] :: ·) ++
  out108.map ([[1], [3], [0], [6], [4], [2, 5, 7]] :: ·) ++
  out109.map ([[1, 3], [0, 6], [4], [2, 5, 7]] :: ·) ++ [])

theorem checked110 : fastSearch 4 11 [1, 3, 0, 6, 4, 2, 5, 7] = out110 := by
  rewrite [fastSearch_step, next110]
  have terminal : [1, 3, 0, 6, 4, 2, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [0, 6], [4], [2], [5], [7]] = [3, 1, 6, 0, 4, 2, 5, 7] := rfl
  have step1 : afterEvent [[1, 3], [0], [6], [4], [2, 5], [7]] = [3, 1, 0, 6, 4, 5, 2, 7] := rfl
  have step2 : afterEvent [[1], [3], [0, 6], [4], [2, 5], [7]] = [1, 3, 6, 0, 4, 5, 2, 7] := rfl
  have step3 : afterEvent [[1, 3], [0], [6], [4], [2], [5, 7]] = [3, 1, 0, 6, 4, 2, 7, 5] := rfl
  have step4 : afterEvent [[1], [3], [0, 6], [4], [2], [5, 7]] = [1, 3, 6, 0, 4, 2, 7, 5] := rfl
  have step5 : afterEvent [[1], [3], [0], [6], [4], [2, 5, 7]] = [1, 3, 0, 6, 4, 7, 5, 2] := rfl
  have step6 : afterEvent [[1, 3], [0, 6], [4], [2, 5, 7]] = [3, 1, 6, 0, 4, 7, 5, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked89, checked90, checked101, checked102, checked107, checked108, checked109, out110, List.append_assoc]

def out116 : List Schedule := [] ++ (out113.map ([[1], [3], [2], [0, 4, 6], [7], [5]] :: ·) ++
  out114.map ([[1, 3], [2], [0], [4], [6, 7], [5]] :: ·) ++
  out115.map ([[1, 3], [2], [0, 4, 6, 7], [5]] :: ·) ++ [])

theorem checked116 : fastSearch 4 11 [1, 3, 2, 0, 4, 6, 7, 5] = out116 := by
  rewrite [fastSearch_step, next116]
  have terminal : [1, 3, 2, 0, 4, 6, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [3], [2], [0, 4, 6], [7], [5]] = [1, 3, 2, 6, 4, 0, 7, 5] := rfl
  have step1 : afterEvent [[1, 3], [2], [0], [4], [6, 7], [5]] = [3, 1, 2, 0, 4, 7, 6, 5] := rfl
  have step2 : afterEvent [[1, 3], [2], [0, 4, 6, 7], [5]] = [3, 1, 2, 7, 6, 4, 0, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked113, checked114, checked115, out116, List.append_assoc]

def out122 : List Schedule := [] ++ (out88.map ([[1, 3], [0, 2], [4], [6], [5], [7]] :: ·) ++
  out110.map ([[1], [3], [0], [2, 4, 6], [5], [7]] :: ·) ++
  out111.map ([[1, 3], [0, 2, 4, 6], [5], [7]] :: ·) ++
  out112.map ([[1, 3], [0], [2], [4], [6], [5, 7]] :: ·) ++
  out116.map ([[1], [3], [0, 2], [4], [6], [5, 7]] :: ·) ++
  out117.map ([[1, 3], [0, 2, 4], [6], [5, 7]] :: ·) ++
  out118.map ([[1, 3], [0, 2], [4, 6], [5, 7]] :: ·) ++
  out119.map ([[1, 3], [0], [2, 4, 6], [5, 7]] :: ·) ++
  out120.map ([[1], [3], [0, 2, 4, 6], [5, 7]] :: ·) ++
  out121.map ([[1, 3], [0, 2, 4, 6], [5, 7]] :: ·) ++ [])

theorem checked122 : fastSearch 4 12 [1, 3, 0, 2, 4, 6, 5, 7] = out122 := by
  rewrite [fastSearch_step, next122]
  have terminal : [1, 3, 0, 2, 4, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [0, 2], [4], [6], [5], [7]] = [3, 1, 2, 0, 4, 6, 5, 7] := rfl
  have step1 : afterEvent [[1], [3], [0], [2, 4, 6], [5], [7]] = [1, 3, 0, 6, 4, 2, 5, 7] := rfl
  have step2 : afterEvent [[1, 3], [0, 2, 4, 6], [5], [7]] = [3, 1, 6, 4, 2, 0, 5, 7] := rfl
  have step3 : afterEvent [[1, 3], [0], [2], [4], [6], [5, 7]] = [3, 1, 0, 2, 4, 6, 7, 5] := rfl
  have step4 : afterEvent [[1], [3], [0, 2], [4], [6], [5, 7]] = [1, 3, 2, 0, 4, 6, 7, 5] := rfl
  have step5 : afterEvent [[1, 3], [0, 2, 4], [6], [5, 7]] = [3, 1, 4, 2, 0, 6, 7, 5] := rfl
  have step6 : afterEvent [[1, 3], [0, 2], [4, 6], [5, 7]] = [3, 1, 2, 0, 6, 4, 7, 5] := rfl
  have step7 : afterEvent [[1, 3], [0], [2, 4, 6], [5, 7]] = [3, 1, 0, 6, 4, 2, 7, 5] := rfl
  have step8 : afterEvent [[1], [3], [0, 2, 4, 6], [5, 7]] = [1, 3, 6, 4, 2, 0, 7, 5] := rfl
  have step9 : afterEvent [[1, 3], [0, 2, 4, 6], [5, 7]] = [3, 1, 6, 4, 2, 0, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked88, checked110, checked111, checked112, checked116, checked117, checked118, checked119, checked120, checked121, out122, List.append_assoc]

def out134 : List Schedule := [] ++ (out127.map ([[1, 3], [2, 7], [4], [0], [5], [6]] :: ·) ++
  out128.map ([[1, 3], [2], [7], [4], [0, 5], [6]] :: ·) ++
  out129.map ([[1], [3], [2, 7], [4], [0, 5], [6]] :: ·) ++
  out130.map ([[1, 3], [2], [7], [4], [0], [5, 6]] :: ·) ++
  out131.map ([[1], [3], [2, 7], [4], [0], [5, 6]] :: ·) ++
  out132.map ([[1], [3], [2], [7], [4], [0, 5, 6]] :: ·) ++
  out133.map ([[1, 3], [2, 7], [4], [0, 5, 6]] :: ·) ++ [])

theorem checked134 : fastSearch 4 10 [1, 3, 2, 7, 4, 0, 5, 6] = out134 := by
  rewrite [fastSearch_step, next134]
  have terminal : [1, 3, 2, 7, 4, 0, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [2, 7], [4], [0], [5], [6]] = [3, 1, 7, 2, 4, 0, 5, 6] := rfl
  have step1 : afterEvent [[1, 3], [2], [7], [4], [0, 5], [6]] = [3, 1, 2, 7, 4, 5, 0, 6] := rfl
  have step2 : afterEvent [[1], [3], [2, 7], [4], [0, 5], [6]] = [1, 3, 7, 2, 4, 5, 0, 6] := rfl
  have step3 : afterEvent [[1, 3], [2], [7], [4], [0], [5, 6]] = [3, 1, 2, 7, 4, 0, 6, 5] := rfl
  have step4 : afterEvent [[1], [3], [2, 7], [4], [0], [5, 6]] = [1, 3, 7, 2, 4, 0, 6, 5] := rfl
  have step5 : afterEvent [[1], [3], [2], [7], [4], [0, 5, 6]] = [1, 3, 2, 7, 4, 6, 5, 0] := rfl
  have step6 : afterEvent [[1, 3], [2, 7], [4], [0, 5, 6]] = [3, 1, 7, 2, 4, 6, 5, 0] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked127, checked128, checked129, checked130, checked131, checked132, checked133, out134, List.append_assoc]

def out136 : List Schedule := [] ++ (out134.map ([[1], [3], [2], [0, 4, 7], [5], [6]] :: ·) ++
  out114.map ([[1, 3], [2], [0], [4], [7], [5, 6]] :: ·) ++
  out135.map ([[1, 3], [2], [0, 4, 7], [5, 6]] :: ·) ++ [])

theorem checked136 : fastSearch 4 11 [1, 3, 2, 0, 4, 7, 5, 6] = out136 := by
  rewrite [fastSearch_step, next136]
  have terminal : [1, 3, 2, 0, 4, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [3], [2], [0, 4, 7], [5], [6]] = [1, 3, 2, 7, 4, 0, 5, 6] := rfl
  have step1 : afterEvent [[1, 3], [2], [0], [4], [7], [5, 6]] = [3, 1, 2, 0, 4, 7, 6, 5] := rfl
  have step2 : afterEvent [[1, 3], [2], [0, 4, 7], [5, 6]] = [3, 1, 2, 7, 4, 0, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked134, checked114, checked135, out136, List.append_assoc]

def out142 : List Schedule := [] ++ (out124.map ([[1, 3], [0, 2], [4], [5], [7], [6]] :: ·) ++
  out80.map ([[1], [3], [0], [2, 4, 5], [7], [6]] :: ·) ++
  out125.map ([[1, 3], [0, 2, 4, 5], [7], [6]] :: ·) ++
  out126.map ([[1, 3], [0], [2], [4], [5, 7], [6]] :: ·) ++
  out136.map ([[1], [3], [0, 2], [4], [5, 7], [6]] :: ·) ++
  out137.map ([[1, 3], [0, 2, 4], [5, 7], [6]] :: ·) ++
  out138.map ([[1, 3], [0, 2], [4, 5, 7], [6]] :: ·) ++
  out139.map ([[1, 3], [0], [2, 4, 5, 7], [6]] :: ·) ++
  out140.map ([[1], [3], [0, 2, 4, 5, 7], [6]] :: ·) ++
  out141.map ([[1, 3], [0, 2, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked142 : fastSearch 4 12 [1, 3, 0, 2, 4, 5, 7, 6] = out142 := by
  rewrite [fastSearch_step, next142]
  have terminal : [1, 3, 0, 2, 4, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [0, 2], [4], [5], [7], [6]] = [3, 1, 2, 0, 4, 5, 7, 6] := rfl
  have step1 : afterEvent [[1], [3], [0], [2, 4, 5], [7], [6]] = [1, 3, 0, 5, 4, 2, 7, 6] := rfl
  have step2 : afterEvent [[1, 3], [0, 2, 4, 5], [7], [6]] = [3, 1, 5, 4, 2, 0, 7, 6] := rfl
  have step3 : afterEvent [[1, 3], [0], [2], [4], [5, 7], [6]] = [3, 1, 0, 2, 4, 7, 5, 6] := rfl
  have step4 : afterEvent [[1], [3], [0, 2], [4], [5, 7], [6]] = [1, 3, 2, 0, 4, 7, 5, 6] := rfl
  have step5 : afterEvent [[1, 3], [0, 2, 4], [5, 7], [6]] = [3, 1, 4, 2, 0, 7, 5, 6] := rfl
  have step6 : afterEvent [[1, 3], [0, 2], [4, 5, 7], [6]] = [3, 1, 2, 0, 7, 5, 4, 6] := rfl
  have step7 : afterEvent [[1, 3], [0], [2, 4, 5, 7], [6]] = [3, 1, 0, 7, 5, 4, 2, 6] := rfl
  have step8 : afterEvent [[1], [3], [0, 2, 4, 5, 7], [6]] = [1, 3, 7, 5, 4, 2, 0, 6] := rfl
  have step9 : afterEvent [[1, 3], [0, 2, 4, 5, 7], [6]] = [3, 1, 7, 5, 4, 2, 0, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked124, checked80, checked125, checked126, checked136, checked137, checked138, checked139, checked140, checked141, out142, List.append_assoc]

def out159 : List Schedule := [] ++ (out75.map ([[1, 3, 5], [7], [4], [0], [2], [6]] :: ·) ++
  out148.map ([[1, 3], [5, 7], [4], [0], [2], [6]] :: ·) ++
  out149.map ([[1], [3, 5, 7], [4], [0], [2], [6]] :: ·) ++
  out150.map ([[1, 3], [5], [7], [4], [0, 2], [6]] :: ·) ++
  out151.map ([[1], [3, 5], [7], [4], [0, 2], [6]] :: ·) ++
  out152.map ([[1], [3], [5, 7], [4], [0, 2], [6]] :: ·) ++
  out76.map ([[1, 3], [5], [7], [4], [0], [2, 6]] :: ·) ++
  out77.map ([[1], [3, 5], [7], [4], [0], [2, 6]] :: ·) ++
  out153.map ([[1], [3], [5, 7], [4], [0], [2, 6]] :: ·) ++
  out154.map ([[1], [3], [5], [7], [4], [0, 2, 6]] :: ·) ++
  out155.map ([[1, 3, 5], [7], [4], [0, 2, 6]] :: ·) ++
  out156.map ([[1, 3], [5, 7], [4], [0, 2, 6]] :: ·) ++
  out157.map ([[1], [3, 5, 7], [4], [0, 2, 6]] :: ·) ++
  out158.map ([[1, 3, 5, 7], [4], [0, 2, 6]] :: ·) ++ [])

theorem checked159 : fastSearch 4 10 [1, 3, 5, 7, 4, 0, 2, 6] = out159 := by
  rewrite [fastSearch_step, next159]
  have terminal : [1, 3, 5, 7, 4, 0, 2, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3, 5], [7], [4], [0], [2], [6]] = [5, 3, 1, 7, 4, 0, 2, 6] := rfl
  have step1 : afterEvent [[1, 3], [5, 7], [4], [0], [2], [6]] = [3, 1, 7, 5, 4, 0, 2, 6] := rfl
  have step2 : afterEvent [[1], [3, 5, 7], [4], [0], [2], [6]] = [1, 7, 5, 3, 4, 0, 2, 6] := rfl
  have step3 : afterEvent [[1, 3], [5], [7], [4], [0, 2], [6]] = [3, 1, 5, 7, 4, 2, 0, 6] := rfl
  have step4 : afterEvent [[1], [3, 5], [7], [4], [0, 2], [6]] = [1, 5, 3, 7, 4, 2, 0, 6] := rfl
  have step5 : afterEvent [[1], [3], [5, 7], [4], [0, 2], [6]] = [1, 3, 7, 5, 4, 2, 0, 6] := rfl
  have step6 : afterEvent [[1, 3], [5], [7], [4], [0], [2, 6]] = [3, 1, 5, 7, 4, 0, 6, 2] := rfl
  have step7 : afterEvent [[1], [3, 5], [7], [4], [0], [2, 6]] = [1, 5, 3, 7, 4, 0, 6, 2] := rfl
  have step8 : afterEvent [[1], [3], [5, 7], [4], [0], [2, 6]] = [1, 3, 7, 5, 4, 0, 6, 2] := rfl
  have step9 : afterEvent [[1], [3], [5], [7], [4], [0, 2, 6]] = [1, 3, 5, 7, 4, 6, 2, 0] := rfl
  have step10 : afterEvent [[1, 3, 5], [7], [4], [0, 2, 6]] = [5, 3, 1, 7, 4, 6, 2, 0] := rfl
  have step11 : afterEvent [[1, 3], [5, 7], [4], [0, 2, 6]] = [3, 1, 7, 5, 4, 6, 2, 0] := rfl
  have step12 : afterEvent [[1], [3, 5, 7], [4], [0, 2, 6]] = [1, 7, 5, 3, 4, 6, 2, 0] := rfl
  have step13 : afterEvent [[1, 3, 5, 7], [4], [0, 2, 6]] = [7, 5, 3, 1, 4, 6, 2, 0] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]
  simp only [checked75, checked148, checked149, checked150, checked151, checked152, checked76, checked77, checked153, checked154, checked155, checked156, checked157, checked158, out159, List.append_assoc]

def out166 : List Schedule := [] ++ (out145.map ([[1, 3, 5], [0], [4], [7], [2], [6]] :: ·) ++
  out146.map ([[1, 3, 5], [0, 4], [7], [2], [6]] :: ·) ++
  out147.map ([[1, 3, 5], [0], [4, 7], [2], [6]] :: ·) ++
  out159.map ([[1], [3], [5], [0, 4, 7], [2], [6]] :: ·) ++
  out160.map ([[1, 3, 5], [0, 4, 7], [2], [6]] :: ·) ++
  out161.map ([[1, 3], [5], [0], [4], [7], [2, 6]] :: ·) ++
  out162.map ([[1], [3, 5], [0], [4], [7], [2, 6]] :: ·) ++
  out163.map ([[1, 3], [5], [0, 4, 7], [2, 6]] :: ·) ++
  out164.map ([[1], [3, 5], [0, 4, 7], [2, 6]] :: ·) ++
  out165.map ([[1, 3, 5], [0, 4, 7], [2, 6]] :: ·) ++ [])

theorem checked166 : fastSearch 4 11 [1, 3, 5, 0, 4, 7, 2, 6] = out166 := by
  rewrite [fastSearch_step, next166]
  have terminal : [1, 3, 5, 0, 4, 7, 2, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3, 5], [0], [4], [7], [2], [6]] = [5, 3, 1, 0, 4, 7, 2, 6] := rfl
  have step1 : afterEvent [[1, 3, 5], [0, 4], [7], [2], [6]] = [5, 3, 1, 4, 0, 7, 2, 6] := rfl
  have step2 : afterEvent [[1, 3, 5], [0], [4, 7], [2], [6]] = [5, 3, 1, 0, 7, 4, 2, 6] := rfl
  have step3 : afterEvent [[1], [3], [5], [0, 4, 7], [2], [6]] = [1, 3, 5, 7, 4, 0, 2, 6] := rfl
  have step4 : afterEvent [[1, 3, 5], [0, 4, 7], [2], [6]] = [5, 3, 1, 7, 4, 0, 2, 6] := rfl
  have step5 : afterEvent [[1, 3], [5], [0], [4], [7], [2, 6]] = [3, 1, 5, 0, 4, 7, 6, 2] := rfl
  have step6 : afterEvent [[1], [3, 5], [0], [4], [7], [2, 6]] = [1, 5, 3, 0, 4, 7, 6, 2] := rfl
  have step7 : afterEvent [[1, 3], [5], [0, 4, 7], [2, 6]] = [3, 1, 5, 7, 4, 0, 6, 2] := rfl
  have step8 : afterEvent [[1], [3, 5], [0, 4, 7], [2, 6]] = [1, 5, 3, 7, 4, 0, 6, 2] := rfl
  have step9 : afterEvent [[1, 3, 5], [0, 4, 7], [2, 6]] = [5, 3, 1, 7, 4, 0, 6, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked145, checked146, checked147, checked159, checked160, checked161, checked162, checked163, checked164, checked165, out166, List.append_assoc]

def out167 : List Schedule := [] ++ (out143.map ([[1, 3], [0, 5], [4], [2], [7], [6]] :: ·) ++
  out144.map ([[1, 3], [0], [5], [4], [2, 7], [6]] :: ·) ++
  out166.map ([[1], [3], [0, 5], [4], [2, 7], [6]] :: ·) ++ [])

theorem checked167 : fastSearch 4 12 [1, 3, 0, 5, 4, 2, 7, 6] = out167 := by
  rewrite [fastSearch_step, next167]
  have terminal : [1, 3, 0, 5, 4, 2, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [0, 5], [4], [2], [7], [6]] = [3, 1, 5, 0, 4, 2, 7, 6] := rfl
  have step1 : afterEvent [[1, 3], [0], [5], [4], [2, 7], [6]] = [3, 1, 0, 5, 4, 7, 2, 6] := rfl
  have step2 : afterEvent [[1], [3], [0, 5], [4], [2, 7], [6]] = [1, 3, 5, 0, 4, 7, 2, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked143, checked144, checked166, out167, List.append_assoc]

def out172 : List Schedule := [] ++ (out169.map ([[1], [3], [0, 4, 7], [2], [6], [5]] :: ·) ++
  out170.map ([[1, 3], [0], [4], [7], [2, 6], [5]] :: ·) ++
  out171.map ([[1, 3], [0, 4, 7], [2, 6], [5]] :: ·) ++ [])

theorem checked172 : fastSearch 4 11 [1, 3, 0, 4, 7, 2, 6, 5] = out172 := by
  rewrite [fastSearch_step, next172]
  have terminal : [1, 3, 0, 4, 7, 2, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [3], [0, 4, 7], [2], [6], [5]] = [1, 3, 7, 4, 0, 2, 6, 5] := rfl
  have step1 : afterEvent [[1, 3], [0], [4], [7], [2, 6], [5]] = [3, 1, 0, 4, 7, 6, 2, 5] := rfl
  have step2 : afterEvent [[1, 3], [0, 4, 7], [2, 6], [5]] = [3, 1, 7, 4, 0, 6, 2, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked169, checked170, checked171, out172, List.append_assoc]

def out173 : List Schedule := [] ++ (out172.map ([[1], [0, 3], [4], [2, 7], [6], [5]] :: ·) ++ [])

theorem checked173 : fastSearch 4 12 [1, 0, 3, 4, 2, 7, 6, 5] = out173 := by
  rewrite [fastSearch_step, next173]
  have terminal : [1, 0, 3, 4, 2, 7, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 3], [4], [2, 7], [6], [5]] = [1, 3, 0, 4, 7, 2, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0]
  simp only [checked172, out173, List.append_assoc]

def out177 : List Schedule := [] ++ (out84.map ([[1], [0], [3], [2, 4, 5], [6], [7]] :: ·) ++
  out122.map ([[1], [0, 3], [2], [4], [5, 6], [7]] :: ·) ++
  out123.map ([[1], [0, 3], [2, 4, 5, 6], [7]] :: ·) ++
  out142.map ([[1], [0, 3], [2], [4], [5], [6, 7]] :: ·) ++
  out167.map ([[1], [0, 3], [2, 4, 5], [6, 7]] :: ·) ++
  out168.map ([[1], [0], [3], [2], [4], [5, 6, 7]] :: ·) ++
  out173.map ([[1], [0], [3], [2, 4], [5, 6, 7]] :: ·) ++
  out174.map ([[1], [0, 3], [2], [4, 5, 6, 7]] :: ·) ++
  out175.map ([[1], [0], [3], [2, 4, 5, 6, 7]] :: ·) ++
  out176.map ([[1], [0, 3], [2, 4, 5, 6, 7]] :: ·) ++ [])

theorem checked177 : fastSearch 4 13 [1, 0, 3, 2, 4, 5, 6, 7] = out177 := by
  rewrite [fastSearch_step, next177]
  have terminal : [1, 0, 3, 2, 4, 5, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0], [3], [2, 4, 5], [6], [7]] = [1, 0, 3, 5, 4, 2, 6, 7] := rfl
  have step1 : afterEvent [[1], [0, 3], [2], [4], [5, 6], [7]] = [1, 3, 0, 2, 4, 6, 5, 7] := rfl
  have step2 : afterEvent [[1], [0, 3], [2, 4, 5, 6], [7]] = [1, 3, 0, 6, 5, 4, 2, 7] := rfl
  have step3 : afterEvent [[1], [0, 3], [2], [4], [5], [6, 7]] = [1, 3, 0, 2, 4, 5, 7, 6] := rfl
  have step4 : afterEvent [[1], [0, 3], [2, 4, 5], [6, 7]] = [1, 3, 0, 5, 4, 2, 7, 6] := rfl
  have step5 : afterEvent [[1], [0], [3], [2], [4], [5, 6, 7]] = [1, 0, 3, 2, 4, 7, 6, 5] := rfl
  have step6 : afterEvent [[1], [0], [3], [2, 4], [5, 6, 7]] = [1, 0, 3, 4, 2, 7, 6, 5] := rfl
  have step7 : afterEvent [[1], [0, 3], [2], [4, 5, 6, 7]] = [1, 3, 0, 2, 7, 6, 5, 4] := rfl
  have step8 : afterEvent [[1], [0], [3], [2, 4, 5, 6, 7]] = [1, 0, 3, 7, 6, 5, 4, 2] := rfl
  have step9 : afterEvent [[1], [0, 3], [2, 4, 5, 6, 7]] = [1, 3, 0, 7, 6, 5, 4, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked84, checked122, checked123, checked142, checked167, checked168, checked173, checked174, checked175, checked176, out177, List.append_assoc]

def out182 : List Schedule := [] ++ (out178.map ([[3], [0, 5], [2], [4], [1, 6], [7]] :: ·) ++
  out179.map ([[3], [0, 5], [2], [4], [1], [6, 7]] :: ·) ++
  out180.map ([[3], [0], [5], [2], [4], [1, 6, 7]] :: ·) ++
  out181.map ([[3], [0], [5], [2, 4], [1, 6, 7]] :: ·) ++ [])

theorem checked182 : fastSearch 4 11 [3, 0, 5, 2, 4, 1, 6, 7] = out182 := by
  rewrite [fastSearch_step, next182]
  have terminal : [3, 0, 5, 2, 4, 1, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [0, 5], [2], [4], [1, 6], [7]] = [3, 5, 0, 2, 4, 6, 1, 7] := rfl
  have step1 : afterEvent [[3], [0, 5], [2], [4], [1], [6, 7]] = [3, 5, 0, 2, 4, 1, 7, 6] := rfl
  have step2 : afterEvent [[3], [0], [5], [2], [4], [1, 6, 7]] = [3, 0, 5, 2, 4, 7, 6, 1] := rfl
  have step3 : afterEvent [[3], [0], [5], [2, 4], [1, 6, 7]] = [3, 0, 5, 4, 2, 7, 6, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked178, checked179, checked180, checked181, out182, List.append_assoc]

def out194 : List Schedule := [] ++ (out184.map ([[0, 3, 5], [2], [4], [6], [1], [7]] :: ·) ++
  out185.map ([[0, 3, 5], [2, 4], [6], [1], [7]] :: ·) ++
  out186.map ([[0, 3, 5], [2], [4, 6], [1], [7]] :: ·) ++
  out187.map ([[0], [3], [5], [2, 4, 6], [1], [7]] :: ·) ++
  out188.map ([[0, 3, 5], [2, 4, 6], [1], [7]] :: ·) ++
  out189.map ([[0, 3], [5], [2], [4], [6], [1, 7]] :: ·) ++
  out190.map ([[0], [3, 5], [2], [4], [6], [1, 7]] :: ·) ++
  out191.map ([[0, 3], [5], [2, 4, 6], [1, 7]] :: ·) ++
  out192.map ([[0], [3, 5], [2, 4, 6], [1, 7]] :: ·) ++
  out193.map ([[0, 3, 5], [2, 4, 6], [1, 7]] :: ·) ++ [])

theorem checked194 : fastSearch 4 11 [0, 3, 5, 2, 4, 6, 1, 7] = out194 := by
  rewrite [fastSearch_step, next194]
  have terminal : [0, 3, 5, 2, 4, 6, 1, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3, 5], [2], [4], [6], [1], [7]] = [5, 3, 0, 2, 4, 6, 1, 7] := rfl
  have step1 : afterEvent [[0, 3, 5], [2, 4], [6], [1], [7]] = [5, 3, 0, 4, 2, 6, 1, 7] := rfl
  have step2 : afterEvent [[0, 3, 5], [2], [4, 6], [1], [7]] = [5, 3, 0, 2, 6, 4, 1, 7] := rfl
  have step3 : afterEvent [[0], [3], [5], [2, 4, 6], [1], [7]] = [0, 3, 5, 6, 4, 2, 1, 7] := rfl
  have step4 : afterEvent [[0, 3, 5], [2, 4, 6], [1], [7]] = [5, 3, 0, 6, 4, 2, 1, 7] := rfl
  have step5 : afterEvent [[0, 3], [5], [2], [4], [6], [1, 7]] = [3, 0, 5, 2, 4, 6, 7, 1] := rfl
  have step6 : afterEvent [[0], [3, 5], [2], [4], [6], [1, 7]] = [0, 5, 3, 2, 4, 6, 7, 1] := rfl
  have step7 : afterEvent [[0, 3], [5], [2, 4, 6], [1, 7]] = [3, 0, 5, 6, 4, 2, 7, 1] := rfl
  have step8 : afterEvent [[0], [3, 5], [2, 4, 6], [1, 7]] = [0, 5, 3, 6, 4, 2, 7, 1] := rfl
  have step9 : afterEvent [[0, 3, 5], [2, 4, 6], [1, 7]] = [5, 3, 0, 6, 4, 2, 7, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked184, checked185, checked186, checked187, checked188, checked189, checked190, checked191, checked192, checked193, out194, List.append_assoc]

def out199 : List Schedule := [] ++ (out182.map ([[0, 3], [2, 5], [4], [1], [6], [7]] :: ·) ++
  out183.map ([[0, 3], [2], [5], [4], [1, 6], [7]] :: ·) ++
  out194.map ([[0], [3], [2, 5], [4], [1, 6], [7]] :: ·) ++
  out195.map ([[0, 3], [2], [5], [4], [1], [6, 7]] :: ·) ++
  out196.map ([[0], [3], [2, 5], [4], [1], [6, 7]] :: ·) ++
  out197.map ([[0], [3], [2], [5], [4], [1, 6, 7]] :: ·) ++
  out198.map ([[0, 3], [2, 5], [4], [1, 6, 7]] :: ·) ++ [])

theorem checked199 : fastSearch 4 12 [0, 3, 2, 5, 4, 1, 6, 7] = out199 := by
  rewrite [fastSearch_step, next199]
  have terminal : [0, 3, 2, 5, 4, 1, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [2, 5], [4], [1], [6], [7]] = [3, 0, 5, 2, 4, 1, 6, 7] := rfl
  have step1 : afterEvent [[0, 3], [2], [5], [4], [1, 6], [7]] = [3, 0, 2, 5, 4, 6, 1, 7] := rfl
  have step2 : afterEvent [[0], [3], [2, 5], [4], [1, 6], [7]] = [0, 3, 5, 2, 4, 6, 1, 7] := rfl
  have step3 : afterEvent [[0, 3], [2], [5], [4], [1], [6, 7]] = [3, 0, 2, 5, 4, 1, 7, 6] := rfl
  have step4 : afterEvent [[0], [3], [2, 5], [4], [1], [6, 7]] = [0, 3, 5, 2, 4, 1, 7, 6] := rfl
  have step5 : afterEvent [[0], [3], [2], [5], [4], [1, 6, 7]] = [0, 3, 2, 5, 4, 7, 6, 1] := rfl
  have step6 : afterEvent [[0, 3], [2, 5], [4], [1, 6, 7]] = [3, 0, 5, 2, 4, 7, 6, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked182, checked183, checked194, checked195, checked196, checked197, checked198, out199, List.append_assoc]

def out207 : List Schedule := [] ++ (out200.map ([[3], [0, 2, 6], [4], [1], [5], [7]] :: ·) ++
  out201.map ([[3], [0, 2], [6], [4], [1, 5], [7]] :: ·) ++
  out202.map ([[3], [0], [2, 6], [4], [1, 5], [7]] :: ·) ++
  out203.map ([[3], [0, 2], [6], [4], [1], [5, 7]] :: ·) ++
  out204.map ([[3], [0], [2, 6], [4], [1], [5, 7]] :: ·) ++
  out205.map ([[3], [0], [2], [6], [4], [1, 5, 7]] :: ·) ++
  out206.map ([[3], [0, 2, 6], [4], [1, 5, 7]] :: ·) ++ [])

theorem checked207 : fastSearch 4 11 [3, 0, 2, 6, 4, 1, 5, 7] = out207 := by
  rewrite [fastSearch_step, next207]
  have terminal : [3, 0, 2, 6, 4, 1, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [0, 2, 6], [4], [1], [5], [7]] = [3, 6, 2, 0, 4, 1, 5, 7] := rfl
  have step1 : afterEvent [[3], [0, 2], [6], [4], [1, 5], [7]] = [3, 2, 0, 6, 4, 5, 1, 7] := rfl
  have step2 : afterEvent [[3], [0], [2, 6], [4], [1, 5], [7]] = [3, 0, 6, 2, 4, 5, 1, 7] := rfl
  have step3 : afterEvent [[3], [0, 2], [6], [4], [1], [5, 7]] = [3, 2, 0, 6, 4, 1, 7, 5] := rfl
  have step4 : afterEvent [[3], [0], [2, 6], [4], [1], [5, 7]] = [3, 0, 6, 2, 4, 1, 7, 5] := rfl
  have step5 : afterEvent [[3], [0], [2], [6], [4], [1, 5, 7]] = [3, 0, 2, 6, 4, 7, 5, 1] := rfl
  have step6 : afterEvent [[3], [0, 2, 6], [4], [1, 5, 7]] = [3, 6, 2, 0, 4, 7, 5, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked200, checked201, checked202, checked203, checked204, checked205, checked206, out207, List.append_assoc]

def out210 : List Schedule := [] ++ (out207.map ([[3], [0], [2], [1, 4, 6], [5], [7]] :: ·) ++
  out208.map ([[3], [0, 2], [1], [4], [6], [5, 7]] :: ·) ++
  out209.map ([[3], [0, 2], [1, 4, 6], [5, 7]] :: ·) ++ [])

theorem checked210 : fastSearch 4 12 [3, 0, 2, 1, 4, 6, 5, 7] = out210 := by
  rewrite [fastSearch_step, next210]
  have terminal : [3, 0, 2, 1, 4, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [0], [2], [1, 4, 6], [5], [7]] = [3, 0, 2, 6, 4, 1, 5, 7] := rfl
  have step1 : afterEvent [[3], [0, 2], [1], [4], [6], [5, 7]] = [3, 2, 0, 1, 4, 6, 7, 5] := rfl
  have step2 : afterEvent [[3], [0, 2], [1, 4, 6], [5, 7]] = [3, 2, 0, 6, 4, 1, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked207, checked208, checked209, out210, List.append_assoc]

def out214 : List Schedule := [] ++ (out195.map ([[3], [0], [2], [1, 4, 5], [7], [6]] :: ·) ++
  out212.map ([[3], [0, 2], [1], [4], [5, 7], [6]] :: ·) ++
  out213.map ([[3], [0, 2], [1, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked214 : fastSearch 4 12 [3, 0, 2, 1, 4, 5, 7, 6] = out214 := by
  rewrite [fastSearch_step, next214]
  have terminal : [3, 0, 2, 1, 4, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [0], [2], [1, 4, 5], [7], [6]] = [3, 0, 2, 5, 4, 1, 7, 6] := rfl
  have step1 : afterEvent [[3], [0, 2], [1], [4], [5, 7], [6]] = [3, 2, 0, 1, 4, 7, 5, 6] := rfl
  have step2 : afterEvent [[3], [0, 2], [1, 4, 5, 7], [6]] = [3, 2, 0, 7, 5, 4, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked195, checked212, checked213, out214, List.append_assoc]

def out221 : List Schedule := [] ++ (out199.map ([[0], [3], [2], [1, 4, 5], [6], [7]] :: ·) ++
  out210.map ([[0, 3], [2], [1], [4], [5, 6], [7]] :: ·) ++
  out211.map ([[0, 3], [2], [1, 4, 5, 6], [7]] :: ·) ++
  out214.map ([[0, 3], [2], [1], [4], [5], [6, 7]] :: ·) ++
  out215.map ([[0, 3], [2], [1, 4, 5], [6, 7]] :: ·) ++
  out216.map ([[0], [3], [2], [1], [4], [5, 6, 7]] :: ·) ++
  out217.map ([[0], [3], [2], [1, 4], [5, 6, 7]] :: ·) ++
  out218.map ([[0, 3], [2], [1], [4, 5, 6, 7]] :: ·) ++
  out219.map ([[0], [3], [2], [1, 4, 5, 6, 7]] :: ·) ++
  out220.map ([[0, 3], [2], [1, 4, 5, 6, 7]] :: ·) ++ [])

theorem checked221 : fastSearch 4 13 [0, 3, 2, 1, 4, 5, 6, 7] = out221 := by
  rewrite [fastSearch_step, next221]
  have terminal : [0, 3, 2, 1, 4, 5, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [3], [2], [1, 4, 5], [6], [7]] = [0, 3, 2, 5, 4, 1, 6, 7] := rfl
  have step1 : afterEvent [[0, 3], [2], [1], [4], [5, 6], [7]] = [3, 0, 2, 1, 4, 6, 5, 7] := rfl
  have step2 : afterEvent [[0, 3], [2], [1, 4, 5, 6], [7]] = [3, 0, 2, 6, 5, 4, 1, 7] := rfl
  have step3 : afterEvent [[0, 3], [2], [1], [4], [5], [6, 7]] = [3, 0, 2, 1, 4, 5, 7, 6] := rfl
  have step4 : afterEvent [[0, 3], [2], [1, 4, 5], [6, 7]] = [3, 0, 2, 5, 4, 1, 7, 6] := rfl
  have step5 : afterEvent [[0], [3], [2], [1], [4], [5, 6, 7]] = [0, 3, 2, 1, 4, 7, 6, 5] := rfl
  have step6 : afterEvent [[0], [3], [2], [1, 4], [5, 6, 7]] = [0, 3, 2, 4, 1, 7, 6, 5] := rfl
  have step7 : afterEvent [[0, 3], [2], [1], [4, 5, 6, 7]] = [3, 0, 2, 1, 7, 6, 5, 4] := rfl
  have step8 : afterEvent [[0], [3], [2], [1, 4, 5, 6, 7]] = [0, 3, 2, 7, 6, 5, 4, 1] := rfl
  have step9 : afterEvent [[0, 3], [2], [1, 4, 5, 6, 7]] = [3, 0, 2, 7, 6, 5, 4, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked199, checked210, checked211, checked214, checked215, checked216, checked217, checked218, checked219, checked220, out221, List.append_assoc]

def out227 : List Schedule := [] ++ (out222.map ([[2], [1], [0], [4], [3, 5, 6], [7]] :: ·) ++
  out223.map ([[2], [1], [0, 4], [3, 5, 6], [7]] :: ·) ++
  out224.map ([[2], [1], [0], [4], [3, 5], [6, 7]] :: ·) ++
  out25.map ([[2], [1], [0], [4], [3], [5, 6, 7]] :: ·) ++
  out225.map ([[2], [1], [0, 4], [3], [5, 6, 7]] :: ·) ++
  out226.map ([[2], [1], [0, 4], [3, 5, 6, 7]] :: ·) ++ [])

theorem checked227 : fastSearch 4 13 [2, 1, 0, 4, 3, 5, 6, 7] = out227 := by
  rewrite [fastSearch_step, next227]
  have terminal : [2, 1, 0, 4, 3, 5, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0], [4], [3, 5, 6], [7]] = [2, 1, 0, 4, 6, 5, 3, 7] := rfl
  have step1 : afterEvent [[2], [1], [0, 4], [3, 5, 6], [7]] = [2, 1, 4, 0, 6, 5, 3, 7] := rfl
  have step2 : afterEvent [[2], [1], [0], [4], [3, 5], [6, 7]] = [2, 1, 0, 4, 5, 3, 7, 6] := rfl
  have step3 : afterEvent [[2], [1], [0], [4], [3], [5, 6, 7]] = [2, 1, 0, 4, 3, 7, 6, 5] := rfl
  have step4 : afterEvent [[2], [1], [0, 4], [3], [5, 6, 7]] = [2, 1, 4, 0, 3, 7, 6, 5] := rfl
  have step5 : afterEvent [[2], [1], [0, 4], [3, 5, 6, 7]] = [2, 1, 4, 0, 7, 6, 5, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5]
  simp only [checked222, checked223, checked224, checked25, checked225, checked226, out227, List.append_assoc]

def out234 : List Schedule := [] ++ (out229.map ([[2], [1], [0, 3, 5], [4], [6], [7]] :: ·) ++
  out230.map ([[2], [1], [0, 3, 5], [4, 6], [7]] :: ·) ++
  out231.map ([[2], [1], [0, 3], [5], [4], [6, 7]] :: ·) ++
  out232.map ([[2], [1], [0], [3, 5], [4], [6, 7]] :: ·) ++
  out233.map ([[2], [1], [0, 3, 5], [4, 6, 7]] :: ·) ++ [])

theorem checked234 : fastSearch 4 13 [2, 1, 0, 3, 5, 4, 6, 7] = out234 := by
  rewrite [fastSearch_step, next234]
  have terminal : [2, 1, 0, 3, 5, 4, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0, 3, 5], [4], [6], [7]] = [2, 1, 5, 3, 0, 4, 6, 7] := rfl
  have step1 : afterEvent [[2], [1], [0, 3, 5], [4, 6], [7]] = [2, 1, 5, 3, 0, 6, 4, 7] := rfl
  have step2 : afterEvent [[2], [1], [0, 3], [5], [4], [6, 7]] = [2, 1, 3, 0, 5, 4, 7, 6] := rfl
  have step3 : afterEvent [[2], [1], [0], [3, 5], [4], [6, 7]] = [2, 1, 0, 5, 3, 4, 7, 6] := rfl
  have step4 : afterEvent [[2], [1], [0, 3, 5], [4, 6, 7]] = [2, 1, 5, 3, 0, 7, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4]
  simp only [checked229, checked230, checked231, checked232, checked233, out234, List.append_assoc]

def out246 : List Schedule := [] ++ (out235.map ([[3], [0, 2, 5], [1], [4], [6], [7]] :: ·) ++
  out236.map ([[3], [0, 2, 5], [1, 4], [6], [7]] :: ·) ++
  out237.map ([[3], [0, 2, 5], [1], [4, 6], [7]] :: ·) ++
  out238.map ([[3], [0], [2], [5], [1, 4, 6], [7]] :: ·) ++
  out239.map ([[3], [0, 2, 5], [1, 4, 6], [7]] :: ·) ++
  out240.map ([[3], [0, 2], [5], [1], [4], [6, 7]] :: ·) ++
  out241.map ([[3], [0], [2, 5], [1], [4], [6, 7]] :: ·) ++
  out242.map ([[3], [0, 2, 5], [1], [4, 6, 7]] :: ·) ++
  out243.map ([[3], [0, 2], [5], [1, 4, 6, 7]] :: ·) ++
  out244.map ([[3], [0], [2, 5], [1, 4, 6, 7]] :: ·) ++
  out245.map ([[3], [0, 2, 5], [1, 4, 6, 7]] :: ·) ++ [])

theorem checked246 : fastSearch 4 12 [3, 0, 2, 5, 1, 4, 6, 7] = out246 := by
  rewrite [fastSearch_step, next246]
  have terminal : [3, 0, 2, 5, 1, 4, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [0, 2, 5], [1], [4], [6], [7]] = [3, 5, 2, 0, 1, 4, 6, 7] := rfl
  have step1 : afterEvent [[3], [0, 2, 5], [1, 4], [6], [7]] = [3, 5, 2, 0, 4, 1, 6, 7] := rfl
  have step2 : afterEvent [[3], [0, 2, 5], [1], [4, 6], [7]] = [3, 5, 2, 0, 1, 6, 4, 7] := rfl
  have step3 : afterEvent [[3], [0], [2], [5], [1, 4, 6], [7]] = [3, 0, 2, 5, 6, 4, 1, 7] := rfl
  have step4 : afterEvent [[3], [0, 2, 5], [1, 4, 6], [7]] = [3, 5, 2, 0, 6, 4, 1, 7] := rfl
  have step5 : afterEvent [[3], [0, 2], [5], [1], [4], [6, 7]] = [3, 2, 0, 5, 1, 4, 7, 6] := rfl
  have step6 : afterEvent [[3], [0], [2, 5], [1], [4], [6, 7]] = [3, 0, 5, 2, 1, 4, 7, 6] := rfl
  have step7 : afterEvent [[3], [0, 2, 5], [1], [4, 6, 7]] = [3, 5, 2, 0, 1, 7, 6, 4] := rfl
  have step8 : afterEvent [[3], [0, 2], [5], [1, 4, 6, 7]] = [3, 2, 0, 5, 7, 6, 4, 1] := rfl
  have step9 : afterEvent [[3], [0], [2, 5], [1, 4, 6, 7]] = [3, 0, 5, 2, 7, 6, 4, 1] := rfl
  have step10 : afterEvent [[3], [0, 2, 5], [1, 4, 6, 7]] = [3, 5, 2, 0, 7, 6, 4, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked235, checked236, checked237, checked238, checked239, checked240, checked241, checked242, checked243, checked244, checked245, out246, List.append_assoc]

def out255 : List Schedule := [] ++ (out248.map ([[0, 3], [2, 5], [7], [4], [1], [6]] :: ·) ++
  out249.map ([[0, 3], [2], [5, 7], [4], [1], [6]] :: ·) ++
  out250.map ([[0], [3], [2, 5, 7], [4], [1], [6]] :: ·) ++
  out251.map ([[0, 3], [2], [5], [7], [4], [1, 6]] :: ·) ++
  out252.map ([[0], [3], [2, 5], [7], [4], [1, 6]] :: ·) ++
  out253.map ([[0], [3], [2], [5, 7], [4], [1, 6]] :: ·) ++
  out254.map ([[0, 3], [2, 5, 7], [4], [1, 6]] :: ·) ++ [])

theorem checked255 : fastSearch 4 11 [0, 3, 2, 5, 7, 4, 1, 6] = out255 := by
  rewrite [fastSearch_step, next255]
  have terminal : [0, 3, 2, 5, 7, 4, 1, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [2, 5], [7], [4], [1], [6]] = [3, 0, 5, 2, 7, 4, 1, 6] := rfl
  have step1 : afterEvent [[0, 3], [2], [5, 7], [4], [1], [6]] = [3, 0, 2, 7, 5, 4, 1, 6] := rfl
  have step2 : afterEvent [[0], [3], [2, 5, 7], [4], [1], [6]] = [0, 3, 7, 5, 2, 4, 1, 6] := rfl
  have step3 : afterEvent [[0, 3], [2], [5], [7], [4], [1, 6]] = [3, 0, 2, 5, 7, 4, 6, 1] := rfl
  have step4 : afterEvent [[0], [3], [2, 5], [7], [4], [1, 6]] = [0, 3, 5, 2, 7, 4, 6, 1] := rfl
  have step5 : afterEvent [[0], [3], [2], [5, 7], [4], [1, 6]] = [0, 3, 2, 7, 5, 4, 6, 1] := rfl
  have step6 : afterEvent [[0, 3], [2, 5, 7], [4], [1, 6]] = [3, 0, 7, 5, 2, 4, 6, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked248, checked249, checked250, checked251, checked252, checked253, checked254, out255, List.append_assoc]

def out257 : List Schedule := [] ++ (out241.map ([[0, 3], [2, 5], [1], [4], [7], [6]] :: ·) ++
  out255.map ([[0], [3], [2], [5], [1, 4, 7], [6]] :: ·) ++
  out256.map ([[0, 3], [2, 5], [1, 4, 7], [6]] :: ·) ++ [])

theorem checked257 : fastSearch 4 12 [0, 3, 2, 5, 1, 4, 7, 6] = out257 := by
  rewrite [fastSearch_step, next257]
  have terminal : [0, 3, 2, 5, 1, 4, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [2, 5], [1], [4], [7], [6]] = [3, 0, 5, 2, 1, 4, 7, 6] := rfl
  have step1 : afterEvent [[0], [3], [2], [5], [1, 4, 7], [6]] = [0, 3, 2, 5, 7, 4, 1, 6] := rfl
  have step2 : afterEvent [[0, 3], [2, 5], [1, 4, 7], [6]] = [3, 0, 5, 2, 7, 4, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked241, checked255, checked256, out257, List.append_assoc]

def out260 : List Schedule := [] ++ (out242.map ([[3], [0, 2, 5], [1], [7], [6], [4]] :: ·) ++
  out258.map ([[3], [0, 2], [5], [1, 7], [6], [4]] :: ·) ++
  out259.map ([[3], [0], [2, 5], [1, 7], [6], [4]] :: ·) ++ [])

theorem checked260 : fastSearch 4 12 [3, 0, 2, 5, 1, 7, 6, 4] = out260 := by
  rewrite [fastSearch_step, next260]
  have terminal : [3, 0, 2, 5, 1, 7, 6, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [0, 2, 5], [1], [7], [6], [4]] = [3, 5, 2, 0, 1, 7, 6, 4] := rfl
  have step1 : afterEvent [[3], [0, 2], [5], [1, 7], [6], [4]] = [3, 2, 0, 5, 7, 1, 6, 4] := rfl
  have step2 : afterEvent [[3], [0], [2, 5], [1, 7], [6], [4]] = [3, 0, 5, 2, 7, 1, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked242, checked258, checked259, out260, List.append_assoc]

def out261 : List Schedule := [] ++ (out246.map ([[0, 3], [2], [1, 5], [4], [6], [7]] :: ·) ++
  out247.map ([[0, 3], [2], [1], [5], [4], [6, 7]] :: ·) ++
  out257.map ([[0], [3], [2], [1, 5], [4], [6, 7]] :: ·) ++
  out260.map ([[0, 3], [2], [1, 5], [4, 6, 7]] :: ·) ++ [])

theorem checked261 : fastSearch 4 13 [0, 3, 2, 1, 5, 4, 6, 7] = out261 := by
  rewrite [fastSearch_step, next261]
  have terminal : [0, 3, 2, 1, 5, 4, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [2], [1, 5], [4], [6], [7]] = [3, 0, 2, 5, 1, 4, 6, 7] := rfl
  have step1 : afterEvent [[0, 3], [2], [1], [5], [4], [6, 7]] = [3, 0, 2, 1, 5, 4, 7, 6] := rfl
  have step2 : afterEvent [[0], [3], [2], [1, 5], [4], [6, 7]] = [0, 3, 2, 5, 1, 4, 7, 6] := rfl
  have step3 : afterEvent [[0, 3], [2], [1, 5], [4, 6, 7]] = [3, 0, 2, 5, 1, 7, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked246, checked247, checked257, checked260, out261, List.append_assoc]

def out273 : List Schedule := [] ++ (out263.map ([[1, 5], [0, 2], [4], [6], [3], [7]] :: ·) ++
  out264.map ([[1], [5], [0], [2, 4, 6], [3], [7]] :: ·) ++
  out265.map ([[1, 5], [0, 2, 4, 6], [3], [7]] :: ·) ++
  out266.map ([[1, 5], [0], [2], [4], [6], [3, 7]] :: ·) ++
  out267.map ([[1], [5], [0, 2], [4], [6], [3, 7]] :: ·) ++
  out268.map ([[1, 5], [0, 2, 4], [6], [3, 7]] :: ·) ++
  out269.map ([[1, 5], [0, 2], [4, 6], [3, 7]] :: ·) ++
  out270.map ([[1, 5], [0], [2, 4, 6], [3, 7]] :: ·) ++
  out271.map ([[1], [5], [0, 2, 4, 6], [3, 7]] :: ·) ++
  out272.map ([[1, 5], [0, 2, 4, 6], [3, 7]] :: ·) ++ [])

theorem checked273 : fastSearch 4 11 [1, 5, 0, 2, 4, 6, 3, 7] = out273 := by
  rewrite [fastSearch_step, next273]
  have terminal : [1, 5, 0, 2, 4, 6, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 5], [0, 2], [4], [6], [3], [7]] = [5, 1, 2, 0, 4, 6, 3, 7] := rfl
  have step1 : afterEvent [[1], [5], [0], [2, 4, 6], [3], [7]] = [1, 5, 0, 6, 4, 2, 3, 7] := rfl
  have step2 : afterEvent [[1, 5], [0, 2, 4, 6], [3], [7]] = [5, 1, 6, 4, 2, 0, 3, 7] := rfl
  have step3 : afterEvent [[1, 5], [0], [2], [4], [6], [3, 7]] = [5, 1, 0, 2, 4, 6, 7, 3] := rfl
  have step4 : afterEvent [[1], [5], [0, 2], [4], [6], [3, 7]] = [1, 5, 2, 0, 4, 6, 7, 3] := rfl
  have step5 : afterEvent [[1, 5], [0, 2, 4], [6], [3, 7]] = [5, 1, 4, 2, 0, 6, 7, 3] := rfl
  have step6 : afterEvent [[1, 5], [0, 2], [4, 6], [3, 7]] = [5, 1, 2, 0, 6, 4, 7, 3] := rfl
  have step7 : afterEvent [[1, 5], [0], [2, 4, 6], [3, 7]] = [5, 1, 0, 6, 4, 2, 7, 3] := rfl
  have step8 : afterEvent [[1], [5], [0, 2, 4, 6], [3, 7]] = [1, 5, 6, 4, 2, 0, 7, 3] := rfl
  have step9 : afterEvent [[1, 5], [0, 2, 4, 6], [3, 7]] = [5, 1, 6, 4, 2, 0, 7, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked263, checked264, checked265, checked266, checked267, checked268, checked269, checked270, checked271, checked272, out273, List.append_assoc]

def out278 : List Schedule := [] ++ (out274.map ([[1, 5], [0, 2], [4], [3], [7], [6]] :: ·) ++
  out275.map ([[1, 5], [0], [2], [4], [3, 7], [6]] :: ·) ++
  out276.map ([[1], [5], [0, 2], [4], [3, 7], [6]] :: ·) ++
  out277.map ([[1, 5], [0, 2, 4], [3, 7], [6]] :: ·) ++ [])

theorem checked278 : fastSearch 4 11 [1, 5, 0, 2, 4, 3, 7, 6] = out278 := by
  rewrite [fastSearch_step, next278]
  have terminal : [1, 5, 0, 2, 4, 3, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 5], [0, 2], [4], [3], [7], [6]] = [5, 1, 2, 0, 4, 3, 7, 6] := rfl
  have step1 : afterEvent [[1, 5], [0], [2], [4], [3, 7], [6]] = [5, 1, 0, 2, 4, 7, 3, 6] := rfl
  have step2 : afterEvent [[1], [5], [0, 2], [4], [3, 7], [6]] = [1, 5, 2, 0, 4, 7, 3, 6] := rfl
  have step3 : afterEvent [[1, 5], [0, 2, 4], [3, 7], [6]] = [5, 1, 4, 2, 0, 7, 3, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked274, checked275, checked276, checked277, out278, List.append_assoc]

def out281 : List Schedule := [] ++ (out273.map ([[1], [0, 5], [2], [4], [3, 6], [7]] :: ·) ++
  out278.map ([[1], [0, 5], [2], [4], [3], [6, 7]] :: ·) ++
  out279.map ([[1], [0], [5], [2], [4], [3, 6, 7]] :: ·) ++
  out280.map ([[1], [0], [5], [2, 4], [3, 6, 7]] :: ·) ++ [])

theorem checked281 : fastSearch 4 12 [1, 0, 5, 2, 4, 3, 6, 7] = out281 := by
  rewrite [fastSearch_step, next281]
  have terminal : [1, 0, 5, 2, 4, 3, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 5], [2], [4], [3, 6], [7]] = [1, 5, 0, 2, 4, 6, 3, 7] := rfl
  have step1 : afterEvent [[1], [0, 5], [2], [4], [3], [6, 7]] = [1, 5, 0, 2, 4, 3, 7, 6] := rfl
  have step2 : afterEvent [[1], [0], [5], [2], [4], [3, 6, 7]] = [1, 0, 5, 2, 4, 7, 6, 3] := rfl
  have step3 : afterEvent [[1], [0], [5], [2, 4], [3, 6, 7]] = [1, 0, 5, 4, 2, 7, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked273, checked278, checked279, checked280, out281, List.append_assoc]

def out285 : List Schedule := [] ++ (out282.map ([[5], [0], [2], [1, 4, 6], [3], [7]] :: ·) ++
  out283.map ([[5], [0, 2], [1], [4], [6], [3, 7]] :: ·) ++
  out284.map ([[5], [0, 2], [1, 4, 6], [3, 7]] :: ·) ++ [])

theorem checked285 : fastSearch 4 11 [5, 0, 2, 1, 4, 6, 3, 7] = out285 := by
  rewrite [fastSearch_step, next285]
  have terminal : [5, 0, 2, 1, 4, 6, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[5], [0], [2], [1, 4, 6], [3], [7]] = [5, 0, 2, 6, 4, 1, 3, 7] := rfl
  have step1 : afterEvent [[5], [0, 2], [1], [4], [6], [3, 7]] = [5, 2, 0, 1, 4, 6, 7, 3] := rfl
  have step2 : afterEvent [[5], [0, 2], [1, 4, 6], [3, 7]] = [5, 2, 0, 6, 4, 1, 7, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked282, checked283, checked284, out285, List.append_assoc]

def out289 : List Schedule := [] ++ (out285.map ([[0, 5], [2], [1], [4], [3, 6], [7]] :: ·) ++
  out286.map ([[0, 5], [2], [1], [4], [3], [6, 7]] :: ·) ++
  out287.map ([[0], [5], [2], [1], [4], [3, 6, 7]] :: ·) ++
  out288.map ([[0], [5], [2], [1, 4], [3, 6, 7]] :: ·) ++ [])

theorem checked289 : fastSearch 4 12 [0, 5, 2, 1, 4, 3, 6, 7] = out289 := by
  rewrite [fastSearch_step, next289]
  have terminal : [0, 5, 2, 1, 4, 3, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 5], [2], [1], [4], [3, 6], [7]] = [5, 0, 2, 1, 4, 6, 3, 7] := rfl
  have step1 : afterEvent [[0, 5], [2], [1], [4], [3], [6, 7]] = [5, 0, 2, 1, 4, 3, 7, 6] := rfl
  have step2 : afterEvent [[0], [5], [2], [1], [4], [3, 6, 7]] = [0, 5, 2, 1, 4, 7, 6, 3] := rfl
  have step3 : afterEvent [[0], [5], [2], [1, 4], [3, 6, 7]] = [0, 5, 2, 4, 1, 7, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked285, checked286, checked287, checked288, out289, List.append_assoc]

def out293 : List Schedule := [] ++ (out290.map ([[1], [5], [2], [0, 4, 6], [3], [7]] :: ·) ++
  out291.map ([[1, 5], [2], [0], [4], [6], [3, 7]] :: ·) ++
  out292.map ([[1, 5], [2], [0, 4, 6], [3, 7]] :: ·) ++ [])

theorem checked293 : fastSearch 4 11 [1, 5, 2, 0, 4, 6, 3, 7] = out293 := by
  rewrite [fastSearch_step, next293]
  have terminal : [1, 5, 2, 0, 4, 6, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [5], [2], [0, 4, 6], [3], [7]] = [1, 5, 2, 6, 4, 0, 3, 7] := rfl
  have step1 : afterEvent [[1, 5], [2], [0], [4], [6], [3, 7]] = [5, 1, 2, 0, 4, 6, 7, 3] := rfl
  have step2 : afterEvent [[1, 5], [2], [0, 4, 6], [3, 7]] = [5, 1, 2, 6, 4, 0, 7, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked290, checked291, checked292, out293, List.append_assoc]

def out299 : List Schedule := [] ++ (out295.map ([[1, 2], [0, 5], [4], [6], [7], [3]] :: ·) ++
  out296.map ([[1, 2], [0], [5], [4], [6, 7], [3]] :: ·) ++
  out297.map ([[1], [2], [0, 5], [4], [6, 7], [3]] :: ·) ++
  out298.map ([[1, 2], [0, 5], [4, 6, 7], [3]] :: ·) ++ [])

theorem checked299 : fastSearch 4 11 [1, 2, 0, 5, 4, 6, 7, 3] = out299 := by
  rewrite [fastSearch_step, next299]
  have terminal : [1, 2, 0, 5, 4, 6, 7, 3] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2], [0, 5], [4], [6], [7], [3]] = [2, 1, 5, 0, 4, 6, 7, 3] := rfl
  have step1 : afterEvent [[1, 2], [0], [5], [4], [6, 7], [3]] = [2, 1, 0, 5, 4, 7, 6, 3] := rfl
  have step2 : afterEvent [[1], [2], [0, 5], [4], [6, 7], [3]] = [1, 2, 5, 0, 4, 7, 6, 3] := rfl
  have step3 : afterEvent [[1, 2], [0, 5], [4, 6, 7], [3]] = [2, 1, 5, 0, 7, 6, 4, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked295, checked296, checked297, checked298, out299, List.append_assoc]

def out303 : List Schedule := [] ++ (out300.map ([[1], [0], [5], [2, 4, 6], [7], [3]] :: ·) ++
  out301.map ([[1], [0, 5], [2], [4], [6, 7], [3]] :: ·) ++
  out302.map ([[1], [0, 5], [2, 4, 6, 7], [3]] :: ·) ++ [])

theorem checked303 : fastSearch 4 11 [1, 0, 5, 2, 4, 6, 7, 3] = out303 := by
  rewrite [fastSearch_step, next303]
  have terminal : [1, 0, 5, 2, 4, 6, 7, 3] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0], [5], [2, 4, 6], [7], [3]] = [1, 0, 5, 6, 4, 2, 7, 3] := rfl
  have step1 : afterEvent [[1], [0, 5], [2], [4], [6, 7], [3]] = [1, 5, 0, 2, 4, 7, 6, 3] := rfl
  have step2 : afterEvent [[1], [0, 5], [2, 4, 6, 7], [3]] = [1, 5, 0, 7, 6, 4, 2, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked300, checked301, checked302, out303, List.append_assoc]

def out304 : List Schedule := [] ++ (out293.map ([[1], [0, 2, 5], [4], [6], [3], [7]] :: ·) ++
  out294.map ([[1], [0, 2, 5], [4, 6], [3], [7]] :: ·) ++
  out299.map ([[1], [0, 2], [5], [4], [6], [3, 7]] :: ·) ++
  out303.map ([[1], [0], [2, 5], [4], [6], [3, 7]] :: ·) ++ [])

theorem checked304 : fastSearch 4 12 [1, 0, 2, 5, 4, 6, 3, 7] = out304 := by
  rewrite [fastSearch_step, next304]
  have terminal : [1, 0, 2, 5, 4, 6, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 5], [4], [6], [3], [7]] = [1, 5, 2, 0, 4, 6, 3, 7] := rfl
  have step1 : afterEvent [[1], [0, 2, 5], [4, 6], [3], [7]] = [1, 5, 2, 0, 6, 4, 3, 7] := rfl
  have step2 : afterEvent [[1], [0, 2], [5], [4], [6], [3, 7]] = [1, 2, 0, 5, 4, 6, 7, 3] := rfl
  have step3 : afterEvent [[1], [0], [2, 5], [4], [6], [3, 7]] = [1, 0, 5, 2, 4, 6, 7, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked293, checked294, checked299, checked303, out304, List.append_assoc]

def out312 : List Schedule := [] ++ (out305.map ([[2], [0, 5, 6], [4], [1], [3], [7]] :: ·) ++
  out306.map ([[2], [0, 5], [6], [4], [1, 3], [7]] :: ·) ++
  out307.map ([[2], [0], [5, 6], [4], [1, 3], [7]] :: ·) ++
  out308.map ([[2], [0, 5], [6], [4], [1], [3, 7]] :: ·) ++
  out309.map ([[2], [0], [5, 6], [4], [1], [3, 7]] :: ·) ++
  out310.map ([[2], [0], [5], [6], [4], [1, 3, 7]] :: ·) ++
  out311.map ([[2], [0, 5, 6], [4], [1, 3, 7]] :: ·) ++ [])

theorem checked312 : fastSearch 4 10 [2, 0, 5, 6, 4, 1, 3, 7] = out312 := by
  rewrite [fastSearch_step, next312]
  have terminal : [2, 0, 5, 6, 4, 1, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 5, 6], [4], [1], [3], [7]] = [2, 6, 5, 0, 4, 1, 3, 7] := rfl
  have step1 : afterEvent [[2], [0, 5], [6], [4], [1, 3], [7]] = [2, 5, 0, 6, 4, 3, 1, 7] := rfl
  have step2 : afterEvent [[2], [0], [5, 6], [4], [1, 3], [7]] = [2, 0, 6, 5, 4, 3, 1, 7] := rfl
  have step3 : afterEvent [[2], [0, 5], [6], [4], [1], [3, 7]] = [2, 5, 0, 6, 4, 1, 7, 3] := rfl
  have step4 : afterEvent [[2], [0], [5, 6], [4], [1], [3, 7]] = [2, 0, 6, 5, 4, 1, 7, 3] := rfl
  have step5 : afterEvent [[2], [0], [5], [6], [4], [1, 3, 7]] = [2, 0, 5, 6, 4, 7, 3, 1] := rfl
  have step6 : afterEvent [[2], [0, 5, 6], [4], [1, 3, 7]] = [2, 6, 5, 0, 4, 7, 3, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked305, checked306, checked307, checked308, checked309, checked310, checked311, out312, List.append_assoc]

def out322 : List Schedule := [] ++ (out313.map ([[2, 5], [0, 1], [4], [6], [7], [3]] :: ·) ++
  out308.map ([[2], [5], [0], [1, 4, 6], [7], [3]] :: ·) ++
  out314.map ([[2, 5], [0, 1, 4, 6], [7], [3]] :: ·) ++
  out315.map ([[2, 5], [0], [1], [4], [6, 7], [3]] :: ·) ++
  out316.map ([[2], [5], [0, 1], [4], [6, 7], [3]] :: ·) ++
  out317.map ([[2, 5], [0, 1, 4], [6, 7], [3]] :: ·) ++
  out318.map ([[2, 5], [0, 1], [4, 6, 7], [3]] :: ·) ++
  out319.map ([[2, 5], [0], [1, 4, 6, 7], [3]] :: ·) ++
  out320.map ([[2], [5], [0, 1, 4, 6, 7], [3]] :: ·) ++
  out321.map ([[2, 5], [0, 1, 4, 6, 7], [3]] :: ·) ++ [])

theorem checked322 : fastSearch 4 10 [2, 5, 0, 1, 4, 6, 7, 3] = out322 := by
  rewrite [fastSearch_step, next322]
  have terminal : [2, 5, 0, 1, 4, 6, 7, 3] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2, 5], [0, 1], [4], [6], [7], [3]] = [5, 2, 1, 0, 4, 6, 7, 3] := rfl
  have step1 : afterEvent [[2], [5], [0], [1, 4, 6], [7], [3]] = [2, 5, 0, 6, 4, 1, 7, 3] := rfl
  have step2 : afterEvent [[2, 5], [0, 1, 4, 6], [7], [3]] = [5, 2, 6, 4, 1, 0, 7, 3] := rfl
  have step3 : afterEvent [[2, 5], [0], [1], [4], [6, 7], [3]] = [5, 2, 0, 1, 4, 7, 6, 3] := rfl
  have step4 : afterEvent [[2], [5], [0, 1], [4], [6, 7], [3]] = [2, 5, 1, 0, 4, 7, 6, 3] := rfl
  have step5 : afterEvent [[2, 5], [0, 1, 4], [6, 7], [3]] = [5, 2, 4, 1, 0, 7, 6, 3] := rfl
  have step6 : afterEvent [[2, 5], [0, 1], [4, 6, 7], [3]] = [5, 2, 1, 0, 7, 6, 4, 3] := rfl
  have step7 : afterEvent [[2, 5], [0], [1, 4, 6, 7], [3]] = [5, 2, 0, 7, 6, 4, 1, 3] := rfl
  have step8 : afterEvent [[2], [5], [0, 1, 4, 6, 7], [3]] = [2, 5, 7, 6, 4, 1, 0, 3] := rfl
  have step9 : afterEvent [[2, 5], [0, 1, 4, 6, 7], [3]] = [5, 2, 7, 6, 4, 1, 0, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked313, checked308, checked314, checked315, checked316, checked317, checked318, checked319, checked320, checked321, out322, List.append_assoc]

def out324 : List Schedule := [] ++ (out312.map ([[2], [0], [5], [1, 4, 6], [3], [7]] :: ·) ++
  out322.map ([[2], [0, 5], [1], [4], [6], [3, 7]] :: ·) ++
  out323.map ([[2], [0, 5], [1, 4, 6], [3, 7]] :: ·) ++ [])

theorem checked324 : fastSearch 4 11 [2, 0, 5, 1, 4, 6, 3, 7] = out324 := by
  rewrite [fastSearch_step, next324]
  have terminal : [2, 0, 5, 1, 4, 6, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0], [5], [1, 4, 6], [3], [7]] = [2, 0, 5, 6, 4, 1, 3, 7] := rfl
  have step1 : afterEvent [[2], [0, 5], [1], [4], [6], [3, 7]] = [2, 5, 0, 1, 4, 6, 7, 3] := rfl
  have step2 : afterEvent [[2], [0, 5], [1, 4, 6], [3, 7]] = [2, 5, 0, 6, 4, 1, 7, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked312, checked322, checked323, out324, List.append_assoc]

def out335 : List Schedule := [] ++ (out283.map ([[0, 2, 5], [1], [4], [6], [7], [3]] :: ·) ++
  out326.map ([[0, 2, 5], [1, 4], [6], [7], [3]] :: ·) ++
  out327.map ([[0, 2, 5], [1], [4, 6], [7], [3]] :: ·) ++
  out328.map ([[0], [2], [5], [1, 4, 6], [7], [3]] :: ·) ++
  out284.map ([[0, 2, 5], [1, 4, 6], [7], [3]] :: ·) ++
  out329.map ([[0, 2], [5], [1], [4], [6, 7], [3]] :: ·) ++
  out330.map ([[0], [2, 5], [1], [4], [6, 7], [3]] :: ·) ++
  out331.map ([[0, 2, 5], [1], [4, 6, 7], [3]] :: ·) ++
  out332.map ([[0, 2], [5], [1, 4, 6, 7], [3]] :: ·) ++
  out333.map ([[0], [2, 5], [1, 4, 6, 7], [3]] :: ·) ++
  out334.map ([[0, 2, 5], [1, 4, 6, 7], [3]] :: ·) ++ [])

theorem checked335 : fastSearch 4 11 [0, 2, 5, 1, 4, 6, 7, 3] = out335 := by
  rewrite [fastSearch_step, next335]
  have terminal : [0, 2, 5, 1, 4, 6, 7, 3] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 5], [1], [4], [6], [7], [3]] = [5, 2, 0, 1, 4, 6, 7, 3] := rfl
  have step1 : afterEvent [[0, 2, 5], [1, 4], [6], [7], [3]] = [5, 2, 0, 4, 1, 6, 7, 3] := rfl
  have step2 : afterEvent [[0, 2, 5], [1], [4, 6], [7], [3]] = [5, 2, 0, 1, 6, 4, 7, 3] := rfl
  have step3 : afterEvent [[0], [2], [5], [1, 4, 6], [7], [3]] = [0, 2, 5, 6, 4, 1, 7, 3] := rfl
  have step4 : afterEvent [[0, 2, 5], [1, 4, 6], [7], [3]] = [5, 2, 0, 6, 4, 1, 7, 3] := rfl
  have step5 : afterEvent [[0, 2], [5], [1], [4], [6, 7], [3]] = [2, 0, 5, 1, 4, 7, 6, 3] := rfl
  have step6 : afterEvent [[0], [2, 5], [1], [4], [6, 7], [3]] = [0, 5, 2, 1, 4, 7, 6, 3] := rfl
  have step7 : afterEvent [[0, 2, 5], [1], [4, 6, 7], [3]] = [5, 2, 0, 1, 7, 6, 4, 3] := rfl
  have step8 : afterEvent [[0, 2], [5], [1, 4, 6, 7], [3]] = [2, 0, 5, 7, 6, 4, 1, 3] := rfl
  have step9 : afterEvent [[0], [2, 5], [1, 4, 6, 7], [3]] = [0, 5, 2, 7, 6, 4, 1, 3] := rfl
  have step10 : afterEvent [[0, 2, 5], [1, 4, 6, 7], [3]] = [5, 2, 0, 7, 6, 4, 1, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked283, checked326, checked327, checked328, checked284, checked329, checked330, checked331, checked332, checked333, checked334, out335, List.append_assoc]

def out337 : List Schedule := [] ++ (out324.map ([[0, 2], [1, 5], [4], [6], [3], [7]] :: ·) ++
  out325.map ([[0, 2], [1], [5], [4], [6], [3, 7]] :: ·) ++
  out335.map ([[0], [2], [1, 5], [4], [6], [3, 7]] :: ·) ++
  out336.map ([[0, 2], [1, 5], [4, 6], [3, 7]] :: ·) ++ [])

theorem checked337 : fastSearch 4 12 [0, 2, 1, 5, 4, 6, 3, 7] = out337 := by
  rewrite [fastSearch_step, next337]
  have terminal : [0, 2, 1, 5, 4, 6, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2], [1, 5], [4], [6], [3], [7]] = [2, 0, 5, 1, 4, 6, 3, 7] := rfl
  have step1 : afterEvent [[0, 2], [1], [5], [4], [6], [3, 7]] = [2, 0, 1, 5, 4, 6, 7, 3] := rfl
  have step2 : afterEvent [[0], [2], [1, 5], [4], [6], [3, 7]] = [0, 2, 5, 1, 4, 6, 7, 3] := rfl
  have step3 : afterEvent [[0, 2], [1, 5], [4, 6], [3, 7]] = [2, 0, 5, 1, 6, 4, 7, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked324, checked325, checked335, checked336, out337, List.append_assoc]

def out349 : List Schedule := [] ++ (out346.map ([[0, 5], [1, 6], [4], [2], [7], [3]] :: ·) ++
  out347.map ([[0, 5], [1], [6], [4], [2, 7], [3]] :: ·) ++
  out348.map ([[0], [5], [1, 6], [4], [2, 7], [3]] :: ·) ++ [])

theorem checked349 : fastSearch 4 10 [0, 5, 1, 6, 4, 2, 7, 3] = out349 := by
  rewrite [fastSearch_step, next349]
  have terminal : [0, 5, 1, 6, 4, 2, 7, 3] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 5], [1, 6], [4], [2], [7], [3]] = [5, 0, 6, 1, 4, 2, 7, 3] := rfl
  have step1 : afterEvent [[0, 5], [1], [6], [4], [2, 7], [3]] = [5, 0, 1, 6, 4, 7, 2, 3] := rfl
  have step2 : afterEvent [[0], [5], [1, 6], [4], [2, 7], [3]] = [0, 5, 6, 1, 4, 7, 2, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked346, checked347, checked348, out349, List.append_assoc]

def out356 : List Schedule := [] ++ (out341.map ([[0, 1, 5], [6], [4], [2], [3], [7]] :: ·) ++
  out342.map ([[0, 1], [5, 6], [4], [2], [3], [7]] :: ·) ++
  out343.map ([[0], [1, 5, 6], [4], [2], [3], [7]] :: ·) ++
  out51.map ([[0, 1], [5], [6], [4], [2, 3], [7]] :: ·) ++
  out344.map ([[0], [1, 5], [6], [4], [2, 3], [7]] :: ·) ++
  out345.map ([[0], [1], [5, 6], [4], [2, 3], [7]] :: ·) ++
  out300.map ([[0, 1], [5], [6], [4], [2], [3, 7]] :: ·) ++
  out349.map ([[0], [1, 5], [6], [4], [2], [3, 7]] :: ·) ++
  out350.map ([[0], [1], [5, 6], [4], [2], [3, 7]] :: ·) ++
  out351.map ([[0], [1], [5], [6], [4], [2, 3, 7]] :: ·) ++
  out352.map ([[0, 1, 5], [6], [4], [2, 3, 7]] :: ·) ++
  out353.map ([[0, 1], [5, 6], [4], [2, 3, 7]] :: ·) ++
  out354.map ([[0], [1, 5, 6], [4], [2, 3, 7]] :: ·) ++
  out355.map ([[0, 1, 5, 6], [4], [2, 3, 7]] :: ·) ++ [])

theorem checked356 : fastSearch 4 11 [0, 1, 5, 6, 4, 2, 3, 7] = out356 := by
  rewrite [fastSearch_step, next356]
  have terminal : [0, 1, 5, 6, 4, 2, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 5], [6], [4], [2], [3], [7]] = [5, 1, 0, 6, 4, 2, 3, 7] := rfl
  have step1 : afterEvent [[0, 1], [5, 6], [4], [2], [3], [7]] = [1, 0, 6, 5, 4, 2, 3, 7] := rfl
  have step2 : afterEvent [[0], [1, 5, 6], [4], [2], [3], [7]] = [0, 6, 5, 1, 4, 2, 3, 7] := rfl
  have step3 : afterEvent [[0, 1], [5], [6], [4], [2, 3], [7]] = [1, 0, 5, 6, 4, 3, 2, 7] := rfl
  have step4 : afterEvent [[0], [1, 5], [6], [4], [2, 3], [7]] = [0, 5, 1, 6, 4, 3, 2, 7] := rfl
  have step5 : afterEvent [[0], [1], [5, 6], [4], [2, 3], [7]] = [0, 1, 6, 5, 4, 3, 2, 7] := rfl
  have step6 : afterEvent [[0, 1], [5], [6], [4], [2], [3, 7]] = [1, 0, 5, 6, 4, 2, 7, 3] := rfl
  have step7 : afterEvent [[0], [1, 5], [6], [4], [2], [3, 7]] = [0, 5, 1, 6, 4, 2, 7, 3] := rfl
  have step8 : afterEvent [[0], [1], [5, 6], [4], [2], [3, 7]] = [0, 1, 6, 5, 4, 2, 7, 3] := rfl
  have step9 : afterEvent [[0], [1], [5], [6], [4], [2, 3, 7]] = [0, 1, 5, 6, 4, 7, 3, 2] := rfl
  have step10 : afterEvent [[0, 1, 5], [6], [4], [2, 3, 7]] = [5, 1, 0, 6, 4, 7, 3, 2] := rfl
  have step11 : afterEvent [[0, 1], [5, 6], [4], [2, 3, 7]] = [1, 0, 6, 5, 4, 7, 3, 2] := rfl
  have step12 : afterEvent [[0], [1, 5, 6], [4], [2, 3, 7]] = [0, 6, 5, 1, 4, 7, 3, 2] := rfl
  have step13 : afterEvent [[0, 1, 5, 6], [4], [2, 3, 7]] = [6, 5, 1, 0, 4, 7, 3, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]
  simp only [checked341, checked342, checked343, checked51, checked344, checked345, checked300, checked349, checked350, checked351, checked352, checked353, checked354, checked355, out356, List.append_assoc]

def out366 : List Schedule := [] ++ (out358.map ([[0, 5], [1, 2], [4], [6], [7], [3]] :: ·) ++
  out349.map ([[0], [5], [1], [2, 4, 6], [7], [3]] :: ·) ++
  out359.map ([[0, 5], [1, 2, 4, 6], [7], [3]] :: ·) ++
  out360.map ([[0, 5], [1], [2], [4], [6, 7], [3]] :: ·) ++
  out330.map ([[0], [5], [1, 2], [4], [6, 7], [3]] :: ·) ++
  out361.map ([[0, 5], [1, 2, 4], [6, 7], [3]] :: ·) ++
  out362.map ([[0, 5], [1, 2], [4, 6, 7], [3]] :: ·) ++
  out363.map ([[0, 5], [1], [2, 4, 6, 7], [3]] :: ·) ++
  out364.map ([[0], [5], [1, 2, 4, 6, 7], [3]] :: ·) ++
  out365.map ([[0, 5], [1, 2, 4, 6, 7], [3]] :: ·) ++ [])

theorem checked366 : fastSearch 4 11 [0, 5, 1, 2, 4, 6, 7, 3] = out366 := by
  rewrite [fastSearch_step, next366]
  have terminal : [0, 5, 1, 2, 4, 6, 7, 3] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 5], [1, 2], [4], [6], [7], [3]] = [5, 0, 2, 1, 4, 6, 7, 3] := rfl
  have step1 : afterEvent [[0], [5], [1], [2, 4, 6], [7], [3]] = [0, 5, 1, 6, 4, 2, 7, 3] := rfl
  have step2 : afterEvent [[0, 5], [1, 2, 4, 6], [7], [3]] = [5, 0, 6, 4, 2, 1, 7, 3] := rfl
  have step3 : afterEvent [[0, 5], [1], [2], [4], [6, 7], [3]] = [5, 0, 1, 2, 4, 7, 6, 3] := rfl
  have step4 : afterEvent [[0], [5], [1, 2], [4], [6, 7], [3]] = [0, 5, 2, 1, 4, 7, 6, 3] := rfl
  have step5 : afterEvent [[0, 5], [1, 2, 4], [6, 7], [3]] = [5, 0, 4, 2, 1, 7, 6, 3] := rfl
  have step6 : afterEvent [[0, 5], [1, 2], [4, 6, 7], [3]] = [5, 0, 2, 1, 7, 6, 4, 3] := rfl
  have step7 : afterEvent [[0, 5], [1], [2, 4, 6, 7], [3]] = [5, 0, 1, 7, 6, 4, 2, 3] := rfl
  have step8 : afterEvent [[0], [5], [1, 2, 4, 6, 7], [3]] = [0, 5, 7, 6, 4, 2, 1, 3] := rfl
  have step9 : afterEvent [[0, 5], [1, 2, 4, 6, 7], [3]] = [5, 0, 7, 6, 4, 2, 1, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked358, checked349, checked359, checked360, checked330, checked361, checked362, checked363, checked364, checked365, out366, List.append_assoc]

def out371 : List Schedule := [] ++ (out368.map ([[0, 5], [1, 6], [4], [2], [7], [3]] :: ·) ++
  out369.map ([[0, 5], [1], [6], [4], [2, 7], [3]] :: ·) ++
  out370.map ([[0], [5], [1, 6], [4], [2, 7], [3]] :: ·) ++ [])

theorem checked371 : fastSearch 4 11 [0, 5, 1, 6, 4, 2, 7, 3] = out371 := by
  rewrite [fastSearch_step, next371]
  have terminal : [0, 5, 1, 6, 4, 2, 7, 3] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 5], [1, 6], [4], [2], [7], [3]] = [5, 0, 6, 1, 4, 2, 7, 3] := rfl
  have step1 : afterEvent [[0, 5], [1], [6], [4], [2, 7], [3]] = [5, 0, 1, 6, 4, 7, 2, 3] := rfl
  have step2 : afterEvent [[0], [5], [1, 6], [4], [2, 7], [3]] = [0, 5, 6, 1, 4, 7, 2, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked368, checked369, checked370, out371, List.append_assoc]

def out373 : List Schedule := [] ++ (out338.map ([[0, 1, 5], [2], [4], [6], [3], [7]] :: ·) ++
  out339.map ([[0, 1, 5], [2, 4], [6], [3], [7]] :: ·) ++
  out340.map ([[0, 1, 5], [2], [4, 6], [3], [7]] :: ·) ++
  out356.map ([[0], [1], [5], [2, 4, 6], [3], [7]] :: ·) ++
  out357.map ([[0, 1, 5], [2, 4, 6], [3], [7]] :: ·) ++
  out303.map ([[0, 1], [5], [2], [4], [6], [3, 7]] :: ·) ++
  out366.map ([[0], [1, 5], [2], [4], [6], [3, 7]] :: ·) ++
  out367.map ([[0, 1], [5], [2, 4, 6], [3, 7]] :: ·) ++
  out371.map ([[0], [1, 5], [2, 4, 6], [3, 7]] :: ·) ++
  out372.map ([[0, 1, 5], [2, 4, 6], [3, 7]] :: ·) ++ [])

theorem checked373 : fastSearch 4 12 [0, 1, 5, 2, 4, 6, 3, 7] = out373 := by
  rewrite [fastSearch_step, next373]
  have terminal : [0, 1, 5, 2, 4, 6, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 5], [2], [4], [6], [3], [7]] = [5, 1, 0, 2, 4, 6, 3, 7] := rfl
  have step1 : afterEvent [[0, 1, 5], [2, 4], [6], [3], [7]] = [5, 1, 0, 4, 2, 6, 3, 7] := rfl
  have step2 : afterEvent [[0, 1, 5], [2], [4, 6], [3], [7]] = [5, 1, 0, 2, 6, 4, 3, 7] := rfl
  have step3 : afterEvent [[0], [1], [5], [2, 4, 6], [3], [7]] = [0, 1, 5, 6, 4, 2, 3, 7] := rfl
  have step4 : afterEvent [[0, 1, 5], [2, 4, 6], [3], [7]] = [5, 1, 0, 6, 4, 2, 3, 7] := rfl
  have step5 : afterEvent [[0, 1], [5], [2], [4], [6], [3, 7]] = [1, 0, 5, 2, 4, 6, 7, 3] := rfl
  have step6 : afterEvent [[0], [1, 5], [2], [4], [6], [3, 7]] = [0, 5, 1, 2, 4, 6, 7, 3] := rfl
  have step7 : afterEvent [[0, 1], [5], [2, 4, 6], [3, 7]] = [1, 0, 5, 6, 4, 2, 7, 3] := rfl
  have step8 : afterEvent [[0], [1, 5], [2, 4, 6], [3, 7]] = [0, 5, 1, 6, 4, 2, 7, 3] := rfl
  have step9 : afterEvent [[0, 1, 5], [2, 4, 6], [3, 7]] = [5, 1, 0, 6, 4, 2, 7, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked338, checked339, checked340, checked356, checked357, checked303, checked366, checked367, checked371, checked372, out373, List.append_assoc]

def out377 : List Schedule := [] ++ (out375.map ([[1, 2], [0, 5], [4], [7], [3], [6]] :: ·) ++
  out296.map ([[1, 2], [0], [5], [4], [7], [3, 6]] :: ·) ++
  out297.map ([[1], [2], [0, 5], [4], [7], [3, 6]] :: ·) ++
  out376.map ([[1, 2], [0, 5], [4, 7], [3, 6]] :: ·) ++ [])

theorem checked377 : fastSearch 4 11 [1, 2, 0, 5, 4, 7, 3, 6] = out377 := by
  rewrite [fastSearch_step, next377]
  have terminal : [1, 2, 0, 5, 4, 7, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2], [0, 5], [4], [7], [3], [6]] = [2, 1, 5, 0, 4, 7, 3, 6] := rfl
  have step1 : afterEvent [[1, 2], [0], [5], [4], [7], [3, 6]] = [2, 1, 0, 5, 4, 7, 6, 3] := rfl
  have step2 : afterEvent [[1], [2], [0, 5], [4], [7], [3, 6]] = [1, 2, 5, 0, 4, 7, 6, 3] := rfl
  have step3 : afterEvent [[1, 2], [0, 5], [4, 7], [3, 6]] = [2, 1, 5, 0, 7, 4, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked375, checked296, checked297, checked376, out377, List.append_assoc]

def out380 : List Schedule := [] ++ (out378.map ([[1], [0], [5], [2, 4, 7], [3], [6]] :: ·) ++
  out301.map ([[1], [0, 5], [2], [4], [7], [3, 6]] :: ·) ++
  out379.map ([[1], [0, 5], [2, 4, 7], [3, 6]] :: ·) ++ [])

theorem checked380 : fastSearch 4 11 [1, 0, 5, 2, 4, 7, 3, 6] = out380 := by
  rewrite [fastSearch_step, next380]
  have terminal : [1, 0, 5, 2, 4, 7, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0], [5], [2, 4, 7], [3], [6]] = [1, 0, 5, 7, 4, 2, 3, 6] := rfl
  have step1 : afterEvent [[1], [0, 5], [2], [4], [7], [3, 6]] = [1, 5, 0, 2, 4, 7, 6, 3] := rfl
  have step2 : afterEvent [[1], [0, 5], [2, 4, 7], [3, 6]] = [1, 5, 0, 7, 4, 2, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked378, checked301, checked379, out380, List.append_assoc]

def out381 : List Schedule := [] ++ (out374.map ([[1], [0, 2, 5], [4], [3], [7], [6]] :: ·) ++
  out377.map ([[1], [0, 2], [5], [4], [3, 7], [6]] :: ·) ++
  out380.map ([[1], [0], [2, 5], [4], [3, 7], [6]] :: ·) ++ [])

theorem checked381 : fastSearch 4 12 [1, 0, 2, 5, 4, 3, 7, 6] = out381 := by
  rewrite [fastSearch_step, next381]
  have terminal : [1, 0, 2, 5, 4, 3, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 5], [4], [3], [7], [6]] = [1, 5, 2, 0, 4, 3, 7, 6] := rfl
  have step1 : afterEvent [[1], [0, 2], [5], [4], [3, 7], [6]] = [1, 2, 0, 5, 4, 7, 3, 6] := rfl
  have step2 : afterEvent [[1], [0], [2, 5], [4], [3, 7], [6]] = [1, 0, 5, 2, 4, 7, 3, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked374, checked377, checked380, out381, List.append_assoc]

def out389 : List Schedule := [] ++ (out382.map ([[2, 5], [0, 1], [4], [7], [3], [6]] :: ·) ++
  out383.map ([[2], [5], [0], [1, 4, 7], [3], [6]] :: ·) ++
  out384.map ([[2, 5], [0, 1, 4, 7], [3], [6]] :: ·) ++
  out315.map ([[2, 5], [0], [1], [4], [7], [3, 6]] :: ·) ++
  out316.map ([[2], [5], [0, 1], [4], [7], [3, 6]] :: ·) ++
  out317.map ([[2, 5], [0, 1, 4], [7], [3, 6]] :: ·) ++
  out385.map ([[2, 5], [0, 1], [4, 7], [3, 6]] :: ·) ++
  out386.map ([[2, 5], [0], [1, 4, 7], [3, 6]] :: ·) ++
  out387.map ([[2], [5], [0, 1, 4, 7], [3, 6]] :: ·) ++
  out388.map ([[2, 5], [0, 1, 4, 7], [3, 6]] :: ·) ++ [])

theorem checked389 : fastSearch 4 10 [2, 5, 0, 1, 4, 7, 3, 6] = out389 := by
  rewrite [fastSearch_step, next389]
  have terminal : [2, 5, 0, 1, 4, 7, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2, 5], [0, 1], [4], [7], [3], [6]] = [5, 2, 1, 0, 4, 7, 3, 6] := rfl
  have step1 : afterEvent [[2], [5], [0], [1, 4, 7], [3], [6]] = [2, 5, 0, 7, 4, 1, 3, 6] := rfl
  have step2 : afterEvent [[2, 5], [0, 1, 4, 7], [3], [6]] = [5, 2, 7, 4, 1, 0, 3, 6] := rfl
  have step3 : afterEvent [[2, 5], [0], [1], [4], [7], [3, 6]] = [5, 2, 0, 1, 4, 7, 6, 3] := rfl
  have step4 : afterEvent [[2], [5], [0, 1], [4], [7], [3, 6]] = [2, 5, 1, 0, 4, 7, 6, 3] := rfl
  have step5 : afterEvent [[2, 5], [0, 1, 4], [7], [3, 6]] = [5, 2, 4, 1, 0, 7, 6, 3] := rfl
  have step6 : afterEvent [[2, 5], [0, 1], [4, 7], [3, 6]] = [5, 2, 1, 0, 7, 4, 6, 3] := rfl
  have step7 : afterEvent [[2, 5], [0], [1, 4, 7], [3, 6]] = [5, 2, 0, 7, 4, 1, 6, 3] := rfl
  have step8 : afterEvent [[2], [5], [0, 1, 4, 7], [3, 6]] = [2, 5, 7, 4, 1, 0, 6, 3] := rfl
  have step9 : afterEvent [[2, 5], [0, 1, 4, 7], [3, 6]] = [5, 2, 7, 4, 1, 0, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked382, checked383, checked384, checked315, checked316, checked317, checked385, checked386, checked387, checked388, out389, List.append_assoc]

def out390 : List Schedule := [] ++ (out389.map ([[2], [0, 5], [1], [4], [3, 7], [6]] :: ·) ++ [])

theorem checked390 : fastSearch 4 11 [2, 0, 5, 1, 4, 3, 7, 6] = out390 := by
  rewrite [fastSearch_step, next390]
  have terminal : [2, 0, 5, 1, 4, 3, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 5], [1], [4], [3, 7], [6]] = [2, 5, 0, 1, 4, 7, 3, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0]
  simp only [checked389, out390, List.append_assoc]

def out409 : List Schedule := [] ++ (out395.map ([[0, 2, 5], [7], [4], [1], [3], [6]] :: ·) ++
  out396.map ([[0, 2], [5, 7], [4], [1], [3], [6]] :: ·) ++
  out397.map ([[0], [2, 5, 7], [4], [1], [3], [6]] :: ·) ++
  out398.map ([[0, 2], [5], [7], [4], [1, 3], [6]] :: ·) ++
  out399.map ([[0], [2, 5], [7], [4], [1, 3], [6]] :: ·) ++
  out400.map ([[0], [2], [5, 7], [4], [1, 3], [6]] :: ·) ++
  out401.map ([[0, 2], [5], [7], [4], [1], [3, 6]] :: ·) ++
  out402.map ([[0], [2, 5], [7], [4], [1], [3, 6]] :: ·) ++
  out403.map ([[0], [2], [5, 7], [4], [1], [3, 6]] :: ·) ++
  out404.map ([[0], [2], [5], [7], [4], [1, 3, 6]] :: ·) ++
  out405.map ([[0, 2, 5], [7], [4], [1, 3, 6]] :: ·) ++
  out406.map ([[0, 2], [5, 7], [4], [1, 3, 6]] :: ·) ++
  out407.map ([[0], [2, 5, 7], [4], [1, 3, 6]] :: ·) ++
  out408.map ([[0, 2, 5, 7], [4], [1, 3, 6]] :: ·) ++ [])

theorem checked409 : fastSearch 4 10 [0, 2, 5, 7, 4, 1, 3, 6] = out409 := by
  rewrite [fastSearch_step, next409]
  have terminal : [0, 2, 5, 7, 4, 1, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 5], [7], [4], [1], [3], [6]] = [5, 2, 0, 7, 4, 1, 3, 6] := rfl
  have step1 : afterEvent [[0, 2], [5, 7], [4], [1], [3], [6]] = [2, 0, 7, 5, 4, 1, 3, 6] := rfl
  have step2 : afterEvent [[0], [2, 5, 7], [4], [1], [3], [6]] = [0, 7, 5, 2, 4, 1, 3, 6] := rfl
  have step3 : afterEvent [[0, 2], [5], [7], [4], [1, 3], [6]] = [2, 0, 5, 7, 4, 3, 1, 6] := rfl
  have step4 : afterEvent [[0], [2, 5], [7], [4], [1, 3], [6]] = [0, 5, 2, 7, 4, 3, 1, 6] := rfl
  have step5 : afterEvent [[0], [2], [5, 7], [4], [1, 3], [6]] = [0, 2, 7, 5, 4, 3, 1, 6] := rfl
  have step6 : afterEvent [[0, 2], [5], [7], [4], [1], [3, 6]] = [2, 0, 5, 7, 4, 1, 6, 3] := rfl
  have step7 : afterEvent [[0], [2, 5], [7], [4], [1], [3, 6]] = [0, 5, 2, 7, 4, 1, 6, 3] := rfl
  have step8 : afterEvent [[0], [2], [5, 7], [4], [1], [3, 6]] = [0, 2, 7, 5, 4, 1, 6, 3] := rfl
  have step9 : afterEvent [[0], [2], [5], [7], [4], [1, 3, 6]] = [0, 2, 5, 7, 4, 6, 3, 1] := rfl
  have step10 : afterEvent [[0, 2, 5], [7], [4], [1, 3, 6]] = [5, 2, 0, 7, 4, 6, 3, 1] := rfl
  have step11 : afterEvent [[0, 2], [5, 7], [4], [1, 3, 6]] = [2, 0, 7, 5, 4, 6, 3, 1] := rfl
  have step12 : afterEvent [[0], [2, 5, 7], [4], [1, 3, 6]] = [0, 7, 5, 2, 4, 6, 3, 1] := rfl
  have step13 : afterEvent [[0, 2, 5, 7], [4], [1, 3, 6]] = [7, 5, 2, 0, 4, 6, 3, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]
  simp only [checked395, checked396, checked397, checked398, checked399, checked400, checked401, checked402, checked403, checked404, checked405, checked406, checked407, checked408, out409, List.append_assoc]

def out414 : List Schedule := [] ++ (out392.map ([[0, 2, 5], [1], [4], [7], [3], [6]] :: ·) ++
  out393.map ([[0, 2, 5], [1, 4], [7], [3], [6]] :: ·) ++
  out394.map ([[0, 2, 5], [1], [4, 7], [3], [6]] :: ·) ++
  out409.map ([[0], [2], [5], [1, 4, 7], [3], [6]] :: ·) ++
  out410.map ([[0, 2, 5], [1, 4, 7], [3], [6]] :: ·) ++
  out329.map ([[0, 2], [5], [1], [4], [7], [3, 6]] :: ·) ++
  out330.map ([[0], [2, 5], [1], [4], [7], [3, 6]] :: ·) ++
  out411.map ([[0, 2], [5], [1, 4, 7], [3, 6]] :: ·) ++
  out412.map ([[0], [2, 5], [1, 4, 7], [3, 6]] :: ·) ++
  out413.map ([[0, 2, 5], [1, 4, 7], [3, 6]] :: ·) ++ [])

theorem checked414 : fastSearch 4 11 [0, 2, 5, 1, 4, 7, 3, 6] = out414 := by
  rewrite [fastSearch_step, next414]
  have terminal : [0, 2, 5, 1, 4, 7, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 5], [1], [4], [7], [3], [6]] = [5, 2, 0, 1, 4, 7, 3, 6] := rfl
  have step1 : afterEvent [[0, 2, 5], [1, 4], [7], [3], [6]] = [5, 2, 0, 4, 1, 7, 3, 6] := rfl
  have step2 : afterEvent [[0, 2, 5], [1], [4, 7], [3], [6]] = [5, 2, 0, 1, 7, 4, 3, 6] := rfl
  have step3 : afterEvent [[0], [2], [5], [1, 4, 7], [3], [6]] = [0, 2, 5, 7, 4, 1, 3, 6] := rfl
  have step4 : afterEvent [[0, 2, 5], [1, 4, 7], [3], [6]] = [5, 2, 0, 7, 4, 1, 3, 6] := rfl
  have step5 : afterEvent [[0, 2], [5], [1], [4], [7], [3, 6]] = [2, 0, 5, 1, 4, 7, 6, 3] := rfl
  have step6 : afterEvent [[0], [2, 5], [1], [4], [7], [3, 6]] = [0, 5, 2, 1, 4, 7, 6, 3] := rfl
  have step7 : afterEvent [[0, 2], [5], [1, 4, 7], [3, 6]] = [2, 0, 5, 7, 4, 1, 6, 3] := rfl
  have step8 : afterEvent [[0], [2, 5], [1, 4, 7], [3, 6]] = [0, 5, 2, 7, 4, 1, 6, 3] := rfl
  have step9 : afterEvent [[0, 2, 5], [1, 4, 7], [3, 6]] = [5, 2, 0, 7, 4, 1, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked392, checked393, checked394, checked409, checked410, checked329, checked330, checked411, checked412, checked413, out414, List.append_assoc]

def out415 : List Schedule := [] ++ (out390.map ([[0, 2], [1, 5], [4], [3], [7], [6]] :: ·) ++
  out391.map ([[0, 2], [1], [5], [4], [3, 7], [6]] :: ·) ++
  out414.map ([[0], [2], [1, 5], [4], [3, 7], [6]] :: ·) ++ [])

theorem checked415 : fastSearch 4 12 [0, 2, 1, 5, 4, 3, 7, 6] = out415 := by
  rewrite [fastSearch_step, next415]
  have terminal : [0, 2, 1, 5, 4, 3, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2], [1, 5], [4], [3], [7], [6]] = [2, 0, 5, 1, 4, 3, 7, 6] := rfl
  have step1 : afterEvent [[0, 2], [1], [5], [4], [3, 7], [6]] = [2, 0, 1, 5, 4, 7, 3, 6] := rfl
  have step2 : afterEvent [[0], [2], [1, 5], [4], [3, 7], [6]] = [0, 2, 5, 1, 4, 7, 3, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked390, checked391, checked414, out415, List.append_assoc]

def out425 : List Schedule := [] ++ (out418.map ([[0, 5], [1, 2], [4], [7], [3], [6]] :: ·) ++
  out419.map ([[0], [5], [1], [2, 4, 7], [3], [6]] :: ·) ++
  out420.map ([[0, 5], [1, 2, 4, 7], [3], [6]] :: ·) ++
  out360.map ([[0, 5], [1], [2], [4], [7], [3, 6]] :: ·) ++
  out330.map ([[0], [5], [1, 2], [4], [7], [3, 6]] :: ·) ++
  out361.map ([[0, 5], [1, 2, 4], [7], [3, 6]] :: ·) ++
  out421.map ([[0, 5], [1, 2], [4, 7], [3, 6]] :: ·) ++
  out422.map ([[0, 5], [1], [2, 4, 7], [3, 6]] :: ·) ++
  out423.map ([[0], [5], [1, 2, 4, 7], [3, 6]] :: ·) ++
  out424.map ([[0, 5], [1, 2, 4, 7], [3, 6]] :: ·) ++ [])

theorem checked425 : fastSearch 4 11 [0, 5, 1, 2, 4, 7, 3, 6] = out425 := by
  rewrite [fastSearch_step, next425]
  have terminal : [0, 5, 1, 2, 4, 7, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 5], [1, 2], [4], [7], [3], [6]] = [5, 0, 2, 1, 4, 7, 3, 6] := rfl
  have step1 : afterEvent [[0], [5], [1], [2, 4, 7], [3], [6]] = [0, 5, 1, 7, 4, 2, 3, 6] := rfl
  have step2 : afterEvent [[0, 5], [1, 2, 4, 7], [3], [6]] = [5, 0, 7, 4, 2, 1, 3, 6] := rfl
  have step3 : afterEvent [[0, 5], [1], [2], [4], [7], [3, 6]] = [5, 0, 1, 2, 4, 7, 6, 3] := rfl
  have step4 : afterEvent [[0], [5], [1, 2], [4], [7], [3, 6]] = [0, 5, 2, 1, 4, 7, 6, 3] := rfl
  have step5 : afterEvent [[0, 5], [1, 2, 4], [7], [3, 6]] = [5, 0, 4, 2, 1, 7, 6, 3] := rfl
  have step6 : afterEvent [[0, 5], [1, 2], [4, 7], [3, 6]] = [5, 0, 2, 1, 7, 4, 6, 3] := rfl
  have step7 : afterEvent [[0, 5], [1], [2, 4, 7], [3, 6]] = [5, 0, 1, 7, 4, 2, 6, 3] := rfl
  have step8 : afterEvent [[0], [5], [1, 2, 4, 7], [3, 6]] = [0, 5, 7, 4, 2, 1, 6, 3] := rfl
  have step9 : afterEvent [[0, 5], [1, 2, 4, 7], [3, 6]] = [5, 0, 7, 4, 2, 1, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked418, checked419, checked420, checked360, checked330, checked361, checked421, checked422, checked423, checked424, out425, List.append_assoc]

def out426 : List Schedule := [] ++ (out416.map ([[0, 1, 5], [2], [4], [3], [7], [6]] :: ·) ++
  out417.map ([[0, 1, 5], [2, 4], [3], [7], [6]] :: ·) ++
  out380.map ([[0, 1], [5], [2], [4], [3, 7], [6]] :: ·) ++
  out425.map ([[0], [1, 5], [2], [4], [3, 7], [6]] :: ·) ++ [])

theorem checked426 : fastSearch 4 12 [0, 1, 5, 2, 4, 3, 7, 6] = out426 := by
  rewrite [fastSearch_step, next426]
  have terminal : [0, 1, 5, 2, 4, 3, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 5], [2], [4], [3], [7], [6]] = [5, 1, 0, 2, 4, 3, 7, 6] := rfl
  have step1 : afterEvent [[0, 1, 5], [2, 4], [3], [7], [6]] = [5, 1, 0, 4, 2, 3, 7, 6] := rfl
  have step2 : afterEvent [[0, 1], [5], [2], [4], [3, 7], [6]] = [1, 0, 5, 2, 4, 7, 3, 6] := rfl
  have step3 : afterEvent [[0], [1, 5], [2], [4], [3, 7], [6]] = [0, 5, 1, 2, 4, 7, 3, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked416, checked417, checked380, checked425, out426, List.append_assoc]

def out432 : List Schedule := [] ++ (out6.map ([[0, 1, 2], [5], [4], [3], [6], [7]] :: ·) ++
  out281.map ([[0, 1], [2, 5], [4], [3], [6], [7]] :: ·) ++
  out289.map ([[0], [1, 2, 5], [4], [3], [6], [7]] :: ·) ++
  out304.map ([[0, 1], [2], [5], [4], [3, 6], [7]] :: ·) ++
  out337.map ([[0], [1, 2], [5], [4], [3, 6], [7]] :: ·) ++
  out373.map ([[0], [1], [2, 5], [4], [3, 6], [7]] :: ·) ++
  out381.map ([[0, 1], [2], [5], [4], [3], [6, 7]] :: ·) ++
  out415.map ([[0], [1, 2], [5], [4], [3], [6, 7]] :: ·) ++
  out426.map ([[0], [1], [2, 5], [4], [3], [6, 7]] :: ·) ++
  out427.map ([[0], [1], [2], [5], [4], [3, 6, 7]] :: ·) ++
  out428.map ([[0, 1, 2], [5], [4], [3, 6, 7]] :: ·) ++
  out429.map ([[0, 1], [2, 5], [4], [3, 6, 7]] :: ·) ++
  out430.map ([[0], [1, 2, 5], [4], [3, 6, 7]] :: ·) ++
  out431.map ([[0, 1, 2, 5], [4], [3, 6, 7]] :: ·) ++ [])

theorem checked432 : fastSearch 4 13 [0, 1, 2, 5, 4, 3, 6, 7] = out432 := by
  rewrite [fastSearch_step, next432]
  have terminal : [0, 1, 2, 5, 4, 3, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 2], [5], [4], [3], [6], [7]] = [2, 1, 0, 5, 4, 3, 6, 7] := rfl
  have step1 : afterEvent [[0, 1], [2, 5], [4], [3], [6], [7]] = [1, 0, 5, 2, 4, 3, 6, 7] := rfl
  have step2 : afterEvent [[0], [1, 2, 5], [4], [3], [6], [7]] = [0, 5, 2, 1, 4, 3, 6, 7] := rfl
  have step3 : afterEvent [[0, 1], [2], [5], [4], [3, 6], [7]] = [1, 0, 2, 5, 4, 6, 3, 7] := rfl
  have step4 : afterEvent [[0], [1, 2], [5], [4], [3, 6], [7]] = [0, 2, 1, 5, 4, 6, 3, 7] := rfl
  have step5 : afterEvent [[0], [1], [2, 5], [4], [3, 6], [7]] = [0, 1, 5, 2, 4, 6, 3, 7] := rfl
  have step6 : afterEvent [[0, 1], [2], [5], [4], [3], [6, 7]] = [1, 0, 2, 5, 4, 3, 7, 6] := rfl
  have step7 : afterEvent [[0], [1, 2], [5], [4], [3], [6, 7]] = [0, 2, 1, 5, 4, 3, 7, 6] := rfl
  have step8 : afterEvent [[0], [1], [2, 5], [4], [3], [6, 7]] = [0, 1, 5, 2, 4, 3, 7, 6] := rfl
  have step9 : afterEvent [[0], [1], [2], [5], [4], [3, 6, 7]] = [0, 1, 2, 5, 4, 7, 6, 3] := rfl
  have step10 : afterEvent [[0, 1, 2], [5], [4], [3, 6, 7]] = [2, 1, 0, 5, 4, 7, 6, 3] := rfl
  have step11 : afterEvent [[0, 1], [2, 5], [4], [3, 6, 7]] = [1, 0, 5, 2, 4, 7, 6, 3] := rfl
  have step12 : afterEvent [[0], [1, 2, 5], [4], [3, 6, 7]] = [0, 5, 2, 1, 4, 7, 6, 3] := rfl
  have step13 : afterEvent [[0, 1, 2, 5], [4], [3, 6, 7]] = [5, 2, 1, 0, 4, 7, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]
  simp only [checked6, checked281, checked289, checked304, checked337, checked373, checked381, checked415, checked426, checked427, checked428, checked429, checked430, checked431, out432, List.append_assoc]

def out436 : List Schedule := [] ++ (out433.map ([[2], [1], [5], [0, 4, 6], [3], [7]] :: ·) ++
  out434.map ([[2], [1, 5], [0], [4], [6], [3, 7]] :: ·) ++
  out435.map ([[2], [1, 5], [0, 4, 6], [3, 7]] :: ·) ++ [])

theorem checked436 : fastSearch 4 12 [2, 1, 5, 0, 4, 6, 3, 7] = out436 := by
  rewrite [fastSearch_step, next436]
  have terminal : [2, 1, 5, 0, 4, 6, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [5], [0, 4, 6], [3], [7]] = [2, 1, 5, 6, 4, 0, 3, 7] := rfl
  have step1 : afterEvent [[2], [1, 5], [0], [4], [6], [3, 7]] = [2, 5, 1, 0, 4, 6, 7, 3] := rfl
  have step2 : afterEvent [[2], [1, 5], [0, 4, 6], [3, 7]] = [2, 5, 1, 6, 4, 0, 7, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked433, checked434, checked435, out436, List.append_assoc]

def out438 : List Schedule := [] ++ (out436.map ([[2], [1], [0, 5], [4], [3, 6], [7]] :: ·) ++
  out437.map ([[2], [1], [0, 5], [4], [3], [6, 7]] :: ·) ++
  out428.map ([[2], [1], [0], [5], [4], [3, 6, 7]] :: ·) ++ [])

theorem checked438 : fastSearch 4 13 [2, 1, 0, 5, 4, 3, 6, 7] = out438 := by
  rewrite [fastSearch_step, next438]
  have terminal : [2, 1, 0, 5, 4, 3, 6, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [1], [0, 5], [4], [3, 6], [7]] = [2, 1, 5, 0, 4, 6, 3, 7] := rfl
  have step1 : afterEvent [[2], [1], [0, 5], [4], [3], [6, 7]] = [2, 1, 5, 0, 4, 3, 7, 6] := rfl
  have step2 : afterEvent [[2], [1], [0], [5], [4], [3, 6, 7]] = [2, 1, 0, 5, 4, 7, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked436, checked437, checked428, out438, List.append_assoc]

def out449 : List Schedule := [] ++ (out442.map ([[1, 3], [2, 6], [4], [0], [5], [7]] :: ·) ++
  out443.map ([[1, 3], [2], [6], [4], [0, 5], [7]] :: ·) ++
  out444.map ([[1], [3], [2, 6], [4], [0, 5], [7]] :: ·) ++
  out445.map ([[1, 3], [2], [6], [4], [0], [5, 7]] :: ·) ++
  out446.map ([[1], [3], [2, 6], [4], [0], [5, 7]] :: ·) ++
  out447.map ([[1], [3], [2], [6], [4], [0, 5, 7]] :: ·) ++
  out448.map ([[1, 3], [2, 6], [4], [0, 5, 7]] :: ·) ++ [])

theorem checked449 : fastSearch 4 11 [1, 3, 2, 6, 4, 0, 5, 7] = out449 := by
  rewrite [fastSearch_step, next449]
  have terminal : [1, 3, 2, 6, 4, 0, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [2, 6], [4], [0], [5], [7]] = [3, 1, 6, 2, 4, 0, 5, 7] := rfl
  have step1 : afterEvent [[1, 3], [2], [6], [4], [0, 5], [7]] = [3, 1, 2, 6, 4, 5, 0, 7] := rfl
  have step2 : afterEvent [[1], [3], [2, 6], [4], [0, 5], [7]] = [1, 3, 6, 2, 4, 5, 0, 7] := rfl
  have step3 : afterEvent [[1, 3], [2], [6], [4], [0], [5, 7]] = [3, 1, 2, 6, 4, 0, 7, 5] := rfl
  have step4 : afterEvent [[1], [3], [2, 6], [4], [0], [5, 7]] = [1, 3, 6, 2, 4, 0, 7, 5] := rfl
  have step5 : afterEvent [[1], [3], [2], [6], [4], [0, 5, 7]] = [1, 3, 2, 6, 4, 7, 5, 0] := rfl
  have step6 : afterEvent [[1, 3], [2, 6], [4], [0, 5, 7]] = [3, 1, 6, 2, 4, 7, 5, 0] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked442, checked443, checked444, checked445, checked446, checked447, checked448, out449, List.append_assoc]

def out452 : List Schedule := [] ++ (out449.map ([[1], [3], [2], [0, 4, 6], [5], [7]] :: ·) ++
  out450.map ([[1, 3], [2], [0], [4], [6], [5, 7]] :: ·) ++
  out451.map ([[1, 3], [2], [0, 4, 6], [5, 7]] :: ·) ++ [])

theorem checked452 : fastSearch 4 12 [1, 3, 2, 0, 4, 6, 5, 7] = out452 := by
  rewrite [fastSearch_step, next452]
  have terminal : [1, 3, 2, 0, 4, 6, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [3], [2], [0, 4, 6], [5], [7]] = [1, 3, 2, 6, 4, 0, 5, 7] := rfl
  have step1 : afterEvent [[1, 3], [2], [0], [4], [6], [5, 7]] = [3, 1, 2, 0, 4, 6, 7, 5] := rfl
  have step2 : afterEvent [[1, 3], [2], [0, 4, 6], [5, 7]] = [3, 1, 2, 6, 4, 0, 7, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked449, checked450, checked451, out452, List.append_assoc]

def out457 : List Schedule := [] ++ (out454.map ([[1, 3], [2, 6], [0], [4], [7], [5]] :: ·) ++
  out455.map ([[1], [3], [2], [6], [0, 4, 7], [5]] :: ·) ++
  out456.map ([[1, 3], [2, 6], [0, 4, 7], [5]] :: ·) ++ [])

theorem checked457 : fastSearch 4 11 [1, 3, 2, 6, 0, 4, 7, 5] = out457 := by
  rewrite [fastSearch_step, next457]
  have terminal : [1, 3, 2, 6, 0, 4, 7, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [2, 6], [0], [4], [7], [5]] = [3, 1, 6, 2, 0, 4, 7, 5] := rfl
  have step1 : afterEvent [[1], [3], [2], [6], [0, 4, 7], [5]] = [1, 3, 2, 6, 7, 4, 0, 5] := rfl
  have step2 : afterEvent [[1, 3], [2, 6], [0, 4, 7], [5]] = [3, 1, 6, 2, 7, 4, 0, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked454, checked455, checked456, out457, List.append_assoc]

def out459 : List Schedule := [] ++ (out453.map ([[1, 3], [2], [0, 6], [4], [5], [7]] :: ·) ++
  out118.map ([[1, 3], [2], [0], [6], [4], [5, 7]] :: ·) ++
  out457.map ([[1], [3], [2], [0, 6], [4], [5, 7]] :: ·) ++
  out458.map ([[1, 3], [2], [0, 6], [4, 5, 7]] :: ·) ++ [])

theorem checked459 : fastSearch 4 12 [1, 3, 2, 0, 6, 4, 5, 7] = out459 := by
  rewrite [fastSearch_step, next459]
  have terminal : [1, 3, 2, 0, 6, 4, 5, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [2], [0, 6], [4], [5], [7]] = [3, 1, 2, 6, 0, 4, 5, 7] := rfl
  have step1 : afterEvent [[1, 3], [2], [0], [6], [4], [5, 7]] = [3, 1, 2, 0, 6, 4, 7, 5] := rfl
  have step2 : afterEvent [[1], [3], [2], [0, 6], [4], [5, 7]] = [1, 3, 2, 6, 0, 4, 7, 5] := rfl
  have step3 : afterEvent [[1, 3], [2], [0, 6], [4, 5, 7]] = [3, 1, 2, 6, 0, 7, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked453, checked118, checked457, checked458, out459, List.append_assoc]

def out465 : List Schedule := [] ++ (out461.map ([[1, 2], [0, 6], [4], [5], [3], [7]] :: ·) ++
  out462.map ([[1, 2], [0], [6], [4], [5], [3, 7]] :: ·) ++
  out463.map ([[1], [2], [0, 6], [4], [5], [3, 7]] :: ·) ++
  out464.map ([[1, 2], [0, 6], [4, 5], [3, 7]] :: ·) ++ [])

theorem checked465 : fastSearch 4 11 [1, 2, 0, 6, 4, 5, 3, 7] = out465 := by
  rewrite [fastSearch_step, next465]
  have terminal : [1, 2, 0, 6, 4, 5, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2], [0, 6], [4], [5], [3], [7]] = [2, 1, 6, 0, 4, 5, 3, 7] := rfl
  have step1 : afterEvent [[1, 2], [0], [6], [4], [5], [3, 7]] = [2, 1, 0, 6, 4, 5, 7, 3] := rfl
  have step2 : afterEvent [[1], [2], [0, 6], [4], [5], [3, 7]] = [1, 2, 6, 0, 4, 5, 7, 3] := rfl
  have step3 : afterEvent [[1, 2], [0, 6], [4, 5], [3, 7]] = [2, 1, 6, 0, 5, 4, 7, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked461, checked462, checked463, checked464, out465, List.append_assoc]

def out468 : List Schedule := [] ++ (out342.map ([[1], [0], [6], [2, 4, 5], [3], [7]] :: ·) ++
  out466.map ([[1], [0, 6], [2], [4], [5], [3, 7]] :: ·) ++
  out467.map ([[1], [0, 6], [2, 4, 5], [3, 7]] :: ·) ++ [])

theorem checked468 : fastSearch 4 11 [1, 0, 6, 2, 4, 5, 3, 7] = out468 := by
  rewrite [fastSearch_step, next468]
  have terminal : [1, 0, 6, 2, 4, 5, 3, 7] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0], [6], [2, 4, 5], [3], [7]] = [1, 0, 6, 5, 4, 2, 3, 7] := rfl
  have step1 : afterEvent [[1], [0, 6], [2], [4], [5], [3, 7]] = [1, 6, 0, 2, 4, 5, 7, 3] := rfl
  have step2 : afterEvent [[1], [0, 6], [2, 4, 5], [3, 7]] = [1, 6, 0, 5, 4, 2, 7, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked342, checked466, checked467, out468, List.append_assoc]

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

def out927 : List Schedule := [] ++ (out923.map ([[2, 3], [0, 7], [1], [5], [4], [6]] :: ·) ++
  out924.map ([[2, 3], [0], [7], [1, 5], [4], [6]] :: ·) ++
  out925.map ([[2], [3], [0, 7], [1, 5], [4], [6]] :: ·) ++
  out926.map ([[2, 3], [0, 7], [1, 5], [4, 6]] :: ·) ++ [])

theorem checked927 : fastSearch 4 11 [2, 3, 0, 7, 1, 5, 4, 6] = out927 := by
  rewrite [fastSearch_step, next927]
  have terminal : [2, 3, 0, 7, 1, 5, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2, 3], [0, 7], [1], [5], [4], [6]] = [3, 2, 7, 0, 1, 5, 4, 6] := rfl
  have step1 : afterEvent [[2, 3], [0], [7], [1, 5], [4], [6]] = [3, 2, 0, 7, 5, 1, 4, 6] := rfl
  have step2 : afterEvent [[2], [3], [0, 7], [1, 5], [4], [6]] = [2, 3, 7, 0, 5, 1, 4, 6] := rfl
  have step3 : afterEvent [[2, 3], [0, 7], [1, 5], [4, 6]] = [3, 2, 7, 0, 5, 1, 6, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked923, checked924, checked925, checked926, out927, List.append_assoc]

def out928 : List Schedule := [] ++ (out927.map ([[2], [0, 3], [1, 7], [5], [4], [6]] :: ·) ++ [])

theorem checked928 : fastSearch 4 12 [2, 0, 3, 1, 7, 5, 4, 6] = out928 := by
  rewrite [fastSearch_step, next928]
  have terminal : [2, 0, 3, 1, 7, 5, 4, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 3], [1, 7], [5], [4], [6]] = [2, 3, 0, 7, 1, 5, 4, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0]
  simp only [checked927, out928, List.append_assoc]

def out932 : List Schedule := [] ++ (out887.map ([[0, 2], [1, 3], [4], [5], [7], [6]] :: ·) ++
  out415.map ([[0], [2], [1], [3, 4, 5], [7], [6]] :: ·) ++
  out888.map ([[0, 2], [1, 3, 4, 5], [7], [6]] :: ·) ++
  out899.map ([[0, 2], [1], [3], [4], [5, 7], [6]] :: ·) ++
  out921.map ([[0], [2], [1, 3], [4], [5, 7], [6]] :: ·) ++
  out922.map ([[0, 2], [1, 3, 4], [5, 7], [6]] :: ·) ++
  out928.map ([[0, 2], [1, 3], [4, 5, 7], [6]] :: ·) ++
  out929.map ([[0, 2], [1], [3, 4, 5, 7], [6]] :: ·) ++
  out930.map ([[0], [2], [1, 3, 4, 5, 7], [6]] :: ·) ++
  out931.map ([[0, 2], [1, 3, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked932 : fastSearch 4 13 [0, 2, 1, 3, 4, 5, 7, 6] = out932 := by
  rewrite [fastSearch_step, next932]
  have terminal : [0, 2, 1, 3, 4, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2], [1, 3], [4], [5], [7], [6]] = [2, 0, 3, 1, 4, 5, 7, 6] := rfl
  have step1 : afterEvent [[0], [2], [1], [3, 4, 5], [7], [6]] = [0, 2, 1, 5, 4, 3, 7, 6] := rfl
  have step2 : afterEvent [[0, 2], [1, 3, 4, 5], [7], [6]] = [2, 0, 5, 4, 3, 1, 7, 6] := rfl
  have step3 : afterEvent [[0, 2], [1], [3], [4], [5, 7], [6]] = [2, 0, 1, 3, 4, 7, 5, 6] := rfl
  have step4 : afterEvent [[0], [2], [1, 3], [4], [5, 7], [6]] = [0, 2, 3, 1, 4, 7, 5, 6] := rfl
  have step5 : afterEvent [[0, 2], [1, 3, 4], [5, 7], [6]] = [2, 0, 4, 3, 1, 7, 5, 6] := rfl
  have step6 : afterEvent [[0, 2], [1, 3], [4, 5, 7], [6]] = [2, 0, 3, 1, 7, 5, 4, 6] := rfl
  have step7 : afterEvent [[0, 2], [1], [3, 4, 5, 7], [6]] = [2, 0, 1, 7, 5, 4, 3, 6] := rfl
  have step8 : afterEvent [[0], [2], [1, 3, 4, 5, 7], [6]] = [0, 2, 7, 5, 4, 3, 1, 6] := rfl
  have step9 : afterEvent [[0, 2], [1, 3, 4, 5, 7], [6]] = [2, 0, 7, 5, 4, 3, 1, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked887, checked415, checked888, checked899, checked921, checked922, checked928, checked929, checked930, checked931, out932, List.append_assoc]

def out934 : List Schedule := [] ++ (out933.map ([[3], [1], [0], [2, 4, 5], [7], [6]] :: ·) ++
  out821.map ([[3], [1], [0, 2], [4], [5, 7], [6]] :: ·) ++
  out141.map ([[3], [1], [0, 2, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked934 : fastSearch 4 12 [3, 1, 0, 2, 4, 5, 7, 6] = out934 := by
  rewrite [fastSearch_step, next934]
  have terminal : [3, 1, 0, 2, 4, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [1], [0], [2, 4, 5], [7], [6]] = [3, 1, 0, 5, 4, 2, 7, 6] := rfl
  have step1 : afterEvent [[3], [1], [0, 2], [4], [5, 7], [6]] = [3, 1, 2, 0, 4, 7, 5, 6] := rfl
  have step2 : afterEvent [[3], [1], [0, 2, 4, 5, 7], [6]] = [3, 1, 7, 5, 4, 2, 0, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked933, checked821, checked141, out934, List.append_assoc]

def out942 : List Schedule := [] ++ (out938.map ([[1], [0, 3, 5], [4], [7], [2], [6]] :: ·) ++
  out939.map ([[1], [0, 3, 5], [4, 7], [2], [6]] :: ·) ++
  out940.map ([[1], [0, 3], [5], [4], [7], [2, 6]] :: ·) ++
  out941.map ([[1], [0], [3, 5], [4], [7], [2, 6]] :: ·) ++ [])

theorem checked942 : fastSearch 4 11 [1, 0, 3, 5, 4, 7, 2, 6] = out942 := by
  rewrite [fastSearch_step, next942]
  have terminal : [1, 0, 3, 5, 4, 7, 2, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 3, 5], [4], [7], [2], [6]] = [1, 5, 3, 0, 4, 7, 2, 6] := rfl
  have step1 : afterEvent [[1], [0, 3, 5], [4, 7], [2], [6]] = [1, 5, 3, 0, 7, 4, 2, 6] := rfl
  have step2 : afterEvent [[1], [0, 3], [5], [4], [7], [2, 6]] = [1, 3, 0, 5, 4, 7, 6, 2] := rfl
  have step3 : afterEvent [[1], [0], [3, 5], [4], [7], [2, 6]] = [1, 0, 5, 3, 4, 7, 6, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked938, checked939, checked940, checked941, out942, List.append_assoc]

def out946 : List Schedule := [] ++ (out943.map ([[3], [0], [5], [1, 4, 7], [2], [6]] :: ·) ++
  out944.map ([[3], [0, 5], [1], [4], [7], [2, 6]] :: ·) ++
  out945.map ([[3], [0, 5], [1, 4, 7], [2, 6]] :: ·) ++ [])

theorem checked946 : fastSearch 4 10 [3, 0, 5, 1, 4, 7, 2, 6] = out946 := by
  rewrite [fastSearch_step, next946]
  have terminal : [3, 0, 5, 1, 4, 7, 2, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [0], [5], [1, 4, 7], [2], [6]] = [3, 0, 5, 7, 4, 1, 2, 6] := rfl
  have step1 : afterEvent [[3], [0, 5], [1], [4], [7], [2, 6]] = [3, 5, 0, 1, 4, 7, 6, 2] := rfl
  have step2 : afterEvent [[3], [0, 5], [1, 4, 7], [2, 6]] = [3, 5, 0, 7, 4, 1, 6, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked943, checked944, checked945, out946, List.append_assoc]

def out950 : List Schedule := [] ++ (out946.map ([[0, 3], [1, 5], [4], [7], [2], [6]] :: ·) ++
  out947.map ([[0, 3], [1], [5], [4], [7], [2, 6]] :: ·) ++
  out948.map ([[0], [3], [1, 5], [4], [7], [2, 6]] :: ·) ++
  out949.map ([[0, 3], [1, 5], [4, 7], [2, 6]] :: ·) ++ [])

theorem checked950 : fastSearch 4 11 [0, 3, 1, 5, 4, 7, 2, 6] = out950 := by
  rewrite [fastSearch_step, next950]
  have terminal : [0, 3, 1, 5, 4, 7, 2, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [1, 5], [4], [7], [2], [6]] = [3, 0, 5, 1, 4, 7, 2, 6] := rfl
  have step1 : afterEvent [[0, 3], [1], [5], [4], [7], [2, 6]] = [3, 0, 1, 5, 4, 7, 6, 2] := rfl
  have step2 : afterEvent [[0], [3], [1, 5], [4], [7], [2, 6]] = [0, 3, 5, 1, 4, 7, 6, 2] := rfl
  have step3 : afterEvent [[0, 3], [1, 5], [4, 7], [2, 6]] = [3, 0, 5, 1, 7, 4, 6, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked946, checked947, checked948, checked949, out950, List.append_assoc]

def out960 : List Schedule := [] ++ (out951.map ([[0, 1, 5], [3], [4], [7], [2], [6]] :: ·) ++
  out952.map ([[0, 1, 5], [3, 4], [7], [2], [6]] :: ·) ++
  out953.map ([[0, 1, 5], [3], [4, 7], [2], [6]] :: ·) ++
  out954.map ([[0], [1], [5], [3, 4, 7], [2], [6]] :: ·) ++
  out955.map ([[0, 1, 5], [3, 4, 7], [2], [6]] :: ·) ++
  out941.map ([[0, 1], [5], [3], [4], [7], [2, 6]] :: ·) ++
  out956.map ([[0], [1, 5], [3], [4], [7], [2, 6]] :: ·) ++
  out957.map ([[0, 1], [5], [3, 4, 7], [2, 6]] :: ·) ++
  out958.map ([[0], [1, 5], [3, 4, 7], [2, 6]] :: ·) ++
  out959.map ([[0, 1, 5], [3, 4, 7], [2, 6]] :: ·) ++ [])

theorem checked960 : fastSearch 4 11 [0, 1, 5, 3, 4, 7, 2, 6] = out960 := by
  rewrite [fastSearch_step, next960]
  have terminal : [0, 1, 5, 3, 4, 7, 2, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 5], [3], [4], [7], [2], [6]] = [5, 1, 0, 3, 4, 7, 2, 6] := rfl
  have step1 : afterEvent [[0, 1, 5], [3, 4], [7], [2], [6]] = [5, 1, 0, 4, 3, 7, 2, 6] := rfl
  have step2 : afterEvent [[0, 1, 5], [3], [4, 7], [2], [6]] = [5, 1, 0, 3, 7, 4, 2, 6] := rfl
  have step3 : afterEvent [[0], [1], [5], [3, 4, 7], [2], [6]] = [0, 1, 5, 7, 4, 3, 2, 6] := rfl
  have step4 : afterEvent [[0, 1, 5], [3, 4, 7], [2], [6]] = [5, 1, 0, 7, 4, 3, 2, 6] := rfl
  have step5 : afterEvent [[0, 1], [5], [3], [4], [7], [2, 6]] = [1, 0, 5, 3, 4, 7, 6, 2] := rfl
  have step6 : afterEvent [[0], [1, 5], [3], [4], [7], [2, 6]] = [0, 5, 1, 3, 4, 7, 6, 2] := rfl
  have step7 : afterEvent [[0, 1], [5], [3, 4, 7], [2, 6]] = [1, 0, 5, 7, 4, 3, 6, 2] := rfl
  have step8 : afterEvent [[0], [1, 5], [3, 4, 7], [2, 6]] = [0, 5, 1, 7, 4, 3, 6, 2] := rfl
  have step9 : afterEvent [[0, 1, 5], [3, 4, 7], [2, 6]] = [5, 1, 0, 7, 4, 3, 6, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked951, checked952, checked953, checked954, checked955, checked941, checked956, checked957, checked958, checked959, out960, List.append_assoc]

def out961 : List Schedule := [] ++ (out933.map ([[0, 1, 3], [5], [4], [2], [7], [6]] :: ·) ++
  out81.map ([[0, 1], [3, 5], [4], [2], [7], [6]] :: ·) ++
  out937.map ([[0], [1, 3, 5], [4], [2], [7], [6]] :: ·) ++
  out942.map ([[0, 1], [3], [5], [4], [2, 7], [6]] :: ·) ++
  out950.map ([[0], [1, 3], [5], [4], [2, 7], [6]] :: ·) ++
  out960.map ([[0], [1], [3, 5], [4], [2, 7], [6]] :: ·) ++ [])

theorem checked961 : fastSearch 4 12 [0, 1, 3, 5, 4, 2, 7, 6] = out961 := by
  rewrite [fastSearch_step, next961]
  have terminal : [0, 1, 3, 5, 4, 2, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 3], [5], [4], [2], [7], [6]] = [3, 1, 0, 5, 4, 2, 7, 6] := rfl
  have step1 : afterEvent [[0, 1], [3, 5], [4], [2], [7], [6]] = [1, 0, 5, 3, 4, 2, 7, 6] := rfl
  have step2 : afterEvent [[0], [1, 3, 5], [4], [2], [7], [6]] = [0, 5, 3, 1, 4, 2, 7, 6] := rfl
  have step3 : afterEvent [[0, 1], [3], [5], [4], [2, 7], [6]] = [1, 0, 3, 5, 4, 7, 2, 6] := rfl
  have step4 : afterEvent [[0], [1, 3], [5], [4], [2, 7], [6]] = [0, 3, 1, 5, 4, 7, 2, 6] := rfl
  have step5 : afterEvent [[0], [1], [3, 5], [4], [2, 7], [6]] = [0, 1, 5, 3, 4, 7, 2, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5]
  simp only [checked933, checked81, checked937, checked942, checked950, checked960, out961, List.append_assoc]

def out964 : List Schedule := [] ++ (out963.map ([[3], [0], [2], [1, 4, 7], [5], [6]] :: ·) ++
  out575.map ([[3], [0, 2], [1], [4], [7], [5, 6]] :: ·) ++
  out882.map ([[3], [0, 2], [1, 4, 7], [5, 6]] :: ·) ++ [])

theorem checked964 : fastSearch 4 11 [3, 0, 2, 1, 4, 7, 5, 6] = out964 := by
  rewrite [fastSearch_step, next964]
  have terminal : [3, 0, 2, 1, 4, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [0], [2], [1, 4, 7], [5], [6]] = [3, 0, 2, 7, 4, 1, 5, 6] := rfl
  have step1 : afterEvent [[3], [0, 2], [1], [4], [7], [5, 6]] = [3, 2, 0, 1, 4, 7, 6, 5] := rfl
  have step2 : afterEvent [[3], [0, 2], [1, 4, 7], [5, 6]] = [3, 2, 0, 7, 4, 1, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked963, checked575, checked882, out964, List.append_assoc]

def out969 : List Schedule := [] ++ (out965.map ([[3], [0, 7], [1], [4], [2, 5], [6]] :: ·) ++
  out966.map ([[3], [0, 7], [1], [4], [2], [5, 6]] :: ·) ++
  out967.map ([[3], [0], [7], [1], [4], [2, 5, 6]] :: ·) ++
  out968.map ([[3], [0], [7], [1, 4], [2, 5, 6]] :: ·) ++ [])

theorem checked969 : fastSearch 4 10 [3, 0, 7, 1, 4, 2, 5, 6] = out969 := by
  rewrite [fastSearch_step, next969]
  have terminal : [3, 0, 7, 1, 4, 2, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[3], [0, 7], [1], [4], [2, 5], [6]] = [3, 7, 0, 1, 4, 5, 2, 6] := rfl
  have step1 : afterEvent [[3], [0, 7], [1], [4], [2], [5, 6]] = [3, 7, 0, 1, 4, 2, 6, 5] := rfl
  have step2 : afterEvent [[3], [0], [7], [1], [4], [2, 5, 6]] = [3, 0, 7, 1, 4, 6, 5, 2] := rfl
  have step3 : afterEvent [[3], [0], [7], [1, 4], [2, 5, 6]] = [3, 0, 7, 4, 1, 6, 5, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked965, checked966, checked967, checked968, out969, List.append_assoc]

def out981 : List Schedule := [] ++ (out971.map ([[0, 3, 7], [1], [4], [5], [2], [6]] :: ·) ++
  out972.map ([[0, 3, 7], [1, 4], [5], [2], [6]] :: ·) ++
  out973.map ([[0, 3, 7], [1], [4, 5], [2], [6]] :: ·) ++
  out974.map ([[0], [3], [7], [1, 4, 5], [2], [6]] :: ·) ++
  out975.map ([[0, 3, 7], [1, 4, 5], [2], [6]] :: ·) ++
  out976.map ([[0, 3], [7], [1], [4], [5], [2, 6]] :: ·) ++
  out977.map ([[0], [3, 7], [1], [4], [5], [2, 6]] :: ·) ++
  out978.map ([[0, 3], [7], [1, 4, 5], [2, 6]] :: ·) ++
  out979.map ([[0], [3, 7], [1, 4, 5], [2, 6]] :: ·) ++
  out980.map ([[0, 3, 7], [1, 4, 5], [2, 6]] :: ·) ++ [])

theorem checked981 : fastSearch 4 10 [0, 3, 7, 1, 4, 5, 2, 6] = out981 := by
  rewrite [fastSearch_step, next981]
  have terminal : [0, 3, 7, 1, 4, 5, 2, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3, 7], [1], [4], [5], [2], [6]] = [7, 3, 0, 1, 4, 5, 2, 6] := rfl
  have step1 : afterEvent [[0, 3, 7], [1, 4], [5], [2], [6]] = [7, 3, 0, 4, 1, 5, 2, 6] := rfl
  have step2 : afterEvent [[0, 3, 7], [1], [4, 5], [2], [6]] = [7, 3, 0, 1, 5, 4, 2, 6] := rfl
  have step3 : afterEvent [[0], [3], [7], [1, 4, 5], [2], [6]] = [0, 3, 7, 5, 4, 1, 2, 6] := rfl
  have step4 : afterEvent [[0, 3, 7], [1, 4, 5], [2], [6]] = [7, 3, 0, 5, 4, 1, 2, 6] := rfl
  have step5 : afterEvent [[0, 3], [7], [1], [4], [5], [2, 6]] = [3, 0, 7, 1, 4, 5, 6, 2] := rfl
  have step6 : afterEvent [[0], [3, 7], [1], [4], [5], [2, 6]] = [0, 7, 3, 1, 4, 5, 6, 2] := rfl
  have step7 : afterEvent [[0, 3], [7], [1, 4, 5], [2, 6]] = [3, 0, 7, 5, 4, 1, 6, 2] := rfl
  have step8 : afterEvent [[0], [3, 7], [1, 4, 5], [2, 6]] = [0, 7, 3, 5, 4, 1, 6, 2] := rfl
  have step9 : afterEvent [[0, 3, 7], [1, 4, 5], [2, 6]] = [7, 3, 0, 5, 4, 1, 6, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked971, checked972, checked973, checked974, checked975, checked976, checked977, checked978, checked979, checked980, out981, List.append_assoc]

def out986 : List Schedule := [] ++ (out969.map ([[0, 3], [1, 7], [4], [2], [5], [6]] :: ·) ++
  out970.map ([[0, 3], [1], [7], [4], [2, 5], [6]] :: ·) ++
  out981.map ([[0], [3], [1, 7], [4], [2, 5], [6]] :: ·) ++
  out982.map ([[0, 3], [1], [7], [4], [2], [5, 6]] :: ·) ++
  out983.map ([[0], [3], [1, 7], [4], [2], [5, 6]] :: ·) ++
  out984.map ([[0], [3], [1], [7], [4], [2, 5, 6]] :: ·) ++
  out985.map ([[0, 3], [1, 7], [4], [2, 5, 6]] :: ·) ++ [])

theorem checked986 : fastSearch 4 11 [0, 3, 1, 7, 4, 2, 5, 6] = out986 := by
  rewrite [fastSearch_step, next986]
  have terminal : [0, 3, 1, 7, 4, 2, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [1, 7], [4], [2], [5], [6]] = [3, 0, 7, 1, 4, 2, 5, 6] := rfl
  have step1 : afterEvent [[0, 3], [1], [7], [4], [2, 5], [6]] = [3, 0, 1, 7, 4, 5, 2, 6] := rfl
  have step2 : afterEvent [[0], [3], [1, 7], [4], [2, 5], [6]] = [0, 3, 7, 1, 4, 5, 2, 6] := rfl
  have step3 : afterEvent [[0, 3], [1], [7], [4], [2], [5, 6]] = [3, 0, 1, 7, 4, 2, 6, 5] := rfl
  have step4 : afterEvent [[0], [3], [1, 7], [4], [2], [5, 6]] = [0, 3, 7, 1, 4, 2, 6, 5] := rfl
  have step5 : afterEvent [[0], [3], [1], [7], [4], [2, 5, 6]] = [0, 3, 1, 7, 4, 6, 5, 2] := rfl
  have step6 : afterEvent [[0, 3], [1, 7], [4], [2, 5, 6]] = [3, 0, 7, 1, 4, 6, 5, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked969, checked970, checked981, checked982, checked983, checked984, checked985, out986, List.append_assoc]

def out992 : List Schedule := [] ++ (out964.map ([[0, 3], [1, 2], [4], [7], [5], [6]] :: ·) ++
  out986.map ([[0], [3], [1], [2, 4, 7], [5], [6]] :: ·) ++
  out987.map ([[0, 3], [1, 2, 4, 7], [5], [6]] :: ·) ++
  out760.map ([[0, 3], [1], [2], [4], [7], [5, 6]] :: ·) ++
  out643.map ([[0], [3], [1, 2], [4], [7], [5, 6]] :: ·) ++
  out761.map ([[0, 3], [1, 2, 4], [7], [5, 6]] :: ·) ++
  out988.map ([[0, 3], [1, 2], [4, 7], [5, 6]] :: ·) ++
  out989.map ([[0, 3], [1], [2, 4, 7], [5, 6]] :: ·) ++
  out990.map ([[0], [3], [1, 2, 4, 7], [5, 6]] :: ·) ++
  out991.map ([[0, 3], [1, 2, 4, 7], [5, 6]] :: ·) ++ [])

theorem checked992 : fastSearch 4 12 [0, 3, 1, 2, 4, 7, 5, 6] = out992 := by
  rewrite [fastSearch_step, next992]
  have terminal : [0, 3, 1, 2, 4, 7, 5, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [1, 2], [4], [7], [5], [6]] = [3, 0, 2, 1, 4, 7, 5, 6] := rfl
  have step1 : afterEvent [[0], [3], [1], [2, 4, 7], [5], [6]] = [0, 3, 1, 7, 4, 2, 5, 6] := rfl
  have step2 : afterEvent [[0, 3], [1, 2, 4, 7], [5], [6]] = [3, 0, 7, 4, 2, 1, 5, 6] := rfl
  have step3 : afterEvent [[0, 3], [1], [2], [4], [7], [5, 6]] = [3, 0, 1, 2, 4, 7, 6, 5] := rfl
  have step4 : afterEvent [[0], [3], [1, 2], [4], [7], [5, 6]] = [0, 3, 2, 1, 4, 7, 6, 5] := rfl
  have step5 : afterEvent [[0, 3], [1, 2, 4], [7], [5, 6]] = [3, 0, 4, 2, 1, 7, 6, 5] := rfl
  have step6 : afterEvent [[0, 3], [1, 2], [4, 7], [5, 6]] = [3, 0, 2, 1, 7, 4, 6, 5] := rfl
  have step7 : afterEvent [[0, 3], [1], [2, 4, 7], [5, 6]] = [3, 0, 1, 7, 4, 2, 6, 5] := rfl
  have step8 : afterEvent [[0], [3], [1, 2, 4, 7], [5, 6]] = [0, 3, 7, 4, 2, 1, 6, 5] := rfl
  have step9 : afterEvent [[0, 3], [1, 2, 4, 7], [5, 6]] = [3, 0, 7, 4, 2, 1, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked964, checked986, checked987, checked760, checked643, checked761, checked988, checked989, checked990, checked991, out992, List.append_assoc]

def out997 : List Schedule := [] ++ (out934.map ([[0, 1, 3], [2], [4], [5], [7], [6]] :: ·) ++
  out935.map ([[0, 1, 3], [2, 4], [5], [7], [6]] :: ·) ++
  out936.map ([[0, 1, 3], [2], [4, 5], [7], [6]] :: ·) ++
  out961.map ([[0], [1], [3], [2, 4, 5], [7], [6]] :: ·) ++
  out962.map ([[0, 1, 3], [2, 4, 5], [7], [6]] :: ·) ++
  out857.map ([[0, 1], [3], [2], [4], [5, 7], [6]] :: ·) ++
  out992.map ([[0], [1, 3], [2], [4], [5, 7], [6]] :: ·) ++
  out993.map ([[0, 1, 3], [2], [4, 5, 7], [6]] :: ·) ++
  out994.map ([[0, 1], [3], [2, 4, 5, 7], [6]] :: ·) ++
  out995.map ([[0], [1, 3], [2, 4, 5, 7], [6]] :: ·) ++
  out996.map ([[0, 1, 3], [2, 4, 5, 7], [6]] :: ·) ++ [])

theorem checked997 : fastSearch 4 13 [0, 1, 3, 2, 4, 5, 7, 6] = out997 := by
  rewrite [fastSearch_step, next997]
  have terminal : [0, 1, 3, 2, 4, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 3], [2], [4], [5], [7], [6]] = [3, 1, 0, 2, 4, 5, 7, 6] := rfl
  have step1 : afterEvent [[0, 1, 3], [2, 4], [5], [7], [6]] = [3, 1, 0, 4, 2, 5, 7, 6] := rfl
  have step2 : afterEvent [[0, 1, 3], [2], [4, 5], [7], [6]] = [3, 1, 0, 2, 5, 4, 7, 6] := rfl
  have step3 : afterEvent [[0], [1], [3], [2, 4, 5], [7], [6]] = [0, 1, 3, 5, 4, 2, 7, 6] := rfl
  have step4 : afterEvent [[0, 1, 3], [2, 4, 5], [7], [6]] = [3, 1, 0, 5, 4, 2, 7, 6] := rfl
  have step5 : afterEvent [[0, 1], [3], [2], [4], [5, 7], [6]] = [1, 0, 3, 2, 4, 7, 5, 6] := rfl
  have step6 : afterEvent [[0], [1, 3], [2], [4], [5, 7], [6]] = [0, 3, 1, 2, 4, 7, 5, 6] := rfl
  have step7 : afterEvent [[0, 1, 3], [2], [4, 5, 7], [6]] = [3, 1, 0, 2, 7, 5, 4, 6] := rfl
  have step8 : afterEvent [[0, 1], [3], [2, 4, 5, 7], [6]] = [1, 0, 3, 7, 5, 4, 2, 6] := rfl
  have step9 : afterEvent [[0], [1, 3], [2, 4, 5, 7], [6]] = [0, 3, 1, 7, 5, 4, 2, 6] := rfl
  have step10 : afterEvent [[0, 1, 3], [2, 4, 5, 7], [6]] = [3, 1, 0, 7, 5, 4, 2, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
  simp only [checked934, checked935, checked936, checked961, checked962, checked857, checked992, checked993, checked994, checked995, checked996, out997, List.append_assoc]

def out1003 : List Schedule := [] ++ (out999.map ([[1], [4], [0, 3, 7], [5], [2], [6]] :: ·) ++
  out1000.map ([[1, 4], [0, 3, 7], [5], [2], [6]] :: ·) ++
  out1001.map ([[1], [4], [0, 3], [7], [5], [2, 6]] :: ·) ++
  out1002.map ([[1], [4], [0], [3, 7], [5], [2, 6]] :: ·) ++ [])

theorem checked1003 : fastSearch 4 12 [1, 4, 0, 3, 7, 5, 2, 6] = out1003 := by
  rewrite [fastSearch_step, next1003]
  have terminal : [1, 4, 0, 3, 7, 5, 2, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [4], [0, 3, 7], [5], [2], [6]] = [1, 4, 7, 3, 0, 5, 2, 6] := rfl
  have step1 : afterEvent [[1, 4], [0, 3, 7], [5], [2], [6]] = [4, 1, 7, 3, 0, 5, 2, 6] := rfl
  have step2 : afterEvent [[1], [4], [0, 3], [7], [5], [2, 6]] = [1, 4, 3, 0, 7, 5, 6, 2] := rfl
  have step3 : afterEvent [[1], [4], [0], [3, 7], [5], [2, 6]] = [1, 4, 0, 7, 3, 5, 6, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked999, checked1000, checked1001, checked1002, out1003, List.append_assoc]

def out1004 : List Schedule := [] ++ (out998.map ([[1], [0], [4], [3], [2, 5, 7], [6]] :: ·) ++
  out1003.map ([[1], [0, 4], [3], [2, 5, 7], [6]] :: ·) ++ [])

theorem checked1004 : fastSearch 4 13 [1, 0, 4, 3, 2, 5, 7, 6] = out1004 := by
  rewrite [fastSearch_step, next1004]
  have terminal : [1, 0, 4, 3, 2, 5, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0], [4], [3], [2, 5, 7], [6]] = [1, 0, 4, 3, 7, 5, 2, 6] := rfl
  have step1 : afterEvent [[1], [0, 4], [3], [2, 5, 7], [6]] = [1, 4, 0, 3, 7, 5, 2, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1]
  simp only [checked998, checked1003, out1004, List.append_assoc]

def out1015 : List Schedule := [] ++ (out1008.map ([[1, 3], [0, 5], [7], [4], [2], [6]] :: ·) ++
  out1009.map ([[1, 3], [0], [5, 7], [4], [2], [6]] :: ·) ++
  out1010.map ([[1], [3], [0, 5, 7], [4], [2], [6]] :: ·) ++
  out1011.map ([[1, 3], [0], [5], [7], [4], [2, 6]] :: ·) ++
  out1012.map ([[1], [3], [0, 5], [7], [4], [2, 6]] :: ·) ++
  out1013.map ([[1], [3], [0], [5, 7], [4], [2, 6]] :: ·) ++
  out1014.map ([[1, 3], [0, 5, 7], [4], [2, 6]] :: ·) ++ [])

theorem checked1015 : fastSearch 4 11 [1, 3, 0, 5, 7, 4, 2, 6] = out1015 := by
  rewrite [fastSearch_step, next1015]
  have terminal : [1, 3, 0, 5, 7, 4, 2, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [0, 5], [7], [4], [2], [6]] = [3, 1, 5, 0, 7, 4, 2, 6] := rfl
  have step1 : afterEvent [[1, 3], [0], [5, 7], [4], [2], [6]] = [3, 1, 0, 7, 5, 4, 2, 6] := rfl
  have step2 : afterEvent [[1], [3], [0, 5, 7], [4], [2], [6]] = [1, 3, 7, 5, 0, 4, 2, 6] := rfl
  have step3 : afterEvent [[1, 3], [0], [5], [7], [4], [2, 6]] = [3, 1, 0, 5, 7, 4, 6, 2] := rfl
  have step4 : afterEvent [[1], [3], [0, 5], [7], [4], [2, 6]] = [1, 3, 5, 0, 7, 4, 6, 2] := rfl
  have step5 : afterEvent [[1], [3], [0], [5, 7], [4], [2, 6]] = [1, 3, 0, 7, 5, 4, 6, 2] := rfl
  have step6 : afterEvent [[1, 3], [0, 5, 7], [4], [2, 6]] = [3, 1, 7, 5, 0, 4, 6, 2] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked1008, checked1009, checked1010, checked1011, checked1012, checked1013, checked1014, out1015, List.append_assoc]

def out1017 : List Schedule := [] ++ (out1007.map ([[1, 3], [0, 5], [2], [4], [7], [6]] :: ·) ++
  out1015.map ([[1], [3], [0], [5], [2, 4, 7], [6]] :: ·) ++
  out1016.map ([[1, 3], [0, 5], [2, 4, 7], [6]] :: ·) ++ [])

theorem checked1017 : fastSearch 4 12 [1, 3, 0, 5, 2, 4, 7, 6] = out1017 := by
  rewrite [fastSearch_step, next1017]
  have terminal : [1, 3, 0, 5, 2, 4, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 3], [0, 5], [2], [4], [7], [6]] = [3, 1, 5, 0, 2, 4, 7, 6] := rfl
  have step1 : afterEvent [[1], [3], [0], [5], [2, 4, 7], [6]] = [1, 3, 0, 5, 7, 4, 2, 6] := rfl
  have step2 : afterEvent [[1, 3], [0, 5], [2, 4, 7], [6]] = [3, 1, 5, 0, 7, 4, 2, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked1007, checked1015, checked1016, out1017, List.append_assoc]

def out1018 : List Schedule := [] ++ (out1017.map ([[1], [0, 3], [2, 5], [4], [7], [6]] :: ·) ++ [])

theorem checked1018 : fastSearch 4 13 [1, 0, 3, 2, 5, 4, 7, 6] = out1018 := by
  rewrite [fastSearch_step, next1018]
  have terminal : [1, 0, 3, 2, 5, 4, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 3], [2, 5], [4], [7], [6]] = [1, 3, 0, 5, 2, 4, 7, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0]
  simp only [checked1017, out1018, List.append_assoc]

def out1024 : List Schedule := [] ++ (out1021.map ([[1, 2], [0, 5], [4], [7], [3], [6]] :: ·) ++
  out5.map ([[1, 2], [0], [5], [4], [7], [3, 6]] :: ·) ++
  out1022.map ([[1], [2], [0, 5], [4], [7], [3, 6]] :: ·) ++
  out1023.map ([[1, 2], [0, 5], [4, 7], [3, 6]] :: ·) ++ [])

theorem checked1024 : fastSearch 4 12 [1, 2, 0, 5, 4, 7, 3, 6] = out1024 := by
  rewrite [fastSearch_step, next1024]
  have terminal : [1, 2, 0, 5, 4, 7, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2], [0, 5], [4], [7], [3], [6]] = [2, 1, 5, 0, 4, 7, 3, 6] := rfl
  have step1 : afterEvent [[1, 2], [0], [5], [4], [7], [3, 6]] = [2, 1, 0, 5, 4, 7, 6, 3] := rfl
  have step2 : afterEvent [[1], [2], [0, 5], [4], [7], [3, 6]] = [1, 2, 5, 0, 4, 7, 6, 3] := rfl
  have step3 : afterEvent [[1, 2], [0, 5], [4, 7], [3, 6]] = [2, 1, 5, 0, 7, 4, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked1021, checked5, checked1022, checked1023, out1024, List.append_assoc]

def out1028 : List Schedule := [] ++ (out1025.map ([[1], [0], [5], [2, 4, 7], [3], [6]] :: ·) ++
  out1026.map ([[1], [0, 5], [2], [4], [7], [3, 6]] :: ·) ++
  out1027.map ([[1], [0, 5], [2, 4, 7], [3, 6]] :: ·) ++ [])

theorem checked1028 : fastSearch 4 12 [1, 0, 5, 2, 4, 7, 3, 6] = out1028 := by
  rewrite [fastSearch_step, next1028]
  have terminal : [1, 0, 5, 2, 4, 7, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0], [5], [2, 4, 7], [3], [6]] = [1, 0, 5, 7, 4, 2, 3, 6] := rfl
  have step1 : afterEvent [[1], [0, 5], [2], [4], [7], [3, 6]] = [1, 5, 0, 2, 4, 7, 6, 3] := rfl
  have step2 : afterEvent [[1], [0, 5], [2, 4, 7], [3, 6]] = [1, 5, 0, 7, 4, 2, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked1025, checked1026, checked1027, out1028, List.append_assoc]

def out1029 : List Schedule := [] ++ (out1020.map ([[1], [0, 2, 5], [4], [3], [7], [6]] :: ·) ++
  out1024.map ([[1], [0, 2], [5], [4], [3, 7], [6]] :: ·) ++
  out1028.map ([[1], [0], [2, 5], [4], [3, 7], [6]] :: ·) ++ [])

theorem checked1029 : fastSearch 4 13 [1, 0, 2, 5, 4, 3, 7, 6] = out1029 := by
  rewrite [fastSearch_step, next1029]
  have terminal : [1, 0, 2, 5, 4, 3, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 5], [4], [3], [7], [6]] = [1, 5, 2, 0, 4, 3, 7, 6] := rfl
  have step1 : afterEvent [[1], [0, 2], [5], [4], [3, 7], [6]] = [1, 2, 0, 5, 4, 7, 3, 6] := rfl
  have step2 : afterEvent [[1], [0], [2, 5], [4], [3, 7], [6]] = [1, 0, 5, 2, 4, 7, 3, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked1020, checked1024, checked1028, out1029, List.append_assoc]

def out1039 : List Schedule := [] ++ (out1030.map ([[2, 5], [0, 1], [4], [7], [3], [6]] :: ·) ++
  out1031.map ([[2], [5], [0], [1, 4, 7], [3], [6]] :: ·) ++
  out1032.map ([[2, 5], [0, 1, 4, 7], [3], [6]] :: ·) ++
  out1033.map ([[2, 5], [0], [1], [4], [7], [3, 6]] :: ·) ++
  out1034.map ([[2], [5], [0, 1], [4], [7], [3, 6]] :: ·) ++
  out1035.map ([[2, 5], [0, 1, 4], [7], [3, 6]] :: ·) ++
  out1036.map ([[2, 5], [0, 1], [4, 7], [3, 6]] :: ·) ++
  out413.map ([[2, 5], [0], [1, 4, 7], [3, 6]] :: ·) ++
  out1037.map ([[2], [5], [0, 1, 4, 7], [3, 6]] :: ·) ++
  out1038.map ([[2, 5], [0, 1, 4, 7], [3, 6]] :: ·) ++ [])

theorem checked1039 : fastSearch 4 11 [2, 5, 0, 1, 4, 7, 3, 6] = out1039 := by
  rewrite [fastSearch_step, next1039]
  have terminal : [2, 5, 0, 1, 4, 7, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2, 5], [0, 1], [4], [7], [3], [6]] = [5, 2, 1, 0, 4, 7, 3, 6] := rfl
  have step1 : afterEvent [[2], [5], [0], [1, 4, 7], [3], [6]] = [2, 5, 0, 7, 4, 1, 3, 6] := rfl
  have step2 : afterEvent [[2, 5], [0, 1, 4, 7], [3], [6]] = [5, 2, 7, 4, 1, 0, 3, 6] := rfl
  have step3 : afterEvent [[2, 5], [0], [1], [4], [7], [3, 6]] = [5, 2, 0, 1, 4, 7, 6, 3] := rfl
  have step4 : afterEvent [[2], [5], [0, 1], [4], [7], [3, 6]] = [2, 5, 1, 0, 4, 7, 6, 3] := rfl
  have step5 : afterEvent [[2, 5], [0, 1, 4], [7], [3, 6]] = [5, 2, 4, 1, 0, 7, 6, 3] := rfl
  have step6 : afterEvent [[2, 5], [0, 1], [4, 7], [3, 6]] = [5, 2, 1, 0, 7, 4, 6, 3] := rfl
  have step7 : afterEvent [[2, 5], [0], [1, 4, 7], [3, 6]] = [5, 2, 0, 7, 4, 1, 6, 3] := rfl
  have step8 : afterEvent [[2], [5], [0, 1, 4, 7], [3, 6]] = [2, 5, 7, 4, 1, 0, 6, 3] := rfl
  have step9 : afterEvent [[2, 5], [0, 1, 4, 7], [3, 6]] = [5, 2, 7, 4, 1, 0, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked1030, checked1031, checked1032, checked1033, checked1034, checked1035, checked1036, checked413, checked1037, checked1038, out1039, List.append_assoc]

def out1040 : List Schedule := [] ++ (out1039.map ([[2], [0, 5], [1], [4], [3, 7], [6]] :: ·) ++ [])

theorem checked1040 : fastSearch 4 12 [2, 0, 5, 1, 4, 3, 7, 6] = out1040 := by
  rewrite [fastSearch_step, next1040]
  have terminal : [2, 0, 5, 1, 4, 3, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[2], [0, 5], [1], [4], [3, 7], [6]] = [2, 5, 0, 1, 4, 7, 3, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0]
  simp only [checked1039, out1040, List.append_assoc]

def out1056 : List Schedule := [] ++ (out410.map ([[0, 2, 5], [7], [4], [1], [3], [6]] :: ·) ++
  out1045.map ([[0, 2], [5, 7], [4], [1], [3], [6]] :: ·) ++
  out1046.map ([[0], [2, 5, 7], [4], [1], [3], [6]] :: ·) ++
  out1047.map ([[0, 2], [5], [7], [4], [1, 3], [6]] :: ·) ++
  out1048.map ([[0], [2, 5], [7], [4], [1, 3], [6]] :: ·) ++
  out1049.map ([[0], [2], [5, 7], [4], [1, 3], [6]] :: ·) ++
  out411.map ([[0, 2], [5], [7], [4], [1], [3, 6]] :: ·) ++
  out412.map ([[0], [2, 5], [7], [4], [1], [3, 6]] :: ·) ++
  out1050.map ([[0], [2], [5, 7], [4], [1], [3, 6]] :: ·) ++
  out1051.map ([[0], [2], [5], [7], [4], [1, 3, 6]] :: ·) ++
  out1052.map ([[0, 2, 5], [7], [4], [1, 3, 6]] :: ·) ++
  out1053.map ([[0, 2], [5, 7], [4], [1, 3, 6]] :: ·) ++
  out1054.map ([[0], [2, 5, 7], [4], [1, 3, 6]] :: ·) ++
  out1055.map ([[0, 2, 5, 7], [4], [1, 3, 6]] :: ·) ++ [])

theorem checked1056 : fastSearch 4 11 [0, 2, 5, 7, 4, 1, 3, 6] = out1056 := by
  rewrite [fastSearch_step, next1056]
  have terminal : [0, 2, 5, 7, 4, 1, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 5], [7], [4], [1], [3], [6]] = [5, 2, 0, 7, 4, 1, 3, 6] := rfl
  have step1 : afterEvent [[0, 2], [5, 7], [4], [1], [3], [6]] = [2, 0, 7, 5, 4, 1, 3, 6] := rfl
  have step2 : afterEvent [[0], [2, 5, 7], [4], [1], [3], [6]] = [0, 7, 5, 2, 4, 1, 3, 6] := rfl
  have step3 : afterEvent [[0, 2], [5], [7], [4], [1, 3], [6]] = [2, 0, 5, 7, 4, 3, 1, 6] := rfl
  have step4 : afterEvent [[0], [2, 5], [7], [4], [1, 3], [6]] = [0, 5, 2, 7, 4, 3, 1, 6] := rfl
  have step5 : afterEvent [[0], [2], [5, 7], [4], [1, 3], [6]] = [0, 2, 7, 5, 4, 3, 1, 6] := rfl
  have step6 : afterEvent [[0, 2], [5], [7], [4], [1], [3, 6]] = [2, 0, 5, 7, 4, 1, 6, 3] := rfl
  have step7 : afterEvent [[0], [2, 5], [7], [4], [1], [3, 6]] = [0, 5, 2, 7, 4, 1, 6, 3] := rfl
  have step8 : afterEvent [[0], [2], [5, 7], [4], [1], [3, 6]] = [0, 2, 7, 5, 4, 1, 6, 3] := rfl
  have step9 : afterEvent [[0], [2], [5], [7], [4], [1, 3, 6]] = [0, 2, 5, 7, 4, 6, 3, 1] := rfl
  have step10 : afterEvent [[0, 2, 5], [7], [4], [1, 3, 6]] = [5, 2, 0, 7, 4, 6, 3, 1] := rfl
  have step11 : afterEvent [[0, 2], [5, 7], [4], [1, 3, 6]] = [2, 0, 7, 5, 4, 6, 3, 1] := rfl
  have step12 : afterEvent [[0], [2, 5, 7], [4], [1, 3, 6]] = [0, 7, 5, 2, 4, 6, 3, 1] := rfl
  have step13 : afterEvent [[0, 2, 5, 7], [4], [1, 3, 6]] = [7, 5, 2, 0, 4, 6, 3, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13]
  simp only [checked410, checked1045, checked1046, checked1047, checked1048, checked1049, checked411, checked412, checked1050, checked1051, checked1052, checked1053, checked1054, checked1055, out1056, List.append_assoc]

def out1062 : List Schedule := [] ++ (out1042.map ([[0, 2, 5], [1], [4], [7], [3], [6]] :: ·) ++
  out1043.map ([[0, 2, 5], [1, 4], [7], [3], [6]] :: ·) ++
  out1044.map ([[0, 2, 5], [1], [4, 7], [3], [6]] :: ·) ++
  out1056.map ([[0], [2], [5], [1, 4, 7], [3], [6]] :: ·) ++
  out1057.map ([[0, 2, 5], [1, 4, 7], [3], [6]] :: ·) ++
  out1058.map ([[0, 2], [5], [1], [4], [7], [3, 6]] :: ·) ++
  out287.map ([[0], [2, 5], [1], [4], [7], [3, 6]] :: ·) ++
  out1059.map ([[0, 2], [5], [1, 4, 7], [3, 6]] :: ·) ++
  out1060.map ([[0], [2, 5], [1, 4, 7], [3, 6]] :: ·) ++
  out1061.map ([[0, 2, 5], [1, 4, 7], [3, 6]] :: ·) ++ [])

theorem checked1062 : fastSearch 4 12 [0, 2, 5, 1, 4, 7, 3, 6] = out1062 := by
  rewrite [fastSearch_step, next1062]
  have terminal : [0, 2, 5, 1, 4, 7, 3, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 5], [1], [4], [7], [3], [6]] = [5, 2, 0, 1, 4, 7, 3, 6] := rfl
  have step1 : afterEvent [[0, 2, 5], [1, 4], [7], [3], [6]] = [5, 2, 0, 4, 1, 7, 3, 6] := rfl
  have step2 : afterEvent [[0, 2, 5], [1], [4, 7], [3], [6]] = [5, 2, 0, 1, 7, 4, 3, 6] := rfl
  have step3 : afterEvent [[0], [2], [5], [1, 4, 7], [3], [6]] = [0, 2, 5, 7, 4, 1, 3, 6] := rfl
  have step4 : afterEvent [[0, 2, 5], [1, 4, 7], [3], [6]] = [5, 2, 0, 7, 4, 1, 3, 6] := rfl
  have step5 : afterEvent [[0, 2], [5], [1], [4], [7], [3, 6]] = [2, 0, 5, 1, 4, 7, 6, 3] := rfl
  have step6 : afterEvent [[0], [2, 5], [1], [4], [7], [3, 6]] = [0, 5, 2, 1, 4, 7, 6, 3] := rfl
  have step7 : afterEvent [[0, 2], [5], [1, 4, 7], [3, 6]] = [2, 0, 5, 7, 4, 1, 6, 3] := rfl
  have step8 : afterEvent [[0], [2, 5], [1, 4, 7], [3, 6]] = [0, 5, 2, 7, 4, 1, 6, 3] := rfl
  have step9 : afterEvent [[0, 2, 5], [1, 4, 7], [3, 6]] = [5, 2, 0, 7, 4, 1, 6, 3] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]
  simp only [checked1042, checked1043, checked1044, checked1056, checked1057, checked1058, checked287, checked1059, checked1060, checked1061, out1062, List.append_assoc]

def out1063 : List Schedule := [] ++ (out1040.map ([[0, 2], [1, 5], [4], [3], [7], [6]] :: ·) ++
  out1041.map ([[0, 2], [1], [5], [4], [3, 7], [6]] :: ·) ++
  out1062.map ([[0], [2], [1, 5], [4], [3, 7], [6]] :: ·) ++ [])

theorem checked1063 : fastSearch 4 13 [0, 2, 1, 5, 4, 3, 7, 6] = out1063 := by
  rewrite [fastSearch_step, next1063]
  have terminal : [0, 2, 1, 5, 4, 3, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2], [1, 5], [4], [3], [7], [6]] = [2, 0, 5, 1, 4, 3, 7, 6] := rfl
  have step1 : afterEvent [[0, 2], [1], [5], [4], [3, 7], [6]] = [2, 0, 1, 5, 4, 7, 3, 6] := rfl
  have step2 : afterEvent [[0], [2], [1, 5], [4], [3, 7], [6]] = [0, 2, 5, 1, 4, 7, 3, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked1040, checked1041, checked1062, out1063, List.append_assoc]

def out1068 : List Schedule := [] ++ (out1065.map ([[0, 1, 5], [4], [3], [2], [7], [6]] :: ·) ++
  out1066.map ([[0, 1], [5], [4], [3], [2, 7], [6]] :: ·) ++
  out1067.map ([[0], [1, 5], [4], [3], [2, 7], [6]] :: ·) ++ [])

theorem checked1068 : fastSearch 4 13 [0, 1, 5, 4, 3, 2, 7, 6] = out1068 := by
  rewrite [fastSearch_step, next1068]
  have terminal : [0, 1, 5, 4, 3, 2, 7, 6] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 5], [4], [3], [2], [7], [6]] = [5, 1, 0, 4, 3, 2, 7, 6] := rfl
  have step1 : afterEvent [[0, 1], [5], [4], [3], [2, 7], [6]] = [1, 0, 5, 4, 3, 7, 2, 6] := rfl
  have step2 : afterEvent [[0], [1, 5], [4], [3], [2, 7], [6]] = [0, 5, 1, 4, 3, 7, 2, 6] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked1065, checked1066, checked1067, out1068, List.append_assoc]

def out1081 : List Schedule := [] ++ (out845.map ([[0, 1, 2], [7], [4], [3], [6], [5]] :: ·) ++
  out1076.map ([[0, 1], [2, 7], [4], [3], [6], [5]] :: ·) ++
  out1077.map ([[0], [1, 2, 7], [4], [3], [6], [5]] :: ·) ++
  out1078.map ([[0, 1], [2], [7], [4], [3, 6], [5]] :: ·) ++
  out1079.map ([[0], [1, 2], [7], [4], [3, 6], [5]] :: ·) ++
  out1080.map ([[0], [1], [2, 7], [4], [3, 6], [5]] :: ·) ++ [])

theorem checked1081 : fastSearch 4 12 [0, 1, 2, 7, 4, 3, 6, 5] = out1081 := by
  rewrite [fastSearch_step, next1081]
  have terminal : [0, 1, 2, 7, 4, 3, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 2], [7], [4], [3], [6], [5]] = [2, 1, 0, 7, 4, 3, 6, 5] := rfl
  have step1 : afterEvent [[0, 1], [2, 7], [4], [3], [6], [5]] = [1, 0, 7, 2, 4, 3, 6, 5] := rfl
  have step2 : afterEvent [[0], [1, 2, 7], [4], [3], [6], [5]] = [0, 7, 2, 1, 4, 3, 6, 5] := rfl
  have step3 : afterEvent [[0, 1], [2], [7], [4], [3, 6], [5]] = [1, 0, 2, 7, 4, 6, 3, 5] := rfl
  have step4 : afterEvent [[0], [1, 2], [7], [4], [3, 6], [5]] = [0, 2, 1, 7, 4, 6, 3, 5] := rfl
  have step5 : afterEvent [[0], [1], [2, 7], [4], [3, 6], [5]] = [0, 1, 7, 2, 4, 6, 3, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5]
  simp only [checked845, checked1076, checked1077, checked1078, checked1079, checked1080, out1081, List.append_assoc]

def out1086 : List Schedule := [] ++ (out24.map ([[0, 1, 2], [3], [4], [7], [6], [5]] :: ·) ++
  out168.map ([[0, 1], [2, 3], [4], [7], [6], [5]] :: ·) ++
  out216.map ([[0], [1, 2, 3], [4], [7], [6], [5]] :: ·) ++
  out25.map ([[0, 1, 2], [3, 4], [7], [6], [5]] :: ·) ++
  out1072.map ([[0, 1, 2, 3, 4], [7], [6], [5]] :: ·) ++
  out1073.map ([[0, 1, 2], [3], [4, 7], [6], [5]] :: ·) ++
  out1074.map ([[0], [1, 2, 3], [4, 7], [6], [5]] :: ·) ++
  out1075.map ([[0, 1, 2, 3], [4, 7], [6], [5]] :: ·) ++
  out1081.map ([[0], [1], [2], [3, 4, 7], [6], [5]] :: ·) ++
  out1082.map ([[0, 1, 2], [3, 4, 7], [6], [5]] :: ·) ++
  out1083.map ([[0, 1], [2, 3, 4, 7], [6], [5]] :: ·) ++
  out1084.map ([[0], [1, 2, 3, 4, 7], [6], [5]] :: ·) ++
  out1085.map ([[0, 1, 2, 3, 4, 7], [6], [5]] :: ·) ++ [])

theorem checked1086 : fastSearch 4 13 [0, 1, 2, 3, 4, 7, 6, 5] = out1086 := by
  rewrite [fastSearch_step, next1086]
  have terminal : [0, 1, 2, 3, 4, 7, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 2], [3], [4], [7], [6], [5]] = [2, 1, 0, 3, 4, 7, 6, 5] := rfl
  have step1 : afterEvent [[0, 1], [2, 3], [4], [7], [6], [5]] = [1, 0, 3, 2, 4, 7, 6, 5] := rfl
  have step2 : afterEvent [[0], [1, 2, 3], [4], [7], [6], [5]] = [0, 3, 2, 1, 4, 7, 6, 5] := rfl
  have step3 : afterEvent [[0, 1, 2], [3, 4], [7], [6], [5]] = [2, 1, 0, 4, 3, 7, 6, 5] := rfl
  have step4 : afterEvent [[0, 1, 2, 3, 4], [7], [6], [5]] = [4, 3, 2, 1, 0, 7, 6, 5] := rfl
  have step5 : afterEvent [[0, 1, 2], [3], [4, 7], [6], [5]] = [2, 1, 0, 3, 7, 4, 6, 5] := rfl
  have step6 : afterEvent [[0], [1, 2, 3], [4, 7], [6], [5]] = [0, 3, 2, 1, 7, 4, 6, 5] := rfl
  have step7 : afterEvent [[0, 1, 2, 3], [4, 7], [6], [5]] = [3, 2, 1, 0, 7, 4, 6, 5] := rfl
  have step8 : afterEvent [[0], [1], [2], [3, 4, 7], [6], [5]] = [0, 1, 2, 7, 4, 3, 6, 5] := rfl
  have step9 : afterEvent [[0, 1, 2], [3, 4, 7], [6], [5]] = [2, 1, 0, 7, 4, 3, 6, 5] := rfl
  have step10 : afterEvent [[0, 1], [2, 3, 4, 7], [6], [5]] = [1, 0, 7, 4, 3, 2, 6, 5] := rfl
  have step11 : afterEvent [[0], [1, 2, 3, 4, 7], [6], [5]] = [0, 7, 4, 3, 2, 1, 6, 5] := rfl
  have step12 : afterEvent [[0, 1, 2, 3, 4, 7], [6], [5]] = [7, 4, 3, 2, 1, 0, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12]
  simp only [checked24, checked168, checked216, checked25, checked1072, checked1073, checked1074, checked1075, checked1081, checked1082, checked1083, checked1084, checked1085, out1086, List.append_assoc]

def out1094 : List Schedule := [] ++ (out1091.map ([[1], [0], [2, 4, 7], [3], [6], [5]] :: ·) ++
  out1092.map ([[1], [0, 2], [4], [7], [3, 6], [5]] :: ·) ++
  out1093.map ([[1], [0, 2, 4, 7], [3, 6], [5]] :: ·) ++ [])

theorem checked1094 : fastSearch 4 12 [1, 0, 2, 4, 7, 3, 6, 5] = out1094 := by
  rewrite [fastSearch_step, next1094]
  have terminal : [1, 0, 2, 4, 7, 3, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0], [2, 4, 7], [3], [6], [5]] = [1, 0, 7, 4, 2, 3, 6, 5] := rfl
  have step1 : afterEvent [[1], [0, 2], [4], [7], [3, 6], [5]] = [1, 2, 0, 4, 7, 6, 3, 5] := rfl
  have step2 : afterEvent [[1], [0, 2, 4, 7], [3, 6], [5]] = [1, 7, 4, 2, 0, 6, 3, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked1091, checked1092, checked1093, out1094, List.append_assoc]

def out1102 : List Schedule := [] ++ (out1095.map ([[0, 2, 7], [4], [1], [3], [6], [5]] :: ·) ++
  out1096.map ([[0, 2], [7], [4], [1, 3], [6], [5]] :: ·) ++
  out1097.map ([[0], [2, 7], [4], [1, 3], [6], [5]] :: ·) ++
  out1098.map ([[0, 2], [7], [4], [1], [3, 6], [5]] :: ·) ++
  out1099.map ([[0], [2, 7], [4], [1], [3, 6], [5]] :: ·) ++
  out1100.map ([[0], [2], [7], [4], [1, 3, 6], [5]] :: ·) ++
  out1101.map ([[0, 2, 7], [4], [1, 3, 6], [5]] :: ·) ++ [])

theorem checked1102 : fastSearch 4 11 [0, 2, 7, 4, 1, 3, 6, 5] = out1102 := by
  rewrite [fastSearch_step, next1102]
  have terminal : [0, 2, 7, 4, 1, 3, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2, 7], [4], [1], [3], [6], [5]] = [7, 2, 0, 4, 1, 3, 6, 5] := rfl
  have step1 : afterEvent [[0, 2], [7], [4], [1, 3], [6], [5]] = [2, 0, 7, 4, 3, 1, 6, 5] := rfl
  have step2 : afterEvent [[0], [2, 7], [4], [1, 3], [6], [5]] = [0, 7, 2, 4, 3, 1, 6, 5] := rfl
  have step3 : afterEvent [[0, 2], [7], [4], [1], [3, 6], [5]] = [2, 0, 7, 4, 1, 6, 3, 5] := rfl
  have step4 : afterEvent [[0], [2, 7], [4], [1], [3, 6], [5]] = [0, 7, 2, 4, 1, 6, 3, 5] := rfl
  have step5 : afterEvent [[0], [2], [7], [4], [1, 3, 6], [5]] = [0, 2, 7, 4, 6, 3, 1, 5] := rfl
  have step6 : afterEvent [[0, 2, 7], [4], [1, 3, 6], [5]] = [7, 2, 0, 4, 6, 3, 1, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6]
  simp only [checked1095, checked1096, checked1097, checked1098, checked1099, checked1100, checked1101, out1102, List.append_assoc]

def out1105 : List Schedule := [] ++ (out1102.map ([[0], [2], [1, 4, 7], [3], [6], [5]] :: ·) ++
  out1103.map ([[0, 2], [1], [4], [7], [3, 6], [5]] :: ·) ++
  out1104.map ([[0, 2], [1, 4, 7], [3, 6], [5]] :: ·) ++ [])

theorem checked1105 : fastSearch 4 12 [0, 2, 1, 4, 7, 3, 6, 5] = out1105 := by
  rewrite [fastSearch_step, next1105]
  have terminal : [0, 2, 1, 4, 7, 3, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0], [2], [1, 4, 7], [3], [6], [5]] = [0, 2, 7, 4, 1, 3, 6, 5] := rfl
  have step1 : afterEvent [[0, 2], [1], [4], [7], [3, 6], [5]] = [2, 0, 1, 4, 7, 6, 3, 5] := rfl
  have step2 : afterEvent [[0, 2], [1, 4, 7], [3, 6], [5]] = [2, 0, 7, 4, 1, 6, 3, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked1102, checked1103, checked1104, out1105, List.append_assoc]

def out1107 : List Schedule := [] ++ (out25.map ([[0, 1, 2], [4], [3], [7], [6], [5]] :: ·) ++
  out1094.map ([[0, 1], [2], [4], [3, 7], [6], [5]] :: ·) ++
  out1105.map ([[0], [1, 2], [4], [3, 7], [6], [5]] :: ·) ++
  out1106.map ([[0, 1, 2, 4], [3, 7], [6], [5]] :: ·) ++ [])

theorem checked1107 : fastSearch 4 13 [0, 1, 2, 4, 3, 7, 6, 5] = out1107 := by
  rewrite [fastSearch_step, next1107]
  have terminal : [0, 1, 2, 4, 3, 7, 6, 5] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 2], [4], [3], [7], [6], [5]] = [2, 1, 0, 4, 3, 7, 6, 5] := rfl
  have step1 : afterEvent [[0, 1], [2], [4], [3, 7], [6], [5]] = [1, 0, 2, 4, 7, 3, 6, 5] := rfl
  have step2 : afterEvent [[0], [1, 2], [4], [3, 7], [6], [5]] = [0, 2, 1, 4, 7, 3, 6, 5] := rfl
  have step3 : afterEvent [[0, 1, 2, 4], [3, 7], [6], [5]] = [4, 2, 1, 0, 7, 3, 6, 5] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3]
  simp only [checked25, checked1094, checked1105, checked1106, out1107, List.append_assoc]

def out1117 : List Schedule := [] ++ (out1114.map ([[1, 2], [0, 7], [3], [6], [5], [4]] :: ·) ++
  out1115.map ([[1, 2], [0], [7], [3, 6], [5], [4]] :: ·) ++
  out1116.map ([[1], [2], [0, 7], [3, 6], [5], [4]] :: ·) ++ [])

theorem checked1117 : fastSearch 4 12 [1, 2, 0, 7, 3, 6, 5, 4] = out1117 := by
  rewrite [fastSearch_step, next1117]
  have terminal : [1, 2, 0, 7, 3, 6, 5, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1, 2], [0, 7], [3], [6], [5], [4]] = [2, 1, 7, 0, 3, 6, 5, 4] := rfl
  have step1 : afterEvent [[1, 2], [0], [7], [3, 6], [5], [4]] = [2, 1, 0, 7, 6, 3, 5, 4] := rfl
  have step2 : afterEvent [[1], [2], [0, 7], [3, 6], [5], [4]] = [1, 2, 7, 0, 6, 3, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked1114, checked1115, checked1116, out1117, List.append_assoc]

def out1119 : List Schedule := [] ++ (out1113.map ([[1], [0, 2, 3], [7], [6], [5], [4]] :: ·) ++
  out1117.map ([[1], [0, 2], [3, 7], [6], [5], [4]] :: ·) ++
  out1118.map ([[1], [0], [2, 3, 7], [6], [5], [4]] :: ·) ++ [])

theorem checked1119 : fastSearch 4 13 [1, 0, 2, 3, 7, 6, 5, 4] = out1119 := by
  rewrite [fastSearch_step, next1119]
  have terminal : [1, 0, 2, 3, 7, 6, 5, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[1], [0, 2, 3], [7], [6], [5], [4]] = [1, 3, 2, 0, 7, 6, 5, 4] := rfl
  have step1 : afterEvent [[1], [0, 2], [3, 7], [6], [5], [4]] = [1, 2, 0, 7, 3, 6, 5, 4] := rfl
  have step2 : afterEvent [[1], [0], [2, 3, 7], [6], [5], [4]] = [1, 0, 7, 3, 2, 6, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked1113, checked1117, checked1118, out1119, List.append_assoc]

def out1123 : List Schedule := [] ++ (out1120.map ([[0, 2], [1, 3], [7], [6], [5], [4]] :: ·) ++
  out1121.map ([[0, 2], [1], [3, 7], [6], [5], [4]] :: ·) ++
  out1122.map ([[0], [2], [1, 3, 7], [6], [5], [4]] :: ·) ++ [])

theorem checked1123 : fastSearch 4 13 [0, 2, 1, 3, 7, 6, 5, 4] = out1123 := by
  rewrite [fastSearch_step, next1123]
  have terminal : [0, 2, 1, 3, 7, 6, 5, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 2], [1, 3], [7], [6], [5], [4]] = [2, 0, 3, 1, 7, 6, 5, 4] := rfl
  have step1 : afterEvent [[0, 2], [1], [3, 7], [6], [5], [4]] = [2, 0, 1, 7, 3, 6, 5, 4] := rfl
  have step2 : afterEvent [[0], [2], [1, 3, 7], [6], [5], [4]] = [0, 2, 7, 3, 1, 6, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked1120, checked1121, checked1122, out1123, List.append_assoc]

def out1130 : List Schedule := [] ++ (out1127.map ([[0, 3], [1, 7], [2], [6], [5], [4]] :: ·) ++
  out1128.map ([[0, 3], [1], [7], [2, 6], [5], [4]] :: ·) ++
  out1129.map ([[0], [3], [1, 7], [2, 6], [5], [4]] :: ·) ++ [])

theorem checked1130 : fastSearch 4 12 [0, 3, 1, 7, 2, 6, 5, 4] = out1130 := by
  rewrite [fastSearch_step, next1130]
  have terminal : [0, 3, 1, 7, 2, 6, 5, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 3], [1, 7], [2], [6], [5], [4]] = [3, 0, 7, 1, 2, 6, 5, 4] := rfl
  have step1 : afterEvent [[0, 3], [1], [7], [2, 6], [5], [4]] = [3, 0, 1, 7, 6, 2, 5, 4] := rfl
  have step2 : afterEvent [[0], [3], [1, 7], [2, 6], [5], [4]] = [0, 3, 7, 1, 6, 2, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked1127, checked1128, checked1129, out1130, List.append_assoc]

def out1131 : List Schedule := [] ++ (out1125.map ([[0, 1, 3], [2], [7], [6], [5], [4]] :: ·) ++
  out1126.map ([[0, 1], [3], [2, 7], [6], [5], [4]] :: ·) ++
  out1130.map ([[0], [1, 3], [2, 7], [6], [5], [4]] :: ·) ++ [])

theorem checked1131 : fastSearch 4 13 [0, 1, 3, 2, 7, 6, 5, 4] = out1131 := by
  rewrite [fastSearch_step, next1131]
  have terminal : [0, 1, 3, 2, 7, 6, 5, 4] ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 3], [2], [7], [6], [5], [4]] = [3, 1, 0, 2, 7, 6, 5, 4] := rfl
  have step1 : afterEvent [[0, 1], [3], [2, 7], [6], [5], [4]] = [1, 0, 3, 7, 2, 6, 5, 4] := rfl
  have step2 : afterEvent [[0], [1, 3], [2, 7], [6], [5], [4]] = [0, 3, 1, 7, 2, 6, 5, 4] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2]
  simp only [checked1125, checked1126, checked1130, out1131, List.append_assoc]

def out1142 : List Schedule := [] ++ (out30.map ([[0, 1, 2], [3], [4], [5], [6], [7]] :: ·) ++
  out177.map ([[0, 1], [2, 3], [4], [5], [6], [7]] :: ·) ++
  out221.map ([[0], [1, 2, 3], [4], [5], [6], [7]] :: ·) ++
  out227.map ([[0, 1, 2], [3, 4], [5], [6], [7]] :: ·) ++
  out228.map ([[0, 1, 2, 3, 4], [5], [6], [7]] :: ·) ++
  out234.map ([[0, 1, 2], [3], [4, 5], [6], [7]] :: ·) ++
  out261.map ([[0], [1, 2, 3], [4, 5], [6], [7]] :: ·) ++
  out262.map ([[0, 1, 2, 3], [4, 5], [6], [7]] :: ·) ++
  out432.map ([[0], [1], [2], [3, 4, 5], [6], [7]] :: ·) ++
  out438.map ([[0, 1, 2], [3, 4, 5], [6], [7]] :: ·) ++
  out439.map ([[0, 1], [2, 3, 4, 5], [6], [7]] :: ·) ++
  out440.map ([[0], [1, 2, 3, 4, 5], [6], [7]] :: ·) ++
  out441.map ([[0, 1, 2, 3, 4, 5], [6], [7]] :: ·) ++
  out548.map ([[0, 1], [2], [3], [4], [5, 6], [7]] :: ·) ++
  out660.map ([[0], [1, 2], [3], [4], [5, 6], [7]] :: ·) ++
  out800.map ([[0], [1], [2, 3], [4], [5, 6], [7]] :: ·) ++
  out801.map ([[0, 1], [2, 3, 4], [5, 6], [7]] :: ·) ++
  out802.map ([[0], [1, 2, 3, 4], [5, 6], [7]] :: ·) ++
  out803.map ([[0, 1, 2, 3, 4], [5, 6], [7]] :: ·) ++
  out804.map ([[0, 1, 2], [3], [4, 5, 6], [7]] :: ·) ++
  out810.map ([[0, 1], [2, 3], [4, 5, 6], [7]] :: ·) ++
  out811.map ([[0], [1, 2, 3], [4, 5, 6], [7]] :: ·) ++
  out812.map ([[0, 1, 2, 3], [4, 5, 6], [7]] :: ·) ++
  out813.map ([[0, 1], [2], [3, 4, 5, 6], [7]] :: ·) ++
  out814.map ([[0], [1, 2], [3, 4, 5, 6], [7]] :: ·) ++
  out815.map ([[0, 1, 2], [3, 4, 5, 6], [7]] :: ·) ++
  out816.map ([[0], [1], [2, 3, 4, 5, 6], [7]] :: ·) ++
  out817.map ([[0, 1], [2, 3, 4, 5, 6], [7]] :: ·) ++
  out818.map ([[0], [1, 2, 3, 4, 5, 6], [7]] :: ·) ++
  out819.map ([[0, 1, 2, 3, 4, 5, 6], [7]] :: ·) ++
  out863.map ([[0, 1], [2], [3], [4], [5], [6, 7]] :: ·) ++
  out932.map ([[0], [1, 2], [3], [4], [5], [6, 7]] :: ·) ++
  out997.map ([[0], [1], [2, 3], [4], [5], [6, 7]] :: ·) ++
  out1004.map ([[0, 1], [2, 3, 4], [5], [6, 7]] :: ·) ++
  out1005.map ([[0], [1, 2, 3, 4], [5], [6, 7]] :: ·) ++
  out1006.map ([[0, 1, 2, 3, 4], [5], [6, 7]] :: ·) ++
  out1018.map ([[0, 1], [2, 3], [4, 5], [6, 7]] :: ·) ++
  out1019.map ([[0, 1, 2, 3], [4, 5], [6, 7]] :: ·) ++
  out1029.map ([[0, 1], [2], [3, 4, 5], [6, 7]] :: ·) ++
  out1063.map ([[0], [1, 2], [3, 4, 5], [6, 7]] :: ·) ++
  out1064.map ([[0, 1, 2], [3, 4, 5], [6, 7]] :: ·) ++
  out1068.map ([[0], [1], [2, 3, 4, 5], [6, 7]] :: ·) ++
  out1069.map ([[0, 1], [2, 3, 4, 5], [6, 7]] :: ·) ++
  out1070.map ([[0], [1, 2, 3, 4, 5], [6, 7]] :: ·) ++
  out1071.map ([[0, 1, 2, 3, 4, 5], [6, 7]] :: ·) ++
  out1086.map ([[0], [1], [2], [3], [4], [5, 6, 7]] :: ·) ++
  out1087.map ([[0, 1, 2], [3], [4], [5, 6, 7]] :: ·) ++
  out1088.map ([[0, 1], [2, 3], [4], [5, 6, 7]] :: ·) ++
  out1089.map ([[0], [1, 2, 3], [4], [5, 6, 7]] :: ·) ++
  out1090.map ([[0, 1, 2, 3], [4], [5, 6, 7]] :: ·) ++
  out1107.map ([[0], [1], [2], [3, 4], [5, 6, 7]] :: ·) ++
  out1108.map ([[0, 1, 2], [3, 4], [5, 6, 7]] :: ·) ++
  out1109.map ([[0], [1], [2, 3, 4], [5, 6, 7]] :: ·) ++
  out1110.map ([[0, 1], [2, 3, 4], [5, 6, 7]] :: ·) ++
  out1111.map ([[0], [1, 2, 3, 4], [5, 6, 7]] :: ·) ++
  out1112.map ([[0, 1, 2, 3, 4], [5, 6, 7]] :: ·) ++
  out1119.map ([[0, 1], [2], [3], [4, 5, 6, 7]] :: ·) ++
  out1123.map ([[0], [1, 2], [3], [4, 5, 6, 7]] :: ·) ++
  out1124.map ([[0, 1, 2], [3], [4, 5, 6, 7]] :: ·) ++
  out1131.map ([[0], [1], [2, 3], [4, 5, 6, 7]] :: ·) ++
  out1132.map ([[0, 1], [2, 3], [4, 5, 6, 7]] :: ·) ++
  out1133.map ([[0], [1, 2, 3], [4, 5, 6, 7]] :: ·) ++
  out1134.map ([[0, 1, 2, 3], [4, 5, 6, 7]] :: ·) ++
  out1135.map ([[0], [1], [2], [3, 4, 5, 6, 7]] :: ·) ++
  out1136.map ([[0, 1], [2], [3, 4, 5, 6, 7]] :: ·) ++
  out1137.map ([[0], [1, 2], [3, 4, 5, 6, 7]] :: ·) ++
  out1138.map ([[0, 1, 2], [3, 4, 5, 6, 7]] :: ·) ++
  out1139.map ([[0], [1], [2, 3, 4, 5, 6, 7]] :: ·) ++
  out1140.map ([[0, 1], [2, 3, 4, 5, 6, 7]] :: ·) ++
  out1141.map ([[0], [1, 2, 3, 4, 5, 6, 7]] :: ·) ++ [])

theorem checked1142 : fastSearch 4 14 (List.range 8) = out1142 := by
  rewrite [fastSearch_step, next1142]
  have terminal : (List.range 8) ≠ terminalOrder := by decide +kernel
  have step0 : afterEvent [[0, 1, 2], [3], [4], [5], [6], [7]] = [2, 1, 0, 3, 4, 5, 6, 7] := rfl
  have step1 : afterEvent [[0, 1], [2, 3], [4], [5], [6], [7]] = [1, 0, 3, 2, 4, 5, 6, 7] := rfl
  have step2 : afterEvent [[0], [1, 2, 3], [4], [5], [6], [7]] = [0, 3, 2, 1, 4, 5, 6, 7] := rfl
  have step3 : afterEvent [[0, 1, 2], [3, 4], [5], [6], [7]] = [2, 1, 0, 4, 3, 5, 6, 7] := rfl
  have step4 : afterEvent [[0, 1, 2, 3, 4], [5], [6], [7]] = [4, 3, 2, 1, 0, 5, 6, 7] := rfl
  have step5 : afterEvent [[0, 1, 2], [3], [4, 5], [6], [7]] = [2, 1, 0, 3, 5, 4, 6, 7] := rfl
  have step6 : afterEvent [[0], [1, 2, 3], [4, 5], [6], [7]] = [0, 3, 2, 1, 5, 4, 6, 7] := rfl
  have step7 : afterEvent [[0, 1, 2, 3], [4, 5], [6], [7]] = [3, 2, 1, 0, 5, 4, 6, 7] := rfl
  have step8 : afterEvent [[0], [1], [2], [3, 4, 5], [6], [7]] = [0, 1, 2, 5, 4, 3, 6, 7] := rfl
  have step9 : afterEvent [[0, 1, 2], [3, 4, 5], [6], [7]] = [2, 1, 0, 5, 4, 3, 6, 7] := rfl
  have step10 : afterEvent [[0, 1], [2, 3, 4, 5], [6], [7]] = [1, 0, 5, 4, 3, 2, 6, 7] := rfl
  have step11 : afterEvent [[0], [1, 2, 3, 4, 5], [6], [7]] = [0, 5, 4, 3, 2, 1, 6, 7] := rfl
  have step12 : afterEvent [[0, 1, 2, 3, 4, 5], [6], [7]] = [5, 4, 3, 2, 1, 0, 6, 7] := rfl
  have step13 : afterEvent [[0, 1], [2], [3], [4], [5, 6], [7]] = [1, 0, 2, 3, 4, 6, 5, 7] := rfl
  have step14 : afterEvent [[0], [1, 2], [3], [4], [5, 6], [7]] = [0, 2, 1, 3, 4, 6, 5, 7] := rfl
  have step15 : afterEvent [[0], [1], [2, 3], [4], [5, 6], [7]] = [0, 1, 3, 2, 4, 6, 5, 7] := rfl
  have step16 : afterEvent [[0, 1], [2, 3, 4], [5, 6], [7]] = [1, 0, 4, 3, 2, 6, 5, 7] := rfl
  have step17 : afterEvent [[0], [1, 2, 3, 4], [5, 6], [7]] = [0, 4, 3, 2, 1, 6, 5, 7] := rfl
  have step18 : afterEvent [[0, 1, 2, 3, 4], [5, 6], [7]] = [4, 3, 2, 1, 0, 6, 5, 7] := rfl
  have step19 : afterEvent [[0, 1, 2], [3], [4, 5, 6], [7]] = [2, 1, 0, 3, 6, 5, 4, 7] := rfl
  have step20 : afterEvent [[0, 1], [2, 3], [4, 5, 6], [7]] = [1, 0, 3, 2, 6, 5, 4, 7] := rfl
  have step21 : afterEvent [[0], [1, 2, 3], [4, 5, 6], [7]] = [0, 3, 2, 1, 6, 5, 4, 7] := rfl
  have step22 : afterEvent [[0, 1, 2, 3], [4, 5, 6], [7]] = [3, 2, 1, 0, 6, 5, 4, 7] := rfl
  have step23 : afterEvent [[0, 1], [2], [3, 4, 5, 6], [7]] = [1, 0, 2, 6, 5, 4, 3, 7] := rfl
  have step24 : afterEvent [[0], [1, 2], [3, 4, 5, 6], [7]] = [0, 2, 1, 6, 5, 4, 3, 7] := rfl
  have step25 : afterEvent [[0, 1, 2], [3, 4, 5, 6], [7]] = [2, 1, 0, 6, 5, 4, 3, 7] := rfl
  have step26 : afterEvent [[0], [1], [2, 3, 4, 5, 6], [7]] = [0, 1, 6, 5, 4, 3, 2, 7] := rfl
  have step27 : afterEvent [[0, 1], [2, 3, 4, 5, 6], [7]] = [1, 0, 6, 5, 4, 3, 2, 7] := rfl
  have step28 : afterEvent [[0], [1, 2, 3, 4, 5, 6], [7]] = [0, 6, 5, 4, 3, 2, 1, 7] := rfl
  have step29 : afterEvent [[0, 1, 2, 3, 4, 5, 6], [7]] = [6, 5, 4, 3, 2, 1, 0, 7] := rfl
  have step30 : afterEvent [[0, 1], [2], [3], [4], [5], [6, 7]] = [1, 0, 2, 3, 4, 5, 7, 6] := rfl
  have step31 : afterEvent [[0], [1, 2], [3], [4], [5], [6, 7]] = [0, 2, 1, 3, 4, 5, 7, 6] := rfl
  have step32 : afterEvent [[0], [1], [2, 3], [4], [5], [6, 7]] = [0, 1, 3, 2, 4, 5, 7, 6] := rfl
  have step33 : afterEvent [[0, 1], [2, 3, 4], [5], [6, 7]] = [1, 0, 4, 3, 2, 5, 7, 6] := rfl
  have step34 : afterEvent [[0], [1, 2, 3, 4], [5], [6, 7]] = [0, 4, 3, 2, 1, 5, 7, 6] := rfl
  have step35 : afterEvent [[0, 1, 2, 3, 4], [5], [6, 7]] = [4, 3, 2, 1, 0, 5, 7, 6] := rfl
  have step36 : afterEvent [[0, 1], [2, 3], [4, 5], [6, 7]] = [1, 0, 3, 2, 5, 4, 7, 6] := rfl
  have step37 : afterEvent [[0, 1, 2, 3], [4, 5], [6, 7]] = [3, 2, 1, 0, 5, 4, 7, 6] := rfl
  have step38 : afterEvent [[0, 1], [2], [3, 4, 5], [6, 7]] = [1, 0, 2, 5, 4, 3, 7, 6] := rfl
  have step39 : afterEvent [[0], [1, 2], [3, 4, 5], [6, 7]] = [0, 2, 1, 5, 4, 3, 7, 6] := rfl
  have step40 : afterEvent [[0, 1, 2], [3, 4, 5], [6, 7]] = [2, 1, 0, 5, 4, 3, 7, 6] := rfl
  have step41 : afterEvent [[0], [1], [2, 3, 4, 5], [6, 7]] = [0, 1, 5, 4, 3, 2, 7, 6] := rfl
  have step42 : afterEvent [[0, 1], [2, 3, 4, 5], [6, 7]] = [1, 0, 5, 4, 3, 2, 7, 6] := rfl
  have step43 : afterEvent [[0], [1, 2, 3, 4, 5], [6, 7]] = [0, 5, 4, 3, 2, 1, 7, 6] := rfl
  have step44 : afterEvent [[0, 1, 2, 3, 4, 5], [6, 7]] = [5, 4, 3, 2, 1, 0, 7, 6] := rfl
  have step45 : afterEvent [[0], [1], [2], [3], [4], [5, 6, 7]] = [0, 1, 2, 3, 4, 7, 6, 5] := rfl
  have step46 : afterEvent [[0, 1, 2], [3], [4], [5, 6, 7]] = [2, 1, 0, 3, 4, 7, 6, 5] := rfl
  have step47 : afterEvent [[0, 1], [2, 3], [4], [5, 6, 7]] = [1, 0, 3, 2, 4, 7, 6, 5] := rfl
  have step48 : afterEvent [[0], [1, 2, 3], [4], [5, 6, 7]] = [0, 3, 2, 1, 4, 7, 6, 5] := rfl
  have step49 : afterEvent [[0, 1, 2, 3], [4], [5, 6, 7]] = [3, 2, 1, 0, 4, 7, 6, 5] := rfl
  have step50 : afterEvent [[0], [1], [2], [3, 4], [5, 6, 7]] = [0, 1, 2, 4, 3, 7, 6, 5] := rfl
  have step51 : afterEvent [[0, 1, 2], [3, 4], [5, 6, 7]] = [2, 1, 0, 4, 3, 7, 6, 5] := rfl
  have step52 : afterEvent [[0], [1], [2, 3, 4], [5, 6, 7]] = [0, 1, 4, 3, 2, 7, 6, 5] := rfl
  have step53 : afterEvent [[0, 1], [2, 3, 4], [5, 6, 7]] = [1, 0, 4, 3, 2, 7, 6, 5] := rfl
  have step54 : afterEvent [[0], [1, 2, 3, 4], [5, 6, 7]] = [0, 4, 3, 2, 1, 7, 6, 5] := rfl
  have step55 : afterEvent [[0, 1, 2, 3, 4], [5, 6, 7]] = [4, 3, 2, 1, 0, 7, 6, 5] := rfl
  have step56 : afterEvent [[0, 1], [2], [3], [4, 5, 6, 7]] = [1, 0, 2, 3, 7, 6, 5, 4] := rfl
  have step57 : afterEvent [[0], [1, 2], [3], [4, 5, 6, 7]] = [0, 2, 1, 3, 7, 6, 5, 4] := rfl
  have step58 : afterEvent [[0, 1, 2], [3], [4, 5, 6, 7]] = [2, 1, 0, 3, 7, 6, 5, 4] := rfl
  have step59 : afterEvent [[0], [1], [2, 3], [4, 5, 6, 7]] = [0, 1, 3, 2, 7, 6, 5, 4] := rfl
  have step60 : afterEvent [[0, 1], [2, 3], [4, 5, 6, 7]] = [1, 0, 3, 2, 7, 6, 5, 4] := rfl
  have step61 : afterEvent [[0], [1, 2, 3], [4, 5, 6, 7]] = [0, 3, 2, 1, 7, 6, 5, 4] := rfl
  have step62 : afterEvent [[0, 1, 2, 3], [4, 5, 6, 7]] = [3, 2, 1, 0, 7, 6, 5, 4] := rfl
  have step63 : afterEvent [[0], [1], [2], [3, 4, 5, 6, 7]] = [0, 1, 2, 7, 6, 5, 4, 3] := rfl
  have step64 : afterEvent [[0, 1], [2], [3, 4, 5, 6, 7]] = [1, 0, 2, 7, 6, 5, 4, 3] := rfl
  have step65 : afterEvent [[0], [1, 2], [3, 4, 5, 6, 7]] = [0, 2, 1, 7, 6, 5, 4, 3] := rfl
  have step66 : afterEvent [[0, 1, 2], [3, 4, 5, 6, 7]] = [2, 1, 0, 7, 6, 5, 4, 3] := rfl
  have step67 : afterEvent [[0], [1], [2, 3, 4, 5, 6, 7]] = [0, 1, 7, 6, 5, 4, 3, 2] := rfl
  have step68 : afterEvent [[0, 1], [2, 3, 4, 5, 6, 7]] = [1, 0, 7, 6, 5, 4, 3, 2] := rfl
  have step69 : afterEvent [[0], [1, 2, 3, 4, 5, 6, 7]] = [0, 7, 6, 5, 4, 3, 2, 1] := rfl
  simp only [ite_eq_right terminal, List.flatMap_cons, List.flatMap_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13, step14, step15, step16, step17, step18, step19, step20, step21, step22, step23, step24, step25, step26, step27, step28, step29, step30, step31, step32, step33, step34, step35, step36, step37, step38, step39, step40, step41, step42, step43, step44, step45, step46, step47, step48, step49, step50, step51, step52, step53, step54, step55, step56, step57, step58, step59, step60, step61, step62, step63, step64, step65, step66, step67, step68, step69]
  simp only [checked30, checked177, checked221, checked227, checked228, checked234, checked261, checked262, checked432, checked438, checked439, checked440, checked441, checked548, checked660, checked800, checked801, checked802, checked803, checked804, checked810, checked811, checked812, checked813, checked814, checked815, checked816, checked817, checked818, checked819, checked863, checked932, checked997, checked1004, checked1005, checked1006, checked1018, checked1019, checked1029, checked1063, checked1064, checked1068, checked1069, checked1070, checked1071, checked1086, checked1087, checked1088, checked1089, checked1090, checked1107, checked1108, checked1109, checked1110, checked1111, checked1112, checked1119, checked1123, checked1124, checked1131, checked1132, checked1133, checked1134, checked1135, checked1136, checked1137, checked1138, checked1139, checked1140, checked1141, out1142, List.append_assoc]

def paths : List Schedule := out1142

theorem paths_eq : markedEightSchedulesWithoutFourAt 4 = paths := by
  exact (searchWithoutFour_eq 4).symm.trans ((fastSearch_eq 4 14 (List.range 8)).symm.trans checked1142)

end MarkedDeterminantCoverage4
